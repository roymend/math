"""Regression tests for the source-release checks. These tests need no Lean."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import build_full
import bundle
import compat
import inventory
import lowmaps
import reader
import verify


class AxiomReport(unittest.TestCase):
    source = "#print axioms Demo.one\n#print axioms Demo.two\n"
    output = ("'Demo.one' depends on axioms: [propext, Classical.choice,\n Quot.sound]\n"
              "'Demo.two' does not depend on any axioms\n")

    def test_good(self):
        self.assertEqual(verify.assert_audit(self.source, self.output), 2)

    def test_unexpected_or_incomplete(self):
        for output in [
            self.output.replace("Quot.sound", "sorryAx"),
            self.output.replace("Quot.sound", "Demo.Paper.assumption"),
            self.output.split("'Demo.two'")[0],
            self.output + self.output,
            self.output + "'Demo.three' does not depend on any axioms\n",
            "",
        ]:
            with self.subTest(output=output), self.assertRaises(SystemExit):
                verify.assert_audit(self.source, output)
        for source in ("", self.source + self.source):
            with self.subTest(source=source), self.assertRaises(SystemExit):
                verify.assert_audit(source, self.output)


class LimitedMappings(unittest.TestCase):
    def test_runtime_selection(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            rel = Path("Mathlib/Algebra/Example.olean")
            src = root / rel.with_suffix(".lean")
            src.parent.mkdir(parents=True)
            src.write_text("theorem t : True := trivial\n", encoding="utf8")
            self.assertFalse(lowmaps.need_runtime(root, rel))
            for form in ["meta def", "public meta section", "initialize", "macro", "elab",
                         "@[builtin_term_elab myTerm]"]:
                with self.subTest(form=form):
                    src.write_text("-- example\n" + form + " test\n", encoding="utf8")
                    self.assertTrue(lowmaps.need_runtime(root, rel))
            self.assertTrue(lowmaps.need_runtime(root, Path("Mathlib/Tactic/Test.olean")))
            special = Path("Mathlib/Analysis/Calculus/ContDiff/FaaDiBruno.olean")
            self.assertTrue(lowmaps.need_runtime(root, special))

    @unittest.skipUnless(sys.platform.startswith("linux"), "Linux symlink view")
    def test_links(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            lib = root / ".lake/build/lib/lean"
            for mod in ("Mathlib", "Mathlib/Algebra/A", "Mathlib/Tactic/B"):
                for suffix in lowmaps.PROOF + lowmaps.IR:
                    path = lib / (mod + suffix)
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text(mod + suffix, encoding="utf8")
            for proof_only in (False, True):
                with TemporaryDirectory() as view:
                    dest = Path(view)
                    files, ir = lowmaps.link_mathlib(root, dest, proof_only)
                    self.assertEqual((files, ir), (9, 0 if proof_only else 2))
                    for source in lib.rglob("*"):
                        if source.is_file():
                            target = dest / source.relative_to(lib)
                            if source.name.endswith(lowmaps.PROOF):
                                self.assertTrue(target.samefile(source))
                            else:
                                self.assertEqual(target.exists(),
                                                 not proof_only and source.parent.name != "Algebra")
            self.assertEqual(len(list(lib.rglob("*.olean*"))), 9)

    def test_default_prefix(self):
        with lowmaps.lake_prefix() as prefix:
            self.assertEqual(prefix, ("lake", "env"))


class Sources(unittest.TestCase):
    def test_mathlib_only(self):
        roots, mathlib = verify.mathlib_targets()
        basic, imports = inventory.read_audits(-1)
        self.assertEqual(roots, [s.removeprefix("import ") for s in imports])
        self.assertLess(set(basic), set(inventory.read_audits(0)[0]))
        self.assertIn("TensorFrontier.Counting.not_conjecture_7_7", basic)
        self.assertIn("TensorFrontier.Polygon.conjecture_10_3_metric", basic)
        self.assertTrue(all(m.startswith("Mathlib.") for m in mathlib))

    def test_scopes(self):
        previous = set()
        for level in range(3):
            names, imports = inventory.read_audits(level)
            self.assertLess(previous, set(names))
            previous = set(names)
            modules = inventory.local_modules(imports)
            self.assertIn("TensorFrontier", modules)
            self.assertEqual("TensorFrontier.PlaneExistence" in modules, level >= 1)
            self.assertEqual("TensorFrontier.FlatExistence" in modules, level == 2)
            self.assertEqual("Full" in modules, level == 2)
        included = {inventory.source_file(m) for m in modules}
        expected = {p.relative_to(bundle.ROOT).as_posix()
                    for p in (bundle.ROOT / "TensorFrontier").rglob("*.lean")}
        self.assertEqual(included, expected | {"TensorFrontier.lean", "Full.lean"})

    def test_adaptations_require_a_unique_match(self):
        for file, rules in compat.CHANGES.items():
            raw = "\n".join(a for a, _ in rules).encode()
            data = compat.adapt(file, raw).decode()
            for _, b in rules:
                self.assertIn(b, data)
            for invalid in (b"", raw + b"\n" + raw):
                with self.subTest(file=file), self.assertRaises(ValueError):
                    compat.adapt(file, invalid)

    def test_untrusted_backport(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            (root / ".lake").mkdir()
            (root / ".lake/BaseChange.lean").write_bytes(b"wrong file")
            with self.assertRaises(ValueError):
                compat.backport(root)

    def test_dependency_boundary(self):
        local = {"A": ("A", 1, ["B", "C"], "", True),
                 "B": ("B", 1, ["A", "D"], "", True)}
        external = {"C": ("C", 1), "D": ("D", 1)}
        self.assertEqual(inventory.dependencies("A", local, external),
                         ({"C", "D"}, {"A", "B"}))
        with self.assertRaises(ValueError):
            inventory.dependencies("A", local, {})


class CodeGeneration(unittest.TestCase):
    def test_standard_path_retry(self):
        # Reproduce the return codes without launching the Lean compiler.
        for first, expected in [(0, 0), (1, 8), (-9, -9)]:
            with self.subTest(first=first), TemporaryDirectory() as tmp:
                path = "ordinary"
                env = {"LEAN_PATH": "reduced" + os.pathsep + path,
                       "TENSORFRONTIER_FULL_IR": path}
                replies = [subprocess.CompletedProcess([], code) for code in (first, 8)]
                with mock.patch.dict(os.environ, env), \
                        mock.patch("build_full.subprocess.run", side_effect=replies) as call, \
                        (Path(tmp) / "log").open("wb") as log:
                    self.assertEqual(build_full.check_file(["lean"], log), expected)
                self.assertEqual(call.call_count, 2 if first == 1 else 1)
                if first == 1:
                    self.assertEqual(call.call_args.kwargs["env"]["LEAN_PATH"], path)

    def test_ordinary_error_stays_an_error(self):
        with TemporaryDirectory() as tmp, mock.patch.dict(os.environ, {}, clear=True), \
                mock.patch("build_full.subprocess.run") as call, \
                (Path(tmp) / "log").open("wb") as log:
            call.return_value = subprocess.CompletedProcess([], 1)
            self.assertEqual(build_full.check_file(["lean"], log), 1)
            self.assertEqual(call.call_count, 1)


class Reader(unittest.TestCase):
    def test_guide_and_inert_source(self):
        names, _ = inventory.read_audits(2)
        sample = "</ScRiPt><script>alert(1)</script> <!-- user source & β"
        data = {"nodes": [{"name": n} for n in names],
                "entries": [{"id": i} for i in range(len(names))],
                "sources": {"Example": sample}}
        page = reader.render(data).decode("utf8")
        payload = page.split('id="catalog">', 1)[1].split("</script>", 1)[0]
        self.assertNotIn("<", payload)
        self.assertEqual(json.loads(payload)["sources"]["Example"], sample)
        self.assertEqual(reader.render(data), page.encode("utf8"))
        with self.assertRaises(ValueError):
            reader.render(dict(data, entries=[]))


class Distribution(unittest.TestCase):
    def test_links_and_anchors(self):
        sample = {"docs/proof.md": b'<a id="x"></a>\n', "Proof.lean": b"import Lean\n"}
        valid = b"[link](docs/proof.md#x) [proof](Proof.lean#L1)\n"
        bundle.check_links(dict(sample, **{"README.md": valid}))
        for link in ("Proof.lean#L0", "Proof.lean#L2", "docs/proof.md#y",
                     "../Proof.lean", "file:///other"):
            with self.subTest(link=link), self.assertRaises(ValueError):
                bundle.check_links(dict(sample, **{"README.md": f"[bad]({link})".encode()}))

    def test_zip_is_exclusive_and_repeatable(self):
        items = {"Proof.lean": b"import Lean\n", "docs/proof.md": b"# Proof\n"}
        with TemporaryDirectory() as temp:
            a, b = Path(temp) / "a.zip", Path(temp) / "b.zip"
            bundle.archive(items, a)
            bundle.compare(items, a)
            bundle.archive(dict(reversed(list(items.items()))), b)
            self.assertEqual(a.read_bytes(), b.read_bytes())
            with self.assertRaises(FileExistsError):
                bundle.archive(items, a)
            with self.assertRaises(ValueError):
                bundle.compare({"Proof.lean": items["Proof.lean"]}, a)
            items["Proof.lean"] = b"import Math\n"
            with self.assertRaises(ValueError):
                bundle.compare(items, a)


if __name__ == "__main__":
    unittest.main()
