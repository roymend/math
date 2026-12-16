"""Pinned, reproducible source adaptations for Lean 4.34.1.

The dependency revisions target different Mathlib releases. Only the four
files below are edited. The Mathlib backport is used only by the extended
build. All statements and proofs are elaborated and checked again.
"""
from pathlib import Path
from hashlib import sha256
import urllib.request

BASECHANGE = "1a7b3f9fd3aa78cb84cbcd5aca1a4f6282f8dfa4bde62ddce2b29eaa61929e02"
URL = ("https://raw.githubusercontent.com/leanprover-community/mathlib4/"
       "v4.35.0/Mathlib/LinearAlgebra/ExteriorAlgebra/BaseChange.lean")


def backport(root: Path):
    cache = root / ".lake/BaseChange.lean"
    if not cache.is_file():
        with urllib.request.urlopen(URL, timeout=120) as r:
            data = r.read()
        if sha256(data).hexdigest() != BASECHANGE:
            raise ValueError("Unexpected Mathlib backport")
        cache.parent.mkdir(parents=True, exist_ok=True)
        cache.write_bytes(data)
    data = cache.read_bytes()
    if sha256(data).hexdigest() != BASECHANGE:
        raise ValueError("Bad cached Mathlib backport")
    return data


CHANGES = {
    "Lemmata/FockCircuits/FiniteIdentity.lean": [
        ("Mathlib.Order.Sum.Order", "Mathlib.Data.Sum.Order"),
    ],
    "Lemmata/FockCircuits/MatchingResidue.lean": [
        ("Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange", "Lemmata.BaseChange"),
    ],
    "FixedPointTheorems/cubical_sperner_prep.lean": [
        ("\ndef coord_change_count ", "\nnoncomputable def coord_change_count "),
        ("\ndef ccc_fun ", "\nnoncomputable def ccc_fun "),
        ("    rw [Fin.mk.inj_iff]\n    have h3 : SC.n", "    rw [Fin.ext_iff]\n    have h3 : SC.n"),
    ],
    "FixedPointTheorems/cubical_sperner.lean": [
        ("theorem strong_cubical_sperner",
         "set_option backward.isDefEq.respectTransparency false in\ntheorem strong_cubical_sperner"),
        ("      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr\n"
         "        ⟨Finset.mem_univ I, (hcomp I).mp (h4 ▸ h3)⟩)",
         "      exact (hcomp I).mp (h4 ▸ h3)"),
    ],
}


def adapt(file: str, raw: bytes):
    if file not in CHANGES:
        return raw
    txt = raw.decode("utf8").replace("\r\n", "\n")
    for old, new in CHANGES[file]:
        if txt.count(old) != 1:
            raise ValueError(f"Cannot adapt {file}: {old!r}")
        txt = txt.replace(old, new)
    return ("-- Compatibility edits by TensorFrontier, see compat.py.\n" + txt).encode("utf8")
