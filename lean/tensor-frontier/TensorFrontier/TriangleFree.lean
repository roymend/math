import TensorFrontier.Inflation

/-!
# The inflated graph is simple, cubic and triangle-free

Internal edges change shore. At each vertex at most one edge
leaves its copy, so a triangle cannot leave and then return.
-/
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}
open Node
namespace Network
variable (G : Network V)

variable {a b c : V × Node}

theorem outside (a : V × Node) (i : Fin 3)
    (ne : (G.inflate.dst a i).1 ≠ a.1) : i = 0 := by
  obtain ⟨v,n⟩ := a
  cases n <;> fin_cases i <;> first | rfl | exact (ne rfl).elim

theorem internal (edge : G.inflate.Adj a b) (same : a.1 = b.1) :
    a.2.shore ≠ b.2.shore := by
  obtain ⟨i,rfl⟩ := edge
  obtain ⟨v,n⟩ := a
  cases n with
  | terminal j =>
    fin_cases i
    · exact (G.other (v,j) same.symm).elim
    · simp [dst,inflate,rewire,shore]
    · simp [dst,inflate,rewire,shore]
  | row j k => fin_cases i <;> simp [dst,inflate,rewire,shore]
  | middle j k => fin_cases i <;> simp [dst,inflate,rewire,shore]
  | apex k => simp [dst,inflate,rewire,shore]
  | side j k => simp [dst,inflate,rewire,shore]

theorem single_exit (ab : G.inflate.Adj a b) (ac : G.inflate.Adj a c)
    (bne : b.1 ≠ a.1) (cne : c.1 ≠ a.1) : b = c := by
  obtain ⟨i,rfl⟩ := ab
  obtain ⟨j,rfl⟩ := ac
  rw [G.outside _ _ bne,G.outside _ _ cne]

theorem stays (ab : G.inflate.Adj a b) (bc : G.inflate.Adj b c)
    (ca : G.inflate.Adj c a) : a.1 = b.1 := by
  by_contra ne
  by_cases same : c.1 = a.1
  · have e := G.single_exit (G.inflate.sym _ _ ab) bc ne (by rwa [same])
    exact G.inflate.ir _ (e ▸ ca)
  have e := G.single_exit ab (G.inflate.sym _ _ ca) (Ne.symm ne) same
  exact G.inflate.ir _ (e ▸ bc)

theorem triangle_free : G.inflate.TriangleFree := by
  intro a b c ab bc ca
  have x := G.internal ab (G.stays ab bc ca)
  have y := G.internal bc (G.stays bc ca ab)
  have z := G.internal ca (G.stays ca ab bc)
  cases ea : a.2.shore <;> cases eb : b.2.shore <;> cases ec : c.2.shore <;>
    simp [ea,eb,ec] at x y z

end Network

end TensorFrontier.Cubic
