import TensorFrontier.SubcubicGap
import TensorFrontier.CubicHardness

/-! # A target promise for the paired block encoding -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Paired

open Girth Words
variable {n d g : ℕ} {B : Type} {s t c : ℝ} {u v : ℚ}
  (F : Type*) [Field F] (m : Measure)

abbrev Admissible (B : Type) := ∀ n, Output n B → Prop

def Test (u v : ℚ) (c : ℝ) (n d : ℕ) (a : ℝ) (b : Bool) :=
  0 ≤ a ∧ ∀ x, |x-a| ≤ error u v c * a → (threshold u v c n d x ↔ b = true)

/-- The graph in the word can be any simple graph of this order
satisfying the stated restriction. It need not come from the reduction. -/
def ProblemAt [Fintype B] (ad : Admissible B) (u v : ℚ) (c : ℝ) :
    Problem (Symbol (Bool × Port B)) := fun w b =>
  ∃ (n d : ℕ) (K : Output n B), 0 < n ∧ w = encode (sizeTag d) (packed K) ∧
    K.Simple ∧ ad n K ∧ Test u v c n d (m.price K F (enumeration _)) b

theorem unique [Fintype B] (ad : Admissible B) (uv : u < v) (hc : 0 ≤ c) :
    DisjointAnswers (ProblemAt F m ad u v c) := by
  rintro w b e ⟨n,d,K,_,h,_,_,a⟩ ⟨l,f,H,_,k,_,_,q⟩
  obtain ⟨rfl,hdf⟩ := matching (h.symm.trans k)
  have deq : d = f := by simpa [sizeTag] using congrArg (fun z => z.1.length) hdf
  subst f
  have he := packed_inj _ _ (matching_data (h.symm.trans k))
  subst H
  have same (z : ℝ) (hz : 0 ≤ z) : |z-z| ≤ error u v c * z := by
    rw [sub_self,abs_zero]
    exact mul_nonneg (error_pos uv hc).le hz
  exact Bool.eq_iff_iff.mpr ((a.2 _ (same _ a.1)).symm.trans (q.2 _ (same _ a.1)))

theorem reduction [Fintype B] (ad : Admissible B) (R : Scheme B) (hc : 0 ≤ c)
    (su : s < u) (uv : u < v) (vt : (v:ℝ) < t)
    (build : ∀ n (G : Subcubic (Fin n)), 0 < n → ∃ K : Output n B,
      connects R G.double K ∧ K.Simple ∧ ad n K ∧ m.price K F (enumeration _) = amount G c)
    (hard : NPHard (Input s t)) :
    NPHard (ProblemAt F m ad u v c) := by
  apply hard.map (convert (letter R))
  rintro _ b ⟨n,G,hn,rfl,h⟩
  obtain ⟨K,rel,hs,ha,val⟩ := build _ G hn
  refine ⟨n,G.total,K,hn,translate R _ _ rel,hs,ha,?_⟩
  rw [val]
  exact ⟨(bounded G hc).1,fun _ => separate G hn su uv vt hc h⟩

def triangle (u v : ℚ) :=
  ProblemAt (B:=Node) F m (fun _ K => K.TriangleFree) u v 30

def girth (u v : ℚ) (g : ℕ) :=
  ProblemAt (B:=Block (State g)) F m (fun _ K => g ≤ (underlying K).egirth)
    u v (overhead (State g))

theorem triangle_hardness (su : s < u) (uv : u < v) (vt : (v:ℝ) < t)
    (hard : NPHard (Input s t)) : NPHard (triangle F m u v) := by
  refine reduction F m _ smallRule (by norm_num) su uv vt ?_ hard
  intro n G hn
  have : NeZero n := ⟨hn.ne'⟩
  let H := G.double
  refine ⟨H.inflate,small H,H.simple,H.triangle_free,?_⟩
  have h := m.objective H.inflate F (enumeration _)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H.rank_exponents F (enumeration _)
  rcases h with e|e|e|e|e|e|e
  · exact e.trans H.cut_eq
  · exact e.trans H.cat_eq
  · exact e.trans H.ptolemy_eq
  · exact e.trans h₁
  · exact e.trans h₂
  · exact e.trans h₃
  · exact e.trans h₄

theorem girth_hardness (su : s < u) (uv : u < v) (vt : (v:ℝ) < t)
    (hard : NPHard (Input s t)) (hg : 0 < g) : NPHard (girth F m u v g) := by
  refine reduction F m _ (largeRule (graph g)) (overhead_ge _) su uv vt ?_ hard
  intro n G hn
  have : NeZero n := ⟨hn.ne'⟩
  let H := G.double
  let D := graph g
  let K := Girth.replace H D
  exact ⟨K,large H D,Girth.simple H D (Words.simple hg),high H (Words.rising hg),
    exact_value H D (Words.simple hg) F (enumeration _) (m.objective K F (enumeration _))⟩

end TensorFrontier.Cubic.Hardness.Paired
