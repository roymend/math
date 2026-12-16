import TensorFrontier.CopyWords

/-!
# Hardness with a prescribed additive error

For each positive tolerance, a constant number of copies suffices.
The resulting promise requires the comparison to give the correct
answer throughout the specified absolute error interval.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Additive

open Paired Girth Words
variable {B : Type} {r g : ℕ} {s t ε c : ℝ} {u v : ℚ}
  (F : Type*) [Field F] (m : Measure)

abbrev Condition (r : ℕ) (B : Type) := ∀ n, Graph n r B → Prop

def Check (u v : ℚ) (c ε : ℝ) (r n d : ℕ) (z : ℝ) (b : Bool) :=
  ∀ a : ℝ, |a-z| ≤ ε → (threshold u v c n d (a/r) ↔ b = true)

def Promise [Fintype B] (ad : Condition r B) (u v : ℚ) (c ε : ℝ) :
    Problem (Symbol (Cell r B)) := fun w b =>
  ∃ (n d : ℕ) (K : Graph n r B), 0 < n ∧ w = encode (sizeTag d) (table K) ∧
    K.Simple ∧ ad n K ∧ Check u v c ε r n d (m.price K F (enumeration _)) b

theorem unique_answer [Fintype B] (ad : Condition r B) (hε : 0 ≤ ε) :
    DisjointAnswers (Promise F m ad u v c ε) := by
  rintro w b e ⟨n,d,K,_,h,_,_,a⟩ ⟨l,f,H,_,k,_,_,q⟩
  obtain ⟨rfl,hdf⟩ := matching (h.symm.trans k)
  have deq : d = f := by simpa [sizeTag] using congrArg (fun z => z.1.length) hdf
  subst f
  have eq := table_inj _ _ (matching_data (h.symm.trans k))
  subst H
  have same (z : ℝ) : |z-z| ≤ ε := by simpa using hε
  let z := m.price K F (enumeration _)
  exact Bool.eq_iff_iff.mpr ((a z (same z)).symm.trans (q z (same z)))

def tri (r : ℕ) (u v : ℚ) (ε : ℝ) :=
  Promise (B:=Node) (r:=r) F m (fun _ K => K.TriangleFree) u v 30 ε

def sparseGraph (r : ℕ) (u v : ℚ) (ε : ℝ) (g : ℕ) :=
  Promise (B:=Block (State g)) (r:=r) F m (fun _ K => g ≤ (underlying K).egirth)
    u v (overhead (State g)) ε

theorem transfer [Fintype B] (ad : Condition r B) (R : Scheme B)
    (hc : 0 ≤ c) (hr : 0 < r) (hε : 0 ≤ ε) (scale : ε ≤ r * (((v:ℝ)-u)/6))
    (su : s < u) (uv : u < v) (vt : (v:ℝ) < t)
    (build : ∀ n (G : Subcubic (Fin n)), 0 < n → ∃ K : Graph n r B,
      connects R (G.double.copies r) K ∧ K.Simple ∧ ad n K ∧
      m.price K F (enumeration _) = r * amount G c)
    (hard : NPHard (Input s t)) :
    NPHard (Promise F m ad u v c ε) := by
  apply hard.map (convert (repeatLetter r R))
  rintro _ b ⟨n,G,hn,rfl,h⟩
  obtain ⟨K,rel,hs,ha,val⟩ := build _ G hn
  refine ⟨n,G.total,K,hn,transform G R _ rel,hs,ha,?_⟩
  rw [val]
  intro a est
  apply amplify G hn su uv vt hc h hr scale
  exact est.trans (le_mul_of_one_le_right hε (by exact_mod_cast hn))

theorem triangle_reduction (hr : 0 < r) (hε : 0 ≤ ε) (scale : ε ≤ r * (((v:ℝ)-u)/6))
    (su : s < u) (uv : u < v) (vt : (v:ℝ) < t) (hard : NPHard (Input s t)) :
    NPHard (tri F m r u v ε) := by
  have : NeZero r := ⟨hr.ne'⟩
  refine transfer F m _ smallRule (by norm_num) hr hε scale su uv vt ?_ hard
  intro n G hn
  have : NeZero n := ⟨hn.ne'⟩
  let H := G.double.copies r
  refine ⟨H.inflate,small H,H.simple,H.triangle_free,?_⟩
  rw [← copies_amount]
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

theorem girth_reduction (hr : 0 < r) (hε : 0 ≤ ε) (scale : ε ≤ r * (((v:ℝ)-u)/6))
    (su : s < u) (uv : u < v) (vt : (v:ℝ) < t) (hard : NPHard (Input s t)) (hg : 0 < g) :
    NPHard (sparseGraph F m r u v ε g) := by
  have : NeZero r := ⟨hr.ne'⟩
  refine transfer F m _ (largeRule (graph g)) (overhead_ge _) hr hε scale su uv vt ?_ hard
  intro n G hn
  have : NeZero n := ⟨hn.ne'⟩
  let H := G.double.copies r
  let D := graph g
  let K := Girth.replace H D
  refine ⟨K,large H D,Girth.simple H D (Words.simple hg),high H (Words.rising hg),?_⟩
  rw [← copies_amount]
  exact exact_value H D (Words.simple hg) F (enumeration _) (m.objective K F (enumeration _))

end TensorFrontier.Cubic.Hardness.Additive
