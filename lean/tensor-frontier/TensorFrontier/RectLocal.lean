import TensorFrontier.RectEvaluation

/-!
# Bounded counting width from two bounds on the gate orbits

Below a fixed threshold one may name every index on a side.
Above the threshold, the orbit bound on that side supplies a
small support at every gate. We use the invariance of the
output to remove its last anchors.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

variable {n m b N d s : ℕ} {F : Type} [Field F] [CharZero F]

def Exposed (b N d : ℕ) (v : Value n m F) :=
  (∃ U, U.card ≤ Limit b N n ∧ Holds (rows n m F) U v) ∧
  (∃ V, V.card ≤ Limit b N m ∧ Holds (cols n m F) V v) ∧
  Visible d (Limit b N n) (Limit b N m) v

theorem input_exposed (b N d : ℕ) (i : Label F (Fin n) (Fin m)) :
    Exposed b N d (fun X => read F X (leaf i)) := by
  cases i with
  | inl c =>
    simp only [leaf,Sum.elim_inl,read,MvPolynomial.eval_C]
    exact ⟨⟨∅,by simp,fun _ _ => rfl⟩,⟨∅,by simp,fun _ _ => rfl⟩,
      ∅,∅,by simp,by simp,fun _ => rfl⟩
  | inr a =>
    rcases a with ⟨i,j⟩
    simp only [leaf,Sum.elim_inr,read,MvPolynomial.eval_X]
    have l : ({i} : Finset _).card ≤ Limit b N n := by simpa using pos_limit b N i
    have r : ({j} : Finset _).card ≤ Limit b N m := by simpa using pos_limit b N j
    refine ⟨⟨{i},l,?_⟩,⟨{j},r,?_⟩,{i},{j},l,r,?_⟩
    · intro p e
      funext X
      simp [rows,e i (by simp)]
    · intro p e
      funext X
      simp [cols,e j (by simp)]
    rintro X Y p q ⟨S,e,f,h,a,t⟩
    obtain ⟨u,x,c,g⟩ := a ⟨i,by simp⟩
    obtain ⟨v,y,k,z⟩ := t ⟨j,by simp⟩
    exact congrArg (fun w : ℚ => (w : F)) (h.value x y c k g z)

namespace Circuit
variable {D : Circuit F (Fin n) (Fin m)}

theorem Orbits.gates (h : D.Orbits s) (ok : Ready b N)
    (L : N ≤ n → s ≤ n^b) (R : N ≤ m → s ≤ m^b)
    (space : 3*(Limit b N n + Limit b N m) ≤ d) (g : D.G) :
    Exposed b N d (D.value g) := by
  induction g using D.induction with
  | step g ih =>
    cases a : D.op g with
    | inl i =>
      rw [D.atom a]
      exact input_exposed _ _ _ _
    | inr op =>
      have all (v) (hv : v ∈ D.kids g) : Exposed b N d v := by
        obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hv
        exact ih j hj
      obtain ⟨U,u,x⟩ := supported (A := rows n m F) (B := D.kids g) (fun _ _ => rfl) ok
        (fun z => (h.restrict g _ (fun π => (π false,1)) (fun _ => rfl)).trans (L z))
        (fun v hv => (all v hv).1)
      obtain ⟨V,t,y⟩ := supported (A := cols n m F) (B := D.kids g) (fun _ _ => rfl) ok
        (fun z => (h.restrict g _ (fun π => (1,π false)) (fun _ => rfl)).trans (R z))
        (fun v hv => (all v hv).2.1)
      rw [D.internal a]
      exact ⟨⟨U,u,row_merge x op⟩,⟨V,t,col_merge y op⟩,U,V,u,t,
        merge_local u t space (stable x y) (fun v hv => (all v hv).2.2) op⟩

theorem cap (b N n : ℕ) : Limit b N n ≤ 2*b+1+N := by
  unfold Limit
  split <;> omega

theorem Orbits.width (h : D.Orbits s) (ok : Ready b N)
    (L : N ≤ n → s ≤ n^b) (R : N ≤ m → s ≤ m^b)
    {X Y : Counting.Table n m} (e : Counting.Indist (6*(2*b+1+N)) X Y) :
    D.value D.root X = D.value D.root Y := by
  obtain ⟨U,V,u,t,w⟩ := (h.gates ok L R (d := 6*(2*b+1+N))
    (by have := cap b N n;have := cap b N m;omega) D.root).2.2
  obtain ⟨ψ,c⟩ := couple (start e) U V
    (by simp only [card_empty];have := cap b N n;have := cap b N m;omega)
  have z := w (c 1).2
  obtain ⟨lift,a,_⟩ := h
  have r := value_move (a (ψ 1)) D.root
  rw [(a (ψ 1)).1] at r
  exact z.trans (congrFun r.symm Y)

end Circuit

end TensorFrontier.Hom.Rectangular
