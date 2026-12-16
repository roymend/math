import PrimeBounds.Ordered
/-!
# The finite circuit-to-word reduction
-/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]

namespace Solve
open Circuit

variable {N : Type} [Fintype N] [DecidableEq N]

open Solve.Flag
variable {J : Type} [LinearOrder J]
variable {L : Type} {d : ℕ}

omit [LinearOrder J] in
theorem fit [Fintype L] (b d : ℕ)
    (h : b+b+(d+1)*Fintype.card L ≤ Fintype.card N) :
    ∃ u : Strip N L d, u.top.card = b ∧ u.bot.card = b := by
  obtain ⟨e⟩ : Nonempty ((Fin b ⊕ Fin b ⊕ (Fin (d+1) × L)) ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using h)
  let f (i : Fin b) := e (.inl i)
  let g (i : Fin b) := e (.inr (.inl i))
  let h (a : Fin (d+1)) (i : L) := e (.inr (.inr (a,i)))
  have hf : Function.Injective f := fun _ _ w => Sum.inl.inj (e.injective w)
  have hg : Function.Injective g := fun _ _ w => Sum.inl.inj (Sum.inr.inj (e.injective w))
  refine ⟨⟨Finset.univ.image f,Finset.univ.image g,?_,h,?_,?_,?_⟩,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy
    cases e.injective he
  · intro a b i j he
    exact Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (e.injective he)))
  · intro a i hm
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
    cases e.injective he
  · intro a i hm
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hm
    cases Sum.inr.inj (e.injective he)
  · simp [Finset.card_image_of_injective _ hf]
  · simp [Finset.card_image_of_injective _ hg]

variable [Fintype J]

/-- A word with d matrices at side m. Each of the d intervals
may hold cap scalar multiplications, where cap is less than b². -/
theorem reduction (σ : J ≃ Fin d) {C : Finset (Cut J)}
    (st : Strategy σ C) (hd : 0 < d)
    {b cap m s : ℕ} (hc : 0 < cap) (hb : cap < b*b)
    (hn : b+b+(d+1)*m ≤ Fintype.card N)
    (hw : 6*s + 2*Fintype.card N ≤ d*cap)
    {T : Set (FieldOf K N)} (run : Run (still K (Data N)) (start K (Data N)) s T)
    {x : N → FieldOf K N} (hx : Solves x) (i : N) (hi : x i ∈ T) :
    ∃ (H : Type) (_ : Fintype H), Fintype.card H ≤ 12*s + 4*Fintype.card N ∧
      Expansion (H:=H) C (word σ (Over K N) (L:=Fin m)) := by
  obtain ⟨u,ht,hu⟩ := fit (L:=Fin m) (N:=N) b d (by simpa using hn)
  obtain ⟨T',l,r,hl,hx'⟩ := hx.full run i hi
  obtain ⟨U,p,w,V,r',_,hp,app,hq,hv⟩ := forward_query r
  obtain ⟨G,hg,_,recip⟩ := r'.recipes
  refine ⟨Labels w G,inferInstance,?_,
    ordered u σ w cap st hd hc (by rw [ht,hu]; exact hb) (by omega)
      recip app hx (fun j => hv _ (hx' j))⟩
  simp only [Labels,Fintype.card_sum,Fintype.card_coe]
  refine le_trans (b:=p+w.length) (Nat.add_le_add hg ?_) (by omega)
  have h (e : DecidableEq (Operand (FieldOf K N) N)) :
      (@List.toFinset _ e w).card ≤ w.length := @List.toFinset_card_le _ e w
  exact h _

end Solve
end Circuit
end PrimeBounds
