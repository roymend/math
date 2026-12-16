import PrimeBounds.Layers

/-! # Total-degree-four normal form for rational circuits -/
noncomputable section
open scoped Classical BigOperators
open MvPolynomial
namespace PrimeBounds
namespace Circuit
variable {K I F : Type} [Field K] [Field F]


variable {V : Type} [AddCommGroup V] [Module F V]

/-- A quartic form given by a scalar pairing on a *single* bank of
simple quadratics. Its size counts the list, not the matrix entries. -/
structure Quartic (F V A : Type) [Field F] [AddCommGroup V] [Module F V] where
  l : A → V →ₗ[F] F
  r : A → V →ₗ[F] F
  d : A → A → F

variable {A : Type} [Fintype A]

def Quartic.eval (Q : Quartic F V A) (x : V) : F :=
  ∑ i, ∑ j, Q.d i j * (Q.l i x * Q.r i x) * (Q.l j x * Q.r j x)

variable {G : Finset (RF K I × RF K I)}
abbrev bank (G : Finset (RF K I × RF K I)) := ↥G ⊕ (↥G ⊕ ↥G)

theorem collect_quartic {x : RF K I} (hx : layers G x)
    (hg : ∀ a : ↥G ⊕ ↥G, part 2 (orient G a).2 ∈ combos (quad G)) :
    ∃ Q : Quartic (RF K I) (I → RF K I) (bank G), ∀ v, part 4 x v = Q.eval v := by
  obtain ⟨d,l,ht⟩ := hx.2
  choose c hc using fun a => show ∃ c : ↥G → RF K I,
    ∀ v, part 2 (orient G a).2 v = ∑ i, c i * quad G i v from hg a
  let Q : Quartic (RF K I) (I → RF K I) (bank G) :=
    ⟨Sum.elim (fun a => variation a.val.1) l,
      Sum.elim (fun a => variation a.val.2) (fun a => variation (orient G a).1),
      fun i => Sum.elim (Sum.elim d c i) (fun _ => 0)⟩
  refine ⟨Q,fun v => ?_⟩
  rw [ht,Quartic.eval]
  simp only [bank,Fintype.sum_sum_type,Q, Sum.elim_inl, Sum.elim_inr,zero_mul,
    Finset.sum_const_zero,add_zero,variation_apply]
  congr 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp only [cubic,Pi.mul_apply,hc,Finset.mul_sum] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;>
    simp only [quad,Pi.mul_apply] <;> ring

theorem normal_form {n : ℕ} {T : Set (RF K I)} {x : RF K I}
    (h : Run (constants K I) (initial (constants K I)) n T) (hx : x ∈ T) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (Q : Quartic (RF K I) (I → RF K I) A),
      Fintype.card A ≤ 3*(n+1) ∧ ∀ v, part 4 x v = Q.eval v := by
  obtain ⟨S,hs,hw,he⟩ := h.recipes
  let G := insert ((0,0) : RF K I × RF K I) S
  have hz : (0:RF K I) ∈ T := h.subset (.inl ⟨0,map_zero (val K I)⟩)
  have hg (g : ↥G) : g.val.1 ∈ T ∧ g.val.2 ∈ T := by
    rcases Finset.mem_insert.mp g.property with h0|h0
    · rw [h0]; exact ⟨hz,hz⟩
    · exact hw _ h0
  have hG : Recipes (constants K I) (initial (constants K I)) T G := by
    intro p a b c d
    exact he p a b (fun i j e => c i j (Finset.mem_insert_of_mem e))
      (fun i j e => d i j (Finset.mem_insert_of_mem e))
  have ha := all_layers hG
  obtain ⟨Q,hQ⟩ := collect_quartic (ha _ hx) (by
    rintro (g|g)
    · exact (ha _ (hg g).2).1.1
    · exact (ha _ (hg g).1).1.1)
  have : Nonempty (↥G) := ⟨⟨(0,0),Finset.mem_insert_self ..⟩⟩
  refine ⟨bank G,inferInstance,inferInstance,Q,?_,hQ⟩
  have hcard : G.card ≤ S.card + 1 := Finset.card_insert_le ..
  simp only [bank,Fintype.card_sum,Fintype.card_coe]
  omega

end Circuit
end PrimeBounds
