import TensorFrontier.ZeroSet

/-! # Attainable vectors of moments -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Moments

variable {J K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed L]

structure Orders (J : Type) where
  val : J → ℕ
  pos : ∀ j, 0 < val j
  inj : Function.Injective val

instance : CoeFun (Orders J) (fun _ => J → ℕ) := ⟨Orders.val⟩

def Reach (a : Orders J) (r : ℕ) (u : J → L) : Prop :=
  ∃ I : Type, ∃ _ : Fintype I, Fintype.card I ≤ r ∧
    ∃ x : I → L, ∀ j, moment x (a j) = u j

variable {a : Orders J} {r s : ℕ} {u v : J → L}

omit [IsAlgClosed L] in
theorem Reach.mono (hu : Reach a r u) (h : r ≤ s) : Reach a s u := by
  obtain ⟨I,fi,hi,hx⟩ := hu
  exact ⟨I,fi,hi.trans h,hx⟩

omit [IsAlgClosed L] in
theorem Reach.fin (hu : Reach a r u) :
    ∃ x : Fin r → L, ∀ j, moment x (a j) = u j := by
  obtain ⟨I,fi,hi,x,hx⟩ := hu
  let e : I ⊕ Fin (r - Fintype.card I) ≃ Fin r :=
    Fintype.equivOfCardEq (by simp; omega)
  let y : I ⊕ Fin (r - Fintype.card I) → L := Sum.elim x (fun _ => 0)
  refine ⟨y ∘ e.symm,fun j => ?_⟩
  rw [← hx]
  calc
    _ = moment y (a j) := e.symm.sum_comp (fun k => y k ^ (a j))
    _ = moment x (a j) := by simp [moment,y,Fintype.sum_sum_type,zero_pow (a.pos j).ne']

omit [IsAlgClosed L] in
theorem Reach.add (hu : Reach a r u) (hv : Reach a s v) : Reach a (r+s) (u+v) := by
  obtain ⟨I,fi,hi,x,hx⟩ := hu
  obtain ⟨B,fb,hb,y,hy⟩ := hv
  refine ⟨I ⊕ B,inferInstance, by rw [Fintype.card_sum]; omega, Sum.elim x y,fun j => ?_⟩
  rw [Pi.add_apply,← hx,← hy]
  simp only [moment,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

omit [IsAlgClosed L] in
theorem Reach.scale (hv : Reach a s v) (t : L) : Reach a s (fun j => v j * t ^ (a j)) := by
  obtain ⟨I,fi,hi,x,hx⟩ := hv
  refine ⟨I,fi,hi,fun i => x i * t,fun j => ?_⟩
  simp only [← hx,moment,mul_pow,sum_mul]

omit [IsAlgClosed L] in
theorem Reach.single (a : Orders J) (t : L) : Reach a 1 (fun j => t ^ (a j)) :=
  ⟨Unit,inferInstance,by simp,fun _ => t,fun _ => by simp [moment]⟩

omit [IsAlgClosed L] in
theorem Reach.zero (a : Orders J) (r : ℕ) : Reach a r (0 : J → L) :=
  ⟨Empty,inferInstance,by simp,fun _ => 0,fun _ => by simp [moment]⟩

theorem block (rich : Rich K L) (a : Orders J) (A : Finset J) :
    ∃ v : J → L, Reach a (2 * A.card + 1) v ∧ ∀ j, v j = 0 ↔ j ∈ A := by
  obtain ⟨w,hw⟩ := zero_pattern rich (fun j : A => a j)
    (fun j => a.pos _) (a.inj.comp Subtype.val_injective)
  refine ⟨fun j => moment w (a j), ⟨Option ↥A ⊕ ↥A,inferInstance,?_,w,fun _ => rfl⟩,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_option,Fintype.card_coe]
    omega
  intro j
  rw [hw _ (a.pos j)]
  exact ⟨fun ⟨i,hi⟩ => a.inj hi ▸ i.property, fun h => ⟨⟨j,h⟩,rfl⟩⟩

end TensorFrontier.Moments
