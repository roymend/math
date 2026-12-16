import TensorFrontier.AppendLayer
import TensorFrontier.ParallelLayer

/-! # Pointwise arithmetic, restriction and summing a fiber -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {w : ℕ} {I J : Indices n} {p : I.I → R F n} {q : J.I → R F n}

namespace Provides

theorem pull (h : Provides m w I p) (cap : J.Bounded w)
    (f : J.I → I.I) (eq : ∀ π j, f (J.move π j) = I.move π (f j))
    (once : m = .formula → Function.Injective f) (onto : Function.Surjective f) :
    Provides m w J (p ∘ f) := by
  refine h.step cap {
    product := false
    inputs := fun _ => 0
    wires := fun j => {f j}
    sparse := by simp
    cover := by
      intro i
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j,by simp⟩
    computes := by simp [combine]
    inputs_eq := by simp
    wires_eq := by simp [eq]
    skew := by simp
    nodup := by simp
    single := ?_ }
  intro e j k i hj hk
  exact once e ((Multiset.mem_singleton.mp hj).symm.trans (Multiset.mem_singleton.mp hk))

theorem times (h : Provides m w I p) (cap : I.Bounded w)
    (v : I.I → Input F n) (eq : ∀ π i, v (I.move π i) = change π (v i)) :
    Provides m w I (fun i => p i * leaf (v i)) := by
  refine h.step cap {
    product := true
    inputs := fun i => {v i}
    wires := fun i => {i}
    sparse := by simp
    cover := fun i => ⟨i,by simp⟩
    computes := by simp [combine,mul_comm]
    inputs_eq := by simp [eq]
    wires_eq := by simp
    skew := by simp
    nodup := by simp
    single := ?_ }
  intro _ j k i hj hk
  exact (Multiset.mem_singleton.mp hj).symm.trans (Multiset.mem_singleton.mp hk)

theorem scale (h : Provides m w I p) (cap : I.Bounded w) (c : F) :
    Provides m w I (fun i => C c * p i) := by
  simpa [leaf,mul_comm] using h.times cap (fun _ => .inl c) (fun _ _ => rfl)

theorem pair {v : I.I → R F n} (h : Provides m w I p) (u : Provides m w I v)
    (cap : I.Bounded w) (product : Bool) (no : m = .abp → product = false) :
    Provides m w I (fun i => if product then p i * v i else p i + v i) := by
  refine (h.parallel u).step cap {
    product := product
    inputs := fun _ => 0
    wires := fun i => Sum.inl i ::ₘ {Sum.inr i}
    sparse := by simp
    cover := by rintro (i|i) <;> exact ⟨i,by simp⟩
    computes := ?_
    inputs_eq := by simp
    wires_eq := ?_
    skew := ?_
    nodup := by simp [Multiset.nodup_cons]
    single := ?_ }
  · intro i
    cases product <;> simp [combine]
  · intro π i
    simp only [Multiset.map_cons,Multiset.map_singleton]
    rfl
  · intro ab ht
    rw [no ab] at ht
    contradiction
  · intro _ j k x hj hk
    rcases Multiset.mem_cons.mp hj with e|e
    · subst x;simpa using hk
    have := Multiset.mem_singleton.mp e
    subst x
    simpa using hk

theorem add {v : I.I → R F n} (h : Provides m w I p) (u : Provides m w I v)
    (cap : I.Bounded w) : Provides m w I (fun i => p i + v i) :=
  h.pair u cap false (fun _ => rfl)

theorem mul {v : I.I → R F n} (h : Provides m w I p) (u : Provides m w I v)
    (cap : I.Bounded w) (ok : m ≠ .abp) : Provides m w I (fun i => p i * v i) :=
  h.pair u cap true (fun he => (ok he).elim)

theorem sum_fiber (h : Provides m w I p) (cap : J.Bounded w)
    (e : Fin n × J.I ≃ I.I) (σ : Γ n → Equiv.Perm (Fin n))
    (eq : ∀ π z j, e (σ π z,J.move π j) = I.move π (e (z,j))) :
    Provides m w J (fun j => ∑ z, p (e (z,j))) := by
  refine h.step cap {
    product := false
    inputs := fun _ => 0
    wires := fun j => univ.val.map (fun z => e (z,j))
    sparse := by simp
    cover := by
      intro i
      obtain ⟨⟨z,j⟩,rfl⟩ := e.surjective i
      exact ⟨j,Multiset.mem_map.mpr ⟨z,by simp,rfl⟩⟩
    computes := ?_
    inputs_eq := by simp
    wires_eq := ?_
    skew := by simp
    nodup := ?_
    single := ?_ }
  · intro j
    simp only [combine,Bool.false_eq_true,ite_false,Multiset.map_zero,
      Multiset.sum_zero,zero_add,Multiset.map_map,sum_map_val]
    rfl
  · intro π j
    have perm : univ.val.map (σ π) = (univ : Finset (Fin n)).val := by
      have heq : (univ : Finset (Fin n)).map (σ π).toEmbedding = univ := by
        ext x
        simp
      exact congrArg Finset.val heq
    rw [Multiset.map_map]
    conv => lhs; arg 2; rw [← perm]
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl (fun z _ => eq π z j)
  · intro _ j
    exact ⟨by simp,univ.nodup.map (fun x y he => congrArg Prod.fst (e.injective he))⟩
  · intro _ j k i hj hk
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hj
    obtain ⟨y,_,he⟩ := Multiset.mem_map.mp hk
    exact congrArg Prod.snd (e.injective he.symm)

end Provides

end TensorFrontier.Hom.Sym
