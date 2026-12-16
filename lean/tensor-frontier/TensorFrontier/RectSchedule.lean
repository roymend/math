import TensorFrontier.RectBiclique

/-!
# Exactly when polynomial orbits force bounded counting width

Compare Dawar, Pago and Seppelt, arXiv:2502.06740, Lemma 2.4(1)
and Theorem 5.2(1). The dimension condition here matters even for
rigid circuits of polynomial total size. The counterexample uses
a family indexed by all pairs of dimensions.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open Inj.Cover Inj.Saturated
namespace Biclique
variable {n m t b : ℕ}

def options (n m : ℕ) := (range (min n m+1)).filter
  fun t => 2*t ≤ min n m ∧ (min n m)^t ≤ n+m+1

theorem member : t ∈ options n m ↔ 2*t ≤ min n m ∧ (min n m)^t ≤ n+m+1 := by
  simp only [options,mem_filter,mem_range]
  exact ⟨And.right,fun a => ⟨by omega,a⟩⟩

theorem nonempty (n m : ℕ) : (options n m).Nonempty :=
  ⟨0,member.mpr (by simp)⟩

def side (n m : ℕ) := (options n m).max' (nonempty n m)

theorem side_le (n m : ℕ) :
    2*side n m ≤ min n m ∧ (min n m)^side n m ≤ n+m+1 :=
  member.mp (max'_mem _ _)

theorem reaches (h : 2*t ≤ min n m) (b : (min n m)^t ≤ n+m+1) :
    t ≤ side n m := le_max' _ t (member.mpr ⟨h,b⟩)

variable {I F : Type} [Field F] (n m : I → ℕ)

def series : Series I where
  n := n
  m := m
  matrix i := block (n i) (m i) (side (n i) (m i))

def test (F : Type) [Field F] := (series n m).poly (fun _ => (1 : F))

theorem easy (F : Type) [Field F] [Infinite F] : SmallRigid (test n m F) := by
  apply efficient (k := 2) (series n m) _ (Moderate.id.add (Moderate.const 1))
  intro i
  have t := side_le (n i) (m i)
  exact cheap (by omega : side (n i) (m i) ≤ min (n i) (m i)) t.2

theorem necessary [CharZero F] (h : Bounded (test n m F)) : Comparable n m := by
  have few : (series n m).FewTypes := ⟨2,fun _ => two⟩
  obtain ⟨k,w⟩ := (width_iff (c := fun _ => (1 : F)) (fun _ => one_ne_zero) few).mp h
  refine ⟨k+1,2*(k+1),fun i e => ?_⟩
  have s := side_le (n i) (m i)
  have v : side (n i) (m i) ≤ k :=
    (deletion (by omega : 2*side (n i) (m i) ≤ n i) (by omega : 2*side (n i) (m i) ≤ m i)).mp (w i)
  by_contra! b
  have := reaches e (by omega)
  omega

theorem all_pairs : ¬ Comparable (Prod.fst : ℕ × ℕ → ℕ) Prod.snd := by
  rintro ⟨p,H,w⟩
  let x := H+2
  have a : 0 < x := by omega
  have u : x ≤ x^(p+1) := by
    simpa using Nat.pow_le_pow_right a (by omega : 1 ≤ p+1)
  have v := Nat.pow_le_pow_right a (by omega : p ≤ p+1)
  have z : x + x^(p+1) ≤ min x (x^(p+1)) ^ p :=
    w (x,x^(p+1)) (by dsimp;omega)
  rw [min_eq_left u] at z
  omega

theorem counterexample (F : Type) [Field F] [CharZero F] :
    let P := test (Prod.fst : ℕ × ℕ → ℕ) Prod.snd F
    SmallRigid P ∧ SmallOrbits P ∧ ¬ Bounded P :=
  ⟨easy _ _ _,(easy _ _ _).orbits,fun h => all_pairs (necessary _ _ h)⟩

end Biclique

theorem criterion {I : Type} (n m : I → ℕ) (F : Type) [Field F] [CharZero F] :
    ((∀ P : Family (F := F) n m, SmallOrbits P → Bounded P) ↔ Comparable n m) ∧
    ((∀ P : Family (F := F) n m, SmallRigid P → Bounded P) ↔ Comparable n m) := by
  have h := Biclique.easy n m F
  exact ⟨⟨fun u => Biclique.necessary n m (u _ h.orbits),fun t _ u => u.width t⟩,
    fun u => Biclique.necessary n m (u _ h),fun t _ u => u.orbits.width t⟩

end TensorFrontier.Hom.Rectangular
