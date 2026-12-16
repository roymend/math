import TensorFrontier.GateRecord

/-!
# Grouping the leg tensor into three parts

Each stopped product is one rank-one term on the three fibers. The
family of allowed groupings is fixed independently of the circuit.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open OAI.Computability.BorderVNP ABPFirstCut
open scoped Classical BigOperators
namespace TensorFrontier.Robust
variable {F K I H σ : Type} [Field F] [Field K] {t s d : ℕ}
  {o : I → H} {U V S T : Finset H} {p q : MvPolynomial σ K}

variable [DecidableEq H] {v : H → ℝ}

namespace Split

def color (j : Split v) (h : H) : Fin 3 :=
  if h ∈ j.left then 0 else if h ∈ j.right then 1 else 2

theorem at_left (j : Split v) {h : H} (e : h ∈ j.left) : j.color h = 0 :=
  ite_eq_left e

theorem at_right (j : Split v) {h : H} (e : h ∈ j.right) : j.color h = 1 :=
  (ite_eq_right (disjoint_right.mp j.property.1 e)).trans (ite_eq_left e)

theorem at_other (j : Split v) {h : H} (e : h ∉ j.both) : j.color h = 2 := by
  simp only [both,mem_union,not_or] at e
  simp [color,e.1,e.2]

def cells [Fintype H] (j : Split v) (i : Fin 3) := univ.filter fun h => j.color h = i

theorem weights [Fintype H] (j : Split v) (total : weight v univ = 1) :
    ∀ i, 0 ≤ weight v (j.cells i) ∧ weight v (j.cells i) ≤ 1/2 := by
  have left : j.cells 0 = j.left := by
    ext h
    rw [cells,mem_filter]
    by_cases e : h ∈ j.left <;> by_cases f : h ∈ j.right <;> simp [color,e,f]
  have right : j.cells 1 = j.right := by
    ext h
    rw [cells,mem_filter]
    by_cases f : h ∈ j.right
    · simp [j.at_right f,f]
    by_cases e : h ∈ j.left <;> simp [color,e,f]
  have other : j.cells 2 = univ \ j.both := by
    ext h
    rw [cells,mem_filter]
    by_cases e : h ∈ j.left <;> by_cases f : h ∈ j.right <;> simp [color,both,e,f]
  have eq : weight v j.left + weight v j.right = weight v j.both :=
    (sum_union j.property.1).symm
  have rem : weight v (univ \ j.both) + weight v j.both = 1 :=
    (sum_sdiff (f := v) (subset_univ j.both)).trans total
  have hl : weight v j.left ≤ 1/2 := j.property.2.1
  have hr : weight v j.right ≤ 1/2 := j.property.2.2.1
  have hb : 1/2 < weight v j.both := j.property.2.2.2
  intro i
  fin_cases i
  · change 0 ≤ weight v (j.cells 0) ∧ weight v (j.cells 0) ≤ 1/2
    rw [left]; constructor <;> linarith
  · change 0 ≤ weight v (j.cells 1) ∧ weight v (j.cells 1) ≤ 1/2
    rw [right]; constructor <;> linarith
  · change 0 ≤ weight v (j.cells 2) ∧ weight v (j.cells 2) ≤ 1/2
    rw [other]; constructor <;> linarith

end Split

abbrev Fiber (c : I → Fin 3) (t : ℕ) (j : Fin 3) := {i // c i = j} → Fin t

def GroupRank (c : I → Fin 3) (s : ℕ) (f : Values K I t) :=
  ∃ L : Fin s → (j : Fin 3) → Fiber c t j → K,
    ∀ x, f x = ∑ a, ∏ j, L a j (fun i => x i.val)

def fill (ht : 0 < t) (c : I → Fin 3) (j : Fin 3) (x : Fiber c t j) (i : I) :=
  if h : c i = j then x ⟨i,h⟩ else ⟨0,ht⟩

omit [Field K] [DecidableEq H] in
theorem Sees.fill_eq {z : Values K I t} (h : Sees o S z) (ht : 0 < t)
    {c : I → Fin 3} {j : Fin 3} (side : ∀ i, o i ∈ S → c i = j) (x : I → Fin t) :
    z (fill ht c j (fun i => x i.val)) = z x := by
  apply h
  intro i hi
  simp [fill,side i hi]

def terms (v : H → ℝ) (o : I → H) (s : ℕ) : Set (Split v → Values K I t) :=
  {Y | ∀ j, GroupRank (j.color ∘ o) s (Y j)}

namespace Tables
variable [Fintype H] (A : Tables K σ o t)

theorem decomposition (ht : 0 < t) (cap : ∀ i, v i ≤ 1/2) (total : weight v univ = 1)
    (small : circuitSize p ≤ s) :
    A.part univ p ∈ (fun Y => ∑ j, Y j) '' terms v o s := by
  obtain ⟨P,hP⟩ := A.ready cap small
  obtain ⟨W,locality,eq⟩ := hP univ (by rw [total];norm_num)
  refine ⟨fun j => ∑ a, A.generators v P j a * W j a,?_,eq.symm⟩
  intro j
  let c := j.color ∘ o
  let B (a : Fin s) := ![A.part j.left (P a).1,A.part j.right (P a).2,W j a]
  refine ⟨fun a i x => B a i (fill ht c i x),fun x => ?_⟩
  simp only [Finset.sum_apply,Pi.mul_apply]
  apply sum_congr rfl
  intro a _
  have l := (A.sees (P a).1 j.left).fill_eq ht (c := c) (j := 0) (fun _ => j.at_left) x
  have r := (A.sees (P a).2 j.right).fill_eq ht (c := c) (j := 1) (fun _ => j.at_right) x
  have u := (locality j a).1.fill_eq ht (c := c) (j := 2)
    (fun _ e => j.at_other (mem_sdiff.mp e).2) x
  rw [Fin.prod_univ_three]
  exact congrArg₂ (·*·) (congrArg₂ (·*·) l.symm r.symm) u.symm

theorem closure [Finite σ] (ht : 0 < t) (cap : ∀ i, v i ≤ 1/2)
    (total : weight v univ = 1)
    (h : coeffVector (Fintype.card H) p ∈ degreeModelClosure
      (fun u f => circuitSize f ≤ u) (Fintype.card H) s) :
    A.part univ p ∈ imageClosure ((fun Y => ∑ j, Y j) '' terms v o s) :=
  A.transfer _ (fun _ => A.decomposition ht cap total) h

end Tables

end TensorFrontier.Robust
