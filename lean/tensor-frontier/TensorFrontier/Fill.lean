import TensorFrontier.Width
import TensorFrontier.Padding

/-! # Local assignments and the table of a vertex set -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
namespace Pattern
variable {P : Pattern}

variable {A B U W : Finset P.V} {k : ℕ} {x y v : P.V} {m : Model}

open MvPolynomial
variable {n : ℕ} (K : Type) [Field K]

abbrev Val (U : Finset P.V) (n : ℕ) := U → Fin n

def fill (f : P.V → Fin n) (g : Val U n) (x : P.V) :=
  if h : x ∈ U then g ⟨x,h⟩ else f x

theorem fill_in (f : P.V → Fin n) (g : Val U n) (h : x ∈ U) :
    fill f g x = g ⟨x,h⟩ := dite_eq_left h

theorem fill_out (f : P.V → Fin n) (g : Val U n) (h : x ∉ U) :
    fill f g x = f x := dite_eq_right h

def touching (U : Finset P.V) := univ.filter (fun e : P.E => P.Lend e ∈ U ∨ P.Rend e ∈ U)

theorem touches {e : P.E} : e ∈ touching U ↔ P.Lend e ∈ U ∨ P.Rend e ∈ U := by
  simp [touching]

theorem touching_mono (h : A ⊆ B) : touching A ⊆ touching B :=
  fun _ he => touches.mpr ((touches.mp he).imp (@h _) (@h _))

theorem touching_union : touching (A ∪ B) = touching A ∪ touching B := by
  ext e
  simp only [touches,mem_union]
  tauto

theorem end_adj (P : Pattern) (e : P.E) : P.Adj (P.Lend e) (P.Rend e) :=
  ⟨e,Or.inl ⟨rfl,rfl⟩⟩

theorem ends_live {e : P.E} (h : e ∈ touching U) :
    P.Lend e ∈ U ∪ boundary U ∧ P.Rend e ∈ U ∪ boundary U := by
  have hit (x y) (hx : x ∈ U) (he : P.Adj x y) : y ∈ U ∪ boundary U := by
    by_cases hy : y ∈ U
    · exact mem_union_left _ hy
    · exact mem_union_right _ (boundary_iff.mpr ⟨hy,x,hx,he.symm⟩)
  rcases touches.mp h with l|r
  · exact ⟨mem_union_left _ l,hit _ _ l (P.end_adj e)⟩
  · exact ⟨hit _ _ r (P.end_adj e).symm,mem_union_left _ r⟩

def mon (f : P.V → Fin n) (L : Finset P.E) : MvPolynomial (Fin n × Fin n) K :=
  ∏ e ∈ L, X (f (P.Lend e),f (P.Rend e))

def value (U : Finset P.V) (f : P.V → Fin n) :=
  ∑ g : Val U n, mon K (fill f g) (touching U)

theorem mon_congr {f g : P.V → Fin n}
    (h : ∀ v ∈ U ∪ boundary U, f v = g v) :
    mon K f (touching U) = mon K g (touching U) :=
  prod_congr rfl (fun e he => by rw [h _ (ends_live he).1,h _ (ends_live he).2])

theorem value_congr {f g : P.V → Fin n} (h : ∀ v ∈ boundary U, f v = g v) :
    value K U f = value K U g := by
  apply sum_congr rfl
  intro j _
  apply mon_congr
  intro v hv
  by_cases l : v ∈ U
  · rw [fill_in _ _ l,fill_in _ _ l]
  · rw [fill_out _ _ l,fill_out _ _ l,h _ ((mem_union.mp hv).resolve_left l)]

@[simp] theorem value_empty (f : P.V → Fin n) : value K ∅ f = 1 := by
  have : IsEmpty (↥(∅ : Finset P.V)) := ⟨fun v => notMem_empty v.val v.property⟩
  simp [value,touching,mon,Val]

theorem value_full (f : P.V → Fin n) : value K univ f = P.polynomial K n := by
  have t : touching (univ : Finset P.V) = univ := by ext; simp [touches]
  let e : (P.V → Fin n) ≃ Val (univ : Finset P.V) n :=
    ⟨fun f v => f v.1,fun g i => g ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  rw [polynomial,hom_vertices,value,← e.sum_comp,t]
  apply sum_congr rfl
  intro g _
  have a : fill f (e g) = g := funext fun i => fill_in _ _ (mem_univ i)
  rw [a]
  rfl

end Pattern
end TensorFrontier.Hom
