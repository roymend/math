import PrimeBounds.Combination

/-!
# Moving parallel to the relevant walls

A factor only moves in directions tangent to every page that carries
one of its indices. Orthogonal projection deletes the corresponding axes.
-/
noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks
open OAI.HyperbolicObstruction
open scoped Classical BigOperators Topology RealInnerProductSpace
namespace PrimeBounds
open SiteTensor
namespace Path
open Circuit.Solve
variable {k q : ℕ}

def Tangent (s : Finset (End k)) (p : Space k q) : Prop :=
  ∀ j b, (some (B j),b) ∈ s → p (wall j) = 0

def Locked (s : Finset (End k)) (a : Coord k q) : Prop :=
  ∃ j b, (some (B j),b) ∈ s ∧ wall j = a

def clip (s : Finset (End k)) (v : Space k q) : Space k q :=
  WithLp.toLp 2 (fun i => if Locked s i then 0 else v i)

def Separate (s t : Finset (End k)) : Prop :=
  ∀ j a b, (some (B j),a) ∈ s → (some (B j),b) ∉ t

variable {s t : Finset (End k)} {v : Space k q}

theorem wall_inj : Function.Injective (wall (k:=k) (q:=q)) := by
  intro i j h
  simpa [wall,rim] using h

theorem Separate.free (h : Separate s t) {a : Coord k q} (ha : Locked s a) : ¬Locked t a := by
  obtain ⟨j,b,hj,rfl⟩ := ha
  rintro ⟨l,d,hl,he⟩
  exact h j b d hj (wall_inj he ▸ hl)

theorem Tangent.smul (h : Tangent s v) (a : ℝ) : Tangent s (a • v) := by
  intro j b hm
  simp [h j b hm]

theorem clip_tangent (s : Finset (End k)) (v : Space k q) : Tangent s (clip s v) := by
  intro j b hm
  exact ite_eq_left (show Locked s (wall (q:=q) j) from ⟨j,b,hm,rfl⟩)

theorem clip_coord (s : Finset (End k)) (v : Space k q) (i : Coord k q) :
    clip s v i = if Locked s i then 0 else v i := rfl

theorem clip_fixed (h : Tangent s v) : clip s v = v := by
  ext i
  rw [clip_coord]
  split
  · next e =>
    obtain ⟨j,b,hj,rfl⟩ := e
    exact (h j b hj).symm
  · rfl

@[simp] theorem clip_own (s : Finset (End k)) (v : Space k q) (i : Vertex k) :
    clip s v (own i) = v (own i) := by simp [clip_coord,Locked,own,wall,rim]

@[simp] theorem clip_common (s : Finset (End k)) (v : Space k q) :
    clip s v common = v common := by simp [clip_coord,Locked,common,wall,rim]

@[simp] theorem clip_spare (s : Finset (End k)) (v : Space k q) (i : Fin q) :
    clip s v (.inl i) = v (.inl i) := by simp [clip_coord,Locked,wall,rim]

theorem clip_inner (s : Finset (End k)) (v : Space k q) :
    ⟪clip s v,v⟫ = ‖clip s v‖^2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.norm_sq_eq,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply,star_trivial,Real.norm_eq_abs,sq_abs,clip_coord]
  split <;> ring

theorem clip_neg (s : Finset (End k)) (v : Space k q) : clip s (-v) = -clip s v := by
  ext i
  by_cases h : Locked s i <;> simp [clip_coord,h]

end Path
end PrimeBounds
