import TensorFrontier.RectNormalize

/-!
# Simple injective patterns on rectangular hosts

When both unused parts tend to infinity, bounded matching
characterizes bounded counting width. Under the dimension condition
it also characterizes polynomial maximum gate orbit and polynomial
total symmetric circuit size.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

open Inj Inj.Saturated Inj.Cover MvPolynomial
namespace Padding
variable {X Y A R F : Type} [Fintype X] [Fintype Y] [Fintype A] [CommSemiring R]
  [Field F] {G : Pattern}

omit [Fintype X] [Fintype Y] in
theorem small {k : ℕ} (h : ¬ Matching G k) (x : G.L ↪ X) (y : G.R ↪ Y) :
    Thin (matrix G x y) (2*k) := by
  obtain ⟨P,l,r⟩ := pins h
  refine ⟨P.L.image x,P.R.image y,?_,.inl ?_⟩
  · have a := card_image_le (s := P.L) (f := x)
    have b := card_image_le (s := P.R) (f := y)
    omega
  intro i hi j hj u hu
  have no (v) (hv : v ∉ P.R.image y) : matrix G x y i v = false := by
    apply decide_eq_false
    rintro ⟨e,a,b⟩
    rcases P.hit e with t|t
    · exact hi (mem_image.mpr ⟨_,t,a⟩)
    exact hv (mem_image.mpr ⟨_,t,b⟩)
  rw [no _ hj,no _ hu]

variable {I : Type} [CharZero F] (P : Inj.Family I) (c : I → F)

def rowsAt (i : I) : (P.G i).L ↪ Fin (P.n i) :=
  (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin];exact P.left i)).some

def colsAt (i : I) : (P.G i).R ↪ Fin (P.m i) :=
  (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin];exact P.right i)).some

abbrev filledSeries : Series I :=
  ⟨P.n,P.m,fun i => matrix (P.G i) (rowsAt P i) (colsAt P i)⟩

def subgraphs (i : I) := C (c i) * Inj.poly (P.G i) F (P.n i) (P.m i)

theorem symmetric (h : P.Bounded) : SmallRigid (subgraphs P c) := by
  obtain ⟨k,w⟩ := h
  have a : (filledSeries P).Deletions := ⟨2*k,fun i => small (w i) _ _⟩
  let z (i : I) := (repeatCount (rowsAt P i) : F) * (repeatCount (colsAt P i) : F)
  have nz (i : I) : z i ≠ 0 := mul_ne_zero
    (Nat.cast_ne_zero.mpr (positive _).ne') (Nat.cast_ne_zero.mpr (positive _).ne')
  let b := fun i => c i / z i
  have same : subgraphs P c = (filledSeries P).poly b := by
    funext i
    let Z (u : Fin (P.n i)) (v : Fin (P.m i)) : Poly F _ _ := MvPolynomial.X (u,v)
    dsimp only [filledSeries,Series.poly]
    change C (c i) * evaluate (P.G i) Z =
      C (b i) * orbit (matrix _ (rowsAt P i) (colsAt P i)) (Function.uncurry Z)
    rw [normalize (P.simple i),← mul_assoc,← map_natCast C,← map_natCast C,
      ← map_mul,← map_mul,show b i * z i = c i from div_mul_cancel₀ _ (nz i)]
  rw [same]
  exact thin_symmetric a b

theorem logic (hc : ∀ i, c i ≠ 0) (gap : P.Growing) :
    Bounded (subgraphs P c) ↔ P.Bounded := by
  have e (i) (X : Counting.Table (P.n i) (P.m i)) :
      read F X (subgraphs P c i) = c i * ((evaluate (P.G i) X : ℚ) : F) := by
    simp [read,subgraphs,Inj.poly,evaluate]
  constructor
  · rintro ⟨d,w⟩
    apply (Inj.Family.logic (a := fun _ => 1) gap (fun _ => one_ne_zero)).mp
    refine ⟨d,fun i X Y t => ?_⟩
    have u := w i X Y t
    rw [e,e] at u
    exact congrArg (fun x : ℚ => 1*x)
      (Rat.cast_injective (α := F) (mul_left_cancel₀ (hc i) u))
  intro h
  obtain ⟨d,t⟩ := h.logical (fun _ => 1)
  refine ⟨d,fun i X Y w => ?_⟩
  have u := t i X Y w
  simp only [one_mul] at u
  rw [e,e,u]

theorem matching (hc : ∀ i, c i ≠ 0) (gap : P.Growing) (comp : Comparable P.n P.m) :
    (Bounded (subgraphs P c) ↔ P.Bounded) ∧
    (SmallOrbits (subgraphs P c) ↔ P.Bounded) ∧
    (SmallRigid (subgraphs P c) ↔ P.Bounded) := by
  have w := logic P c hc gap
  have o : SmallOrbits (subgraphs P c) → P.Bounded := fun h => w.mp (h.width comp)
  exact ⟨w,⟨o,fun h => (symmetric P c h).orbits⟩,fun h => o h.orbits,symmetric P c⟩

end Padding

end TensorFrontier.Hom.Rectangular
