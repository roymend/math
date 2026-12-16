import TensorFrontier.ContrastMotion
import TensorFrontier.MatchingWidth

/-!
# Carrying the parity game through all exterior tests

For a pair of currently compared positions the translation is only
required to be symmetric at that pair of colors. This suffices even
at a reference cell, whose entry involves a sum over other letters.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

open MvPolynomial Parity
variable {n m k d : ℕ} {M : Fin n → Fin m → Bool}
  (A : Side M k (alphabet k)) (B : Side (Function.swap M) k (alphabet k)) (o : Fin k)

def translate (D : Matrix k) : Renaming k (alphabet k) :=
  fun i => ⟨slide D i,slide D i,slide_twice D i,slide_twice D i⟩

def palette : Palette k n where
  shade := A.color o
  send D := A.rename (translate D)
  depends D E x h := by
    apply A.depends o
    apply Equiv.ext
    intro u
    change slide D _ _ = slide E _ _
    simp [slide,h]

abbrev Entry := MvPolynomial Unit ℚ
abbrev Board (n m : ℕ) := Fin n × Fin m → Entry

def Linked (c : Row k) (P Q : Board n m) :=
  ∀ D : Matrix k, Correct c D → ∀ x y,
    D (A.color o x) (B.color o y) = D (B.color o y) (A.color o x) →
      P (x,y) = Q (A.rename (translate D) x,B.rename (translate D) y)

theorem linked_input (c : Row k) (W : Finset (Pair k)) (u : ℚ) :
    Linked A B o c (input A B o (test 0) W u) (input A B o (test c) W u) := by
  intro D h x y e
  apply move_input
  intro a b
  have eq := translated h (A.color o x,a) (B.color o y,b) e
  simp only [test,eq,move]
  rfl

theorem linked_dye {c : Row k} {P Q : Board n m}
    (h : Linked A B o c P Q) {S : Mask (Fin n) (Fin m)} (s : S ∈ masks A B)
    (t : ℚ) : Linked A B o c (dye S t P) (dye S t Q) := by
  intro D e x y a
  unfold dye
  rw [h _ e x y a]
  simp only [mask_move (A.fixes (translate D)) (B.fixes (translate D)) _ _ s]
  split_ifs <;> rfl

def readValue (P : Entry) := eval (fun _ => (0 : ℚ)) P
def matrix (P : Board n m) : Counting.Table n m := fun x y => readValue (P (x,y))

theorem game {c : Row k} {P Q : Board n m}
    (room : d+1 < k) (h : Linked A B o c P Q) :
    Counting.Indist d (matrix P) (matrix Q) :=
  parity_game o (palette A o) (palette B o) c room _ _
    (fun D e x y s => congrArg readValue (h D e x y s))

def calculate (M : Fin n → Fin m → Bool) (P : Counting.Table n m) :=
  orbit M (Function.uncurry P)

theorem read_orbit (P : Board n m) :
    readValue (orbit M P) = calculate M (matrix P) := by
  simp only [calculate,matrix,Function.uncurry,readValue,orbit,term,map_sum,map_prod]
  refine sum_congr rfl fun p _ => prod_congr rfl fun z _ => ?_
  split <;> simp

theorem agree {c : Row k} {P Q : Board n m}
    (room : d+1 < k) (w : Counting.WidthLE d (calculate M))
    (L : List (Mask (Fin n) (Fin m))) (sub : ∀ S ∈ L, S ∈ masks A B)
    (h : Linked A B o c P Q) :
    readValue (restricted M L P) = readValue (restricted M L Q) := by
  induction L generalizing P Q with
  | nil =>
    rw [initial,initial,read_orbit,read_orbit]
    exact w _ _ (game A B o room h)
  | cons S L ih =>
    obtain ⟨D,a,_,ha⟩ := samples (F := ℚ) (cells (Fin n) (Fin m)+1) (score S M)
    rw [step M S L D a ha,step M S L D a ha]
    unfold readValue
    rw [map_sum,map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul,map_mul]
    exact congrArg (_ * ·) (ih (fun i hi => sub i (List.mem_cons_of_mem _ hi))
      (linked_dye A B o h (sub _ List.mem_cons_self) t))

include o in
theorem agree_output (c : Row k) (room : d+1 < k) (w : Counting.WidthLE d (calculate M)) :
    readValue (output A B (test 0)) = readValue (output A B (test c)) := by
  obtain ⟨D,a,_,ha⟩ := samples (F := ℚ) (cells (Fin n) (Fin m)+1) (Sq k)
  rw [extract A B o _ D a ha,extract A B o _ D a ha]
  simp only [readValue,map_sum,map_mul]
  exact sum_congr rfl fun W _ => congrArg (_ * ·) (sum_congr rfl fun u _ =>
    congrArg (_ * ·) (agree A B o room w _ (fun _ s => s) (linked_input A B o c W u)))

end TensorFrontier.Hom.Inj.Saturated
