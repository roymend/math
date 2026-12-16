import TensorFrontier.MatrixWords

/-! # Faithfulness of the word encoding and local substitutions -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness

variable {A B : Type} {n m : ℕ} {p q : Parameter}

def matrix (G : Network (Fin n)) : Blocks (Fin 3) n :=
  fun v w i j => decide (G.mate (v,i) = (w,j))

def inside (v : Fin n) (p : Port B) : Port (Fin n × B) := ((v,p.1),p.2)

def block (K : Network (Fin n × B)) : Blocks (Port B) n :=
  fun v w i j => decide (K.mate (inside v i) = inside w j)

theorem network_inj {V : Type} (G H : Network V) (e : ∀ z, G.mate z = H.mate z) : G = H := by
  cases G
  cases H
  simp only [Network.mk.injEq]
  exact funext e

theorem matrix_inj (G H : Network (Fin n)) (e : matrix G = matrix H) : G = H := by
  apply network_inj
  rintro ⟨v,i⟩
  have h : ∀ w j, matrix G v w i j = matrix H v w i j := by rw [e]; exact fun _ _ => rfl
  simpa [matrix] using h (H.mate (v,i)).1 (H.mate (v,i)).2

theorem block_inj (G H : Network (Fin n × B)) (e : block G = block H) : G = H := by
  apply network_inj
  rintro ⟨⟨v,x⟩,i⟩
  have h := congrFun (congrFun (congrFun e v) (H.mate ((v,x),i)).1.1) (x,i)
  have a := congrFun h ((H.mate ((v,x),i)).1.2,(H.mate ((v,x),i)).2)
  simpa [block,inside] using a

theorem matching {M : Blocks A n} {N : Blocks A m} (e : encode p M = encode q N) :
    n = m ∧ p = q := by
  constructor
  · calc
      _ = _ := (count_size p M).symm
      _ = _ := by rw [e]
      _ = _ := count_size q N
  · calc
      _ = _ := (recover p M).symm
      _ = _ := by rw [e]
      _ = _ := recover q N

theorem matching_data {M N : Blocks A n} (e : encode p M = encode p N) : M = N :=
  body_inj M N (List.append_cancel_left e)

/-- A fixed rule for each port within a block. A port is either
connected locally or sent along one of the three original edges. -/
structure Scheme (B : Type) where
  route : Port B → Fin 3 ⊕ Port B
  pin : Fin 3 → Port B

namespace Scheme
variable (R : Scheme B) (G : Network (Fin n)) (K : Network (Fin n × B))

def next (v : Fin n) (r : Fin 3 ⊕ Port B) : Port (Fin n × B) :=
  match r with
  | .inl i => inside (G.mate (v,i)).1 (R.pin (G.mate (v,i)).2)
  | .inr t => inside v t

def Connects :=
  ∀ v i, K.mate (inside v i) = R.next G v (R.route i)

def letter (b : Bool) (M : Relation (Fin 3)) : Relation (Port B) := fun i j =>
  match R.route i with
  | .inl k => decide (∃ t, M k t = true ∧ R.pin t = j)
  | .inr a => decide (b = true ∧ a = j)

theorem inside_eq {v w : Fin n} {x y : Port B} :
    inside v x = inside w y ↔ v = w ∧ x = y := by
  simp [inside, Prod.ext_iff,and_assoc]

theorem translate (hc : R.Connects G K) (p : Parameter) :
    (encode p (matrix G)).map (convert R.letter) = encode p (block K) := by
  apply convert_eq
  intro v w
  funext i j
  simp only [letter,block,hc v i]
  cases R.route i with
  | inr a => simp [next,inside_eq]
  | inl k =>
    simp only [next,inside_eq]
    simp [matrix,Prod.ext_iff]

end Scheme

end TensorFrontier.Cubic.Hardness
