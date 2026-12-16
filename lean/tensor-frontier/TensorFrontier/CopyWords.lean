import TensorFrontier.CutCopies

/-! # One symbol substitution for the amplified graph -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Additive
open Paired
variable {n r : ℕ} {B : Type}

abbrev Cell (r : ℕ) (B : Type) := Fin r × Bool × Port B
abbrev Graph (n r : ℕ) (B : Type) := Network ((Fin r × Fin n × Bool) × B)

def enter (v : Fin n) (p : Cell r B) := slot (p.1,v,p.2.1) p.2.2

def table (K : Graph n r B) : Blocks (Cell r B) n :=
  fun v w i j => decide (K.mate (enter v i) = enter w j)

theorem table_inj (G H : Graph n r B) (eq : table G = table H) : G = H := by
  apply network_inj
  rintro ⟨⟨⟨l,v,b⟩,x⟩,i⟩
  obtain ⟨⟨⟨⟨k,w,c⟩,y⟩,j⟩,e⟩ : ∃ z, H.mate (((l,v,b),x),i) = z := ⟨_,rfl⟩
  have h := congrFun (congrFun (congrFun (congrFun eq v) w) (l,b,x,i)) (k,c,y,j)
  simp only [table,enter,slot,e,decide_true] at h
  rw [e]
  exact of_decide_eq_true h

def repeatLetter (r : ℕ) (R : Scheme B) (b : Bool) (M : Relation (Fin 3)) :
    Relation (Cell r B) :=
  fun i j => decide (i.1 = j.1) && Paired.letter R b M i.2 j.2

theorem transform (G : Subcubic (Fin n)) (R : Scheme B) (K : Graph n r B)
    (hc : connects R (G.double.copies r) K) :
    (word G).map (convert (repeatLetter r R)) = encode (sizeTag G.total) (table K) := by
  apply convert_eq
  intro v w
  funext ⟨l,x,i⟩ ⟨k,y,j⟩
  simp only [repeatLetter,Paired.letter,Scheme.letter,table,enter,hc (l,v,x) i]
  cases R.route i with
  | inr a =>
    simp [route,slot_eq,and_assoc]
  | inl t =>
    simp only [route,slot_eq,layer_spec]
    simp [Network.copies,Prod.ext_iff,and_assoc]

end TensorFrontier.Cubic.Hardness.Additive
