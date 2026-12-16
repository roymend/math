import TensorFrontier.DoubleCut
import TensorFrontier.PortSchemes

/-!
# Encoding and transforming graphs of degrees one through three

The input matrix gives the actual ports, including fixed points for
unused ports. Its header gives the order and total degree in unary.
A single finite letter substitution implements both the doubling and
the subsequent graph replacement.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness.Paired

variable {n : ℕ} {B V : Type}

def sizeTag (d : ℕ) : Parameter := (List.replicate d true,[])

def source (G : Subcubic (Fin n)) : Blocks (Fin 3) n :=
  fun v w i j => decide (G.mate (v,i) = (w,j))

def word (G : Subcubic (Fin n)) := encode (sizeTag G.total) (source G)

theorem source_inj (G H : Subcubic (Fin n)) (eq : source G = source H) : G = H := by
  have a : G.mate = H.mate := by
    funext ⟨v,i⟩
    have h : ∀ w j, source G v w i j = source H v w i j := by
      rw [eq]
      exact fun _ _ => rfl
    simpa [source] using h (H.mate (v,i)).1 (H.mate (v,i)).2
  cases G
  cases H
  simp_all

def slot (v : V) (p : Port B) : Port (V × B) := ((v,p.1),p.2)

theorem slot_eq {v w : V} {x y : Port B} :
    slot v x = slot w y ↔ v = w ∧ x = y := by simp [slot,Prod.ext_iff,and_assoc]

abbrev Output (n : ℕ) (B : Type) := Network ((Fin n × Bool) × B)

def packed (K : Output n B) : Blocks (Bool × Port B) n := fun v w i j =>
  decide (K.mate (slot (v,i.1) i.2) = slot (w,j.1) j.2)

theorem packed_inj (G H : Output n B) (eq : packed G = packed H) : G = H := by
  apply network_inj
  rintro ⟨⟨⟨v,b⟩,x⟩,i⟩
  obtain ⟨⟨⟨⟨w,c⟩,y⟩,j⟩,e⟩ : ∃ z, H.mate (((v,b),x),i) = z := ⟨_,rfl⟩
  have h := congrFun (congrFun (congrFun (congrFun eq v) w) (b,x,i)) (c,y,j)
  simp only [packed,slot,e,decide_true] at h
  rw [e]
  exact of_decide_eq_true h

/-- A pair of positions in one layer reads the original edges.
Between the layers only the fixed points become edges. -/
def layer (b : Bool) (M : Relation (Fin 3)) (x y : Bool) : Relation (Fin 3) :=
  fun i j => decide (M i j = true ∧ (if b then !x else x) = y)

theorem layer_spec (G : Subcubic (Fin n)) (v w : Fin n) (x y : Bool) (i j : Fin 3) :
    layer (decide (v=w)) (source G v w) x y i j =
      decide (G.double.mate ((v,x),i) = ((w,y),j)) := by
  by_cases h : (G.mate (v,i)).1 = w
  · simp [layer,source,Subcubic.double,Subcubic.put,Prod.ext_iff,h,
      eq_comm (a := w) (b := v),and_comm]
  · simp [layer,source,Subcubic.double,Subcubic.put,Prod.ext_iff,h]

variable (R : Scheme B)

def letter (b : Bool) (M : Relation (Fin 3)) : Relation (Bool × Port B) :=
  fun i j => R.letter (b && decide (i.1 = j.1)) (layer b M i.1 j.1) i.2 j.2

def route (H : Network V) (v : V) (r : Fin 3 ⊕ Port B) : Port (V × B) :=
  match r with
  | .inl i => slot (H.mate (v,i)).1 (R.pin (H.mate (v,i)).2)
  | .inr a => slot v a

def connects (H : Network V) (K : Network (V × B)) :=
  ∀ v i, K.mate (slot v i) = route R H v (R.route i)

theorem translate (G : Subcubic (Fin n)) (K : Output n B) (hc : connects R G.double K) :
    (word G).map (convert (letter R)) = encode (sizeTag G.total) (packed K) := by
  apply convert_eq
  intro v w
  funext ⟨x,i⟩ ⟨y,j⟩
  simp only [letter,Scheme.letter,packed,hc (v,x) i]
  cases R.route i with
  | inr a => simp [route,slot_eq]
  | inl k =>
    simp only [route,slot_eq,layer_spec]
    simp [Prod.ext_iff]

open Node Girth

theorem small (H : Network V) : connects smallRule H H.inflate := by
  rintro v ⟨x,i⟩
  cases x <;> fin_cases i <;> rfl

theorem large {X : Type} (H : Network V) (D : Plug X) :
    connects (largeRule D) H (Girth.replace H D) := by
  rintro v ⟨x|⟨l,z⟩,i⟩
  · change start H D v (entry.symm (x,i)) = _
    simp only [largeRule,request]
    rcases entry.symm (x,i) with j|⟨l,b⟩ <;> rfl
  · change resume D v l z i = _
    simp only [largeRule,request,resume]
    split <;> rfl

end TensorFrontier.Cubic.Hardness.Paired
