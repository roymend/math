import TensorFrontier.Obstruction
import TensorFrontier.Single

/-!
# Width of every representation of the same polynomial

The alternatives have no length, degree, volume, reduction, sign or
uniformity restrictions. Only the original expression needs the indicated
noncancellation or room hypothesis. These results do not use spectral
flats, circuit lower bounds, or a polynomial degree bound on the source.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

variable {F : Type} [Field F] {m : Model} {k n : ℕ}

def Presented (m : Model) (k : ℕ) (p : MvPolynomial (Fin n × Fin n) F) :=
  ∃ (J : Type) (_ : Fintype J) (H : J → Pattern) (z : J → F),
    p = source H z n ∧ ∀ j, (H j).Width m k

def Representable (m : Model) (p : ∀ n, MvPolynomial (Fin n × Fin n) F) :=
  ∃ k, ∀ n, Presented m k (p n)

theorem Detects.not_presented {S : Net} {p : MvPolynomial (Fin n × Fin n) F}
    (d : Detects S p) (bad : ∀ (Q : Pattern) B, Q.Width m k → ¬Net.Eligible S Q B) :
    ¬Presented m k p := by
  rintro ⟨J,inst,H,z,eq,w⟩
  obtain ⟨j,B,_,he⟩ := d J H z eq
  exact bad _ B (w j) he

namespace Signed
variable {P : Signed F} {a L : ℕ}

theorem Bounded.presentation (h : P.Bounded m) : Representable m P.poly := by
  obtain ⟨k,w⟩ := h
  exact ⟨k,fun n => ⟨P.T n,P.index n,P.G n,P.c n,rfl,w n⟩⟩

variable [CharZero F]

theorem any_representation (ha : 0 < a) (hl : 1 ≤ L) {R : ℕ}
    (admissible : ∀ n ≥ R, P.Regime a L n) (fit : P.Fits)
    (h : Representable m P.poly) : P.Bounded m := by
  obtain ⟨b,present⟩ := h
  let J := 2*(16*L)+8
  obtain ⟨G,t,ob⟩ := obstruction m b
  let S : Net := ⟨G,t.regular⟩
  obtain ⟨k,hk⟩ := short_of_width (exclusion m) t (copiesNeeded S a) (copies_pos S ha)
  obtain ⟨N,hN⟩ := dyadic J (copiesNeeded S a + J) (by unfold J; omega)
  apply bounded_of_eventually (k := k) (N := R+N) fit
  intro n hn i
  by_contra bad
  obtain ⟨B,he,short⟩ := hk _ bad
  obtain ⟨p,big,lo,hi⟩ := hN n (by omega)
  have r := (admissible n (by omega)).recover (S := S) fit ha hl he short
    (show J ≤ 2^p by omega) (by omega) lo hi
  exact r.detects.not_presented ob (present n)

theorem representation (m : Model) (v : P.Total) (hh : P.WideLists) :
    Representable m P.poly ↔ P.Bounded m := by
  obtain ⟨L,hl,R,h⟩ := hh
  exact ⟨any_representation (a := 1) Nat.one_pos hl (R := R)
    (fun n hn => Or.inl ⟨rfl,v n,h n hn⟩) v.fit,Bounded.presentation⟩

theorem representation_slack (m : Model) (ha : 0 < a) (v : P.Margin a) :
    Representable m P.poly ↔ P.Bounded m :=
  ⟨any_representation ha (L := 1) Nat.one_pos (R := 0)
    (fun n _ => Or.inr (v n)) (v.fit ha),Bounded.presentation⟩

theorem representation_positive (m : Model) (nc : ∀ n, NoCancellation (P.c n)) :
    Representable m P.poly ↔ P.Bounded m := by
  refine ⟨?_,Bounded.presentation⟩
  rintro ⟨b,present⟩
  obtain ⟨G,t,ob⟩ := obstruction m b
  let S : Net := ⟨G,t.regular⟩
  obtain ⟨k,hk⟩ := short_of_width (exclusion m) t 1 Nat.one_pos
  obtain ⟨N,hN⟩ := dyadic 4 (1 + overhead S) (by decide)
  apply bounded_tail (k := k) (N := N+1)
  intro n hn i
  by_contra bad
  obtain ⟨B,he,_⟩ := hk _ bad
  obtain ⟨p,big,lo,_⟩ := hN n (by omega)
  have r : Recovers S (P.G n) (P.c n) n (P.degree n) (2^p) :=
    recover_positive (nc n) he (fun j => (nc n).degree (by omega) j) big lo
  exact r.detects.not_presented ob (present n)

end Signed

theorem Single.representation (F : Type) [Field F] [CharZero F] (P : ℕ → Pattern)
    (m : Model) : Representable m (fun n => (P n).polynomial F n) ↔ Single.Bounded P m := by
  have h := (Signed.representation_positive m (Single.positive F P)).trans
    (Single.iff_bound F P m)
  have eq : (Single.list F P).poly = fun n => (P n).polynomial F n := funext (Single.poly F P)
  rw [eq] at h
  exact h

end TensorFrontier.Hom
