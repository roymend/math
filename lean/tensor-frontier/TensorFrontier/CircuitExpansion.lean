import TensorFrontier.Multipliers
import TensorFrontier.GateNames
import TensorFrontier.Dyadic

/-!
# Polynomial gate orbits give bounded expressions

For an addition gate average its children. For a product gate use all
power sums in the multiplier algebra. In a skew product the at most
one internal child is dealt with separately. For formulas we keep the
ancestor names and charge an index sum only for a newly used name.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

open MvPolynomial
variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}
variable {i j : Name n} {f g : Term F n} {p q : R F n}

variable [CharZero F]

def Reachable (m : Model) (k : ℕ) (S : Finset (Name n)) (p : R F n) :=
  ∃ U, S ⊆ U ∧ U.card ≤ k ∧ Scoped m k U p

theorem Reachable.down (h : Reachable m k S p) : Scoped m k S (avg S p) := by
  obtain ⟨U,u,bd,t⟩ := h
  exact t.average u bd

theorem Reachable.power (h : Reachable m k S p) (no : m ≠ .abp) (r : ℕ) :
    avg S (p^r) ∈ multipliers F m k S := by
  obtain ⟨U,u,bd,t⟩ := h
  have e := (t.pow no r).average u bd
  exact mem_multipliers.mpr fun q hq => Described.mul hq e no

theorem internal_prod {L : Multiset (R F n)} (s : (moves F n).bag.Supports S L)
    (small : m = .abp → L.card ≤ 1) (h : ∀ p ∈ L, Reachable m k S p) :
    Scoped m k S L.prod := by
  by_cases no : m = .abp
  · have le := small no
    have a := sum_scoped s (m := m) (k := k) (fun p hp => (h p hp).down)
    have either : L.prod = 1 ∨ L.prod = L.sum := by
      clear h s a small
      induction L using Multiset.induction_on with
      | empty => simp
      | cons p L ih =>
        have z : L = 0 := Multiset.card_eq_zero.mp (by
          rw [Multiset.card_cons] at le;omega)
        simp [z]
    rcases either with e|e
    · rw [e];exact Described.one
    rwa [e]
  exact scoped_of_mem (product_member s (fun _ hp r => (h _ hp).power no r))

namespace DAG
variable {D : DAG F n} {g h : D.G} {L : List (Data F n)}

theorem at_gate (kind : D.Kind m) (space : S.card+2 ≤ k)
    (fix : (act F n).Supports S (D.data g))
    (ih : ∀ h ∈ D.children g, Reachable m k S (D.val h)) :
    Scoped m k S (D.val g) := by
  have a : (moves F n).bag.Supports S (D.data g).1 :=
    fun π hp => congrArg Prod.fst (fix π hp)
  have b : (moves F n).bag.Supports S (D.data g).2 :=
    fun π hp => congrArg Prod.snd (fix π hp)
  have ins (p) (hp : p ∈ (D.data g).1) (r : ℕ) :
      avg S (p^r) ∈ multipliers F m k S := by
    obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hp
    exact input_power r v space
  have sub (p) (hp : p ∈ (D.data g).2) : Reachable m k S p := by
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hp
    exact ih v hv
  rw [D.eq,combine]
  split
  · rename_i prod
    have bound (ab : m = .abp) : (D.data g).2.card ≤ 1 := by
      simpa [data] using kind.2 ab _ prod
    rw [mul_comm]
    exact mem_multipliers.mp (product_member a ins) _ (internal_prod b bound sub)
  · apply Described.add
    · apply sum_scoped a
      intro p hp
      simpa only [pow_one] using scoped_of_mem (ins p hp 1)
    exact sum_scoped b (fun p hp => (sub p hp).down)

theorem expansion (r : Room b n) (small : D.SmallOrbits (n^b)) (kind : D.Kind m)
    (g : D.G) (t : D.Trace g L) :
    Scoped m (K b + K b) (labels L) (D.val g) := by
  induction g using D.induction generalizing L with
  | step g ih =>
    have l := t.bound r small
    apply at_gate kind (by unfold K; omega) t.support
    intro h hh
    by_cases f : m = .formula
    · have u := t.cons (kind.1 f) hh
      have a := u.bound r small
      exact ⟨_,t.nest r small (kind.1 f) hh,by unfold K;omega,ih _ hh u⟩
    have u := D.trace h
    have s := u.bound r small
    refine ⟨labels L ∪ labels [D.data h],subset_union_left,
      (card_union_le ..).trans (by unfold K;omega),?_⟩
    exact Described.extend (ih _ hh u) (by simp [budgetAt,f]) subset_union_right

theorem expanded (r : Room b n) (small : D.SmallOrbits (n^b)) (kind : D.Kind m) :
    Described m (K b + K b) ∅ (D.val D.root) := by
  have t := expansion r small kind D.root (D.trace D.root)
  simpa [root_empty,Scoped,budgetAt] using t

end DAG

theorem Symmetric.expanded {P : ∀ n, R F n} (h : Symmetric m P) :
    ∃ k N : ℕ, ∀ n ≥ N, Described m k ∅ (P n) := by
  obtain ⟨s,sp,small⟩ := h
  obtain ⟨b,N,sb⟩ := absorb sp
  obtain ⟨M,ready⟩ := room b
  refine ⟨K b + K b,N+M,?_⟩
  intro n hn
  obtain ⟨D,kind,orb,eq⟩ := small n
  rw [← eq]
  exact DAG.expanded (ready n (by omega)) (fun g => (orb g).trans (sb n (by omega))) kind


end TensorFrontier.Hom.Sym
