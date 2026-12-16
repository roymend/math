import TensorFrontier.RectTrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting distinct subexpressions

A frame is a finite set of expressions closed under passing to
children. Every expression in the set is reachable from the root.
We bound both its cardinality and its largest fan-in.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Tree
variable {A B R : Type} {d s t : ℕ}

structure Frame (u : Vertex A) (S : Finset (Vertex A)) (s : ℕ) : Prop where
  mem : u ∈ S
  closed : ∀ v ∈ S, ∀ w ∈ kids v, w ∈ S
  le : ∀ v ∈ S, v.1 ≤ u.1
  above : ∀ w ∈ S, w ≠ u → ∃ v ∈ S, w ∈ kids v
  count : S.card ≤ s
  wires : ∀ v ∈ S, (kids v).card ≤ s

def Fits (x : Layer A d) (s : ℕ) := ∃ S, Frame ⟨d,x⟩ S s

theorem Fits.mono {x : Layer A d} (h : Fits x s) (l : s ≤ t) : Fits x t := by
  obtain ⟨S,r⟩ := h
  exact ⟨S,{r with count := r.count.trans l,wires := fun v a => (r.wires v a).trans l}⟩

theorem fits_tip (a : A) : Fits (tip a) 1 := by
  refine ⟨{⟨0,tip a⟩},by constructor <;> simp [kids]⟩

theorem fits_fork (o : Bool) (l : Multiset (Layer A d)) (h : ∀ x ∈ l, Fits x s) :
    Fits (fork o l) (1 + l.card*(s+1)) := by
  let I := l.toFinset
  have g : ∀ i : ↥I, ∃ S, Frame (⟨d,i.val⟩ : Vertex A) S s :=
    fun i => h i.val (Multiset.mem_toFinset.mp i.property)
  choose S c using g
  let r : Vertex A := ⟨d+1,fork o l⟩
  let D := univ.biUnion S
  let T := insert r D
  have m {i} {v} (a : v ∈ S i) : v ∈ T := mem_insert_of_mem (mem_biUnion.mpr
    ⟨i,mem_univ i,a⟩)
  have split {v} (a : v ∈ T) : v = r ∨ ∃ i, v ∈ S i := by
    simpa only [T,D,mem_insert,mem_biUnion,mem_univ,true_and] using a
  have y : kids r = l.map (Sigma.mk d) := rfl
  refine ⟨T,mem_insert_self ..,?_,?_,?_,?_,?_⟩
  · intro v av w hw
    rcases split av with eq|⟨i,hi⟩
    · rw [eq,y] at hw
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hw
      exact m (c ⟨x,Multiset.mem_toFinset.mpr hx⟩).mem
    exact m ((c i).closed _ hi _ hw)
  · intro v av
    rcases split av with eq|⟨i,hi⟩
    · exact eq ▸ le_rfl
    exact ((c i).le _ hi).trans (Nat.le_succ _)
  · intro v av e
    obtain ⟨i,hi⟩ := (split av).resolve_left e
    by_cases a : v = ⟨d,i.val⟩
    · exact ⟨r,mem_insert_self ..,by
        rw [y,a];exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mp i.property)⟩
    obtain ⟨u,b,w⟩ := (c i).above _ hi a
    exact ⟨u,m b,w⟩
  · have e : D.card ≤ l.card*s := by
      refine (card_biUnion_le).trans ((sum_le_sum (fun i _ => (c i).count)).trans ?_)
      rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe]
      exact Nat.mul_le_mul_right s (Multiset.toFinset_card_le _)
    have := card_insert_le r D
    dsimp only [T]
    rw [mul_add,mul_one]
    omega
  intro v av
  rcases split av with eq|⟨i,hi⟩
  · rw [eq,y,Multiset.card_map,mul_add,mul_one]
    omega
  have p : 0 < l.card := Multiset.card_pos_iff_exists_mem.mpr
    ⟨i.val,Multiset.mem_toFinset.mp i.property⟩
  exact ((c i).wires _ hi).trans (by
    have := Nat.mul_le_mul_right s p
    rw [mul_add,mul_one]
    omega)

theorem Frame.down {r : Vertex A} {S} (h : Frame r S s)
    {P : Vertex A → Prop} (start : P r)
    (descend : ∀ v ∈ S, P v → ∀ w ∈ kids v, P w) (v) (hv : v ∈ S) : P v := by
  suffices ∀ k w, w ∈ S → r.1 < w.1+k → P w from this (r.1+1) v hv (by omega)
  intro k
  induction k with
  | zero => intro w a b;have := h.le w a;omega
  | succ k ih =>
    intro w a b
    by_cases e : w = r
    · exact e.symm ▸ start
    obtain ⟨u,i,l⟩ := h.above w a e
    exact descend u i (ih u i (by have := step l;omega)) w l

end Tree

end TensorFrontier.Hom.Rectangular
