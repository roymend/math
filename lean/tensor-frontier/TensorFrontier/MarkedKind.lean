import TensorFrontier.MarkedDAG

/-! # The marker construction preserves the model, the output and the orbit bound -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym


open MvPolynomial
variable {n w : ℕ} {F : Type} [Field F] {m : Model}

namespace Marked
variable {G I : Type} [Fintype I]

variable (D : DAG F n) (A : Address n D.lift)

theorem raw_parent {g : D.G} {z : Node D.G I} (h : raw g ∈ children D z) : z = wrap g := by
  rcases z with t|t|⟨t,i⟩
  · obtain ⟨_,_,e⟩ := (raw_children D t).mp h
    exact (Sum.inr_ne_inl e).elim
  · rcases (wrap_children D t).mp h with e|⟨_,e⟩
    · exact congrArg wrap (Sum.inl.inj e).symm
    · exact (Sum.inl_ne_inr e).elim
  · exact (Multiset.notMem_zero _ h).elim

theorem mark_parent {g : D.G} {i : I} {z : Node D.G I} (h : mark g i ∈ children D z) :
    z = wrap g := by
  rcases z with t|t|⟨t,j⟩
  · obtain ⟨_,_,e⟩ := (raw_children D t).mp h
    exact (Sum.inl_ne_inr (Sum.inr.inj e)).elim
  · rcases (wrap_children D t).mp h with e|⟨_,e⟩
    · exact (Sum.inr_ne_inl e).elim
    · have e' : g = t := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj e))
      subst t; rfl
  · exact (Multiset.notMem_zero _ h).elim

theorem wrap_parent {g : D.G} {z : Node D.G I} (h : wrap g ∈ children D z) :
    ∃ y, z = raw y ∧ g ∈ D.children y := by
  rcases z with t|t|⟨t,j⟩
  · obtain ⟨y,hy,e⟩ := (raw_children D t).mp h
    have e' : y = g := Sum.inl.inj (Sum.inr.inj e)
    exact ⟨t,rfl,e' ▸ hy⟩
  · rcases (wrap_children D t).mp h with e|⟨_,e⟩
    · exact (Sum.inr_ne_inl e).elim
    · exact (Sum.inl_ne_inr (Sum.inr.inj e)).elim
  · exact (Multiset.notMem_zero _ h).elim

theorem rooted (h : D.Rooted) : (gates D A).Rooted := by
  constructor
  · intro z hz
    obtain ⟨y,_,hy⟩ := wrap_parent D (I := A.I) (g := D.root) hz
    exact h.1 _ hy
  rintro (g|g|⟨g,i⟩)
  · exact Or.inr ⟨wrap g,(wrap_children D g).mpr (Or.inl rfl)⟩
  · rcases h.2 g with rfl|⟨z,hz⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨raw z,(raw_children D _).mpr ⟨g,hz,rfl⟩⟩
  · exact Or.inr ⟨wrap g,(wrap_children D _).mpr (Or.inr ⟨i,rfl⟩)⟩

theorem formula [CharZero F] (h : D.Formula) : (gates D A).Formula := by
  constructor
  · rintro (g|g|⟨g,i⟩)
    · exact ⟨(h.1 g).1,(h.1 g).2.map (Sum.inr_injective.comp Sum.inl_injective)⟩
    · change (Multiset.Nodup (0 : Multiset (Input F n))) ∧
        (raw g ::ₘ univ.val.map (mark (I := A.I) g)).Nodup
      refine ⟨by simp,Multiset.nodup_cons.mpr ⟨?_,univ.nodup.map ?_⟩⟩
      · simp [mark,raw]
      · intro a b he
        exact congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj he))
    · exact ⟨Marker.distinct ..,Multiset.nodup_zero⟩
  · rintro x y (g|g|⟨g,i⟩) u v
    · exact (raw_parent D (I := A.I) (g := g) u).trans (raw_parent D v).symm
    · obtain ⟨a,rfl,ha⟩ := wrap_parent D (I := A.I) (g := g) u
      obtain ⟨b,rfl,hb⟩ := wrap_parent D (I := A.I) (g := g) v
      exact congrArg raw (h.2 _ _ _ ha hb)
    · exact (mark_parent D (g := g) (i := i) u).trans (mark_parent D v).symm

theorem kind [CharZero F] (h : D.Kind m) : (gates D A).Kind m := by
  refine ⟨fun e => formula D A (h.1 e),?_⟩
  rintro e (g|g|⟨g,i⟩) eq
  · change ((D.children g).map (wrap (I := A.I))).card ≤ 1
    rw [Multiset.card_map]
    exact h.2 e g eq
  · contradiction
  · exact Nat.zero_le _

theorem small (s : D.SmallOrbits w) : (gates D A).SmallOrbits w := by
  let _ : DecidableEq (Node D.G A.I) := fun x y => Classical.propDecidable (x = y)
  have key (g : D.G) (f : D.G → Node D.G A.I) :
      (univ.image (fun π => f (D.lift π g))).card ≤ w := by
    have eq : univ.image (fun π => f (D.lift π g)) =
        (univ.image fun π => D.lift π g).image f := (image_image ..).symm
    exact (congrArg card eq).le.trans (card_image_le.trans (s g))
  rintro (g|g|⟨g,i⟩)
  · exact key g raw
  · exact key g wrap
  · exact key g (fun y => mark y i)

end Marked

end TensorFrontier.Hom.Sym
