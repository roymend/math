import TensorFrontier.RectSharing

/-!
# Rigidity and size of the shared circuit

An extension must preserve the level of each expression, by following
a path from the fixed output. The converse induction, from inputs
to gates, identifies the image uniquely from its level, label and
multiset of children. The size counts every wire.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Tree
variable {A B R : Type} {d s t : ℕ}

variable {X Y F : Type} [Field F] {r : Vertex (Label F X Y)}
  {S : Finset (Vertex (Label F X Y))}

omit [Field F] in
theorem unchange (p : Rearrange X Y) :
    Function.LeftInverse (change (F := F) p⁻¹) (change p) := by
  rintro (c|⟨i,j⟩)
  · rfl
  simp [change]

namespace Frame
variable (h : Frame r S s)

def compile : Circuit F X Y where
  G := ↥S
  root := ⟨r,h.mem⟩
  level v := v.val.1
  op v := symbol v.val
  children := h.sub
  earlier v w b := Nat.le_of_eq (step ((h.member v w).mp b))
  rooted w := by
    constructor
    · intro e
      obtain ⟨v,b,o⟩ := h.above _ w.property (fun a => e (Subtype.ext a))
      exact ⟨⟨v,b⟩,(h.member ⟨v,b⟩ w).mpr o⟩
    rintro ⟨v,a⟩ eq
    subst w
    have t : r.1 + 1 = v.val.1 := step ((h.member _ _).mp a)
    have := h.le _ v.property
    omega
  inputs v i a := by
    apply Multiset.map_injective (Subtype.val_injective (p := fun x => x ∈ S))
    rw [h.restore,Tree.input a]
    simp [kids]
  uniqueLabel v w _ a b := Subtype.ext ((Tree.input a).trans (Tree.input b).symm)
  val v := fold leaf v.val.2
  computes v := by
    have t := fold_kids leaf v.val
    rw [← h.restore,Multiset.map_map] at t
    exact t

theorem size : h.compile.size ≤ s + s*s := by
  change Fintype.card ↥S + ∑ v, (h.sub v).card ≤ _
  have a : Fintype.card ↥S ≤ s := by simpa using h.count
  have b (v : ↥S) : (h.sub v).card ≤ s := by
    rw [sub,Multiset.card_map]
    exact h.wires _ v.property
  apply Nat.add_le_add a
  refine (sum_le_sum (s := univ) (fun v _ => b v)).trans ?_
  rw [sum_const,smul_eq_mul,card_univ]
  exact Nat.mul_le_mul_right s a

theorem by_level {p : Rearrange X Y} {e : Equiv.Perm ↥S} (a : h.compile.Extends p e)
    (v : ↥S) : (e v).val.1 = v.val.1 := by
  have root : e ⟨r,h.mem⟩ = ⟨r,h.mem⟩ := a.1
  refine h.down (P := fun w => ∀ hw : w ∈ S, (e ⟨w,hw⟩).val.1 = w.1)
    (fun _ => by rw [root]) ?_ v.val v.property v.property
  intro u b ih w c t
  have m : (⟨w,t⟩ : ↥S) ∈ h.sub ⟨u,b⟩ := (h.member _ _).mpr c
  have z : e ⟨w,t⟩ ∈ h.sub (e ⟨u,b⟩) := by
    rw [show h.sub (e ⟨u,b⟩) = (h.sub ⟨u,b⟩).map e from a.2.2 ⟨u,b⟩]
    exact Multiset.mem_map_of_mem _ m
  have j := step ((h.member _ _).mp z)
  rw [ih b,← step c] at j
  exact Nat.succ.inj j

theorem forced {p : Rearrange X Y} {e : Equiv.Perm ↥S} (a : h.compile.Extends p e)
    (v : ↥S) : (e v).val = relabel (change p) v.val := by
  induction v using h.compile.induction with
  | step v ih =>
    refine Tree.ext ?_ ?_ ?_
    · exact h.by_level a v
    · rw [symbol_relabel]
      exact a.2.1 v
    have m : h.sub (e v) = (h.sub v).map e := a.2.2 v
    rw [kids_relabel,← h.restore v,← h.restore (e v),m,Multiset.map_map,Multiset.map_map]
    exact Multiset.map_congr rfl ih

theorem rigid (a : ∀ p : Rearrange X Y, relabel (change p) r = r) :
    h.compile.Rigid := by
  intro p
  let u := h.perm _ _ (unchange p) (a p)
  refine ⟨u,⟨Subtype.ext (a p),fun v => symbol_relabel _ v.val,
    h.sub_perm _ _ (unchange p) (a p)⟩,fun e he => ?_⟩
  exact Equiv.ext fun v => Subtype.ext (h.forced he v)

end Frame

theorem circuit {u : Layer (Label F X Y) d} (h : Fits u s)
    (a : ∀ p : Rearrange X Y, subst (change p) u = u) :
    ∃ D : Circuit F X Y, D.val D.root = fold leaf u ∧ D.Rigid ∧ D.size ≤ s+s*s := by
  obtain ⟨S,t⟩ := h
  exact ⟨t.compile,rfl,t.rigid fun p => congrArg (Sigma.mk d) (a p),t.size⟩

end Tree

end TensorFrontier.Hom.Rectangular
