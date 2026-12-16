import TensorFrontier.ActiveMotion
import Mathlib.GroupTheory.Perm.Basic

/-!
# Independent permutations of letters

The reference slot of each color remains fixed. Unused positions
receive an arbitrary default color for defining the logical game.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

abbrev Renaming (k q : ℕ) := Fin k → Equiv.Perm (Fin q)

namespace Side
variable {X Y : Type} [Fintype X] {M : X → Y → Bool} {k q : ℕ}
  (A : Side M k q) (o : Fin k)

def color (x : X) : Fin k :=
  if h : ∃ s, A.site s = x then h.choose.1 else o

theorem site_color (s) : A.color o (A.site s) = s.1 := by
  unfold color
  split
  next h => exact congrArg Prod.fst (A.site.injective h.choose_spec)
  next h => exact (h ⟨_,rfl⟩).elim

@[simp] theorem pos_color (i u) : A.color o (A.pos i u) = i := A.site_color o _
@[simp] theorem ref_color (i) : A.color o (A.ref i) = i := A.site_color o _

def act (f : Renaming k q) (x : X) :=
  if h : x ∈ A.active then
    let z := (mem_image.mp h).choose
    A.pos z.1 (f z.1 z.2)
  else x

theorem act_pos (f : Renaming k q) (i u) :
    A.act f (A.pos i u) = A.pos i (f i u) := by
  have e := A.inside i u
  have d : (mem_image.mp e).choose = (i,u) := by
    have a := A.pos_eq.mp (mem_image.mp e).choose_spec.2
    exact Prod.ext a.1 a.2
  simp only [act,dite_eq_left e,d]

theorem act_out (f : Renaming k q) {x} (h : A.Out x) : A.act f x = x :=
  dite_eq_right h

theorem compose (f g : Renaming k q) (h : ∀ i u, f i (g i u) = u) (x : X) :
    A.act f (A.act g x) = x := by
  by_cases e : x ∈ A.active
  · obtain ⟨⟨i,u⟩,_,rfl⟩ := mem_image.mp e
    rw [act_pos,act_pos,h]
  rw [A.act_out g e,A.act_out f e]

def rename (f : Renaming k q) : Equiv.Perm X where
  toFun := A.act f
  invFun := A.act fun i => (f i).symm
  left_inv := A.compose _ f fun _ _ => Equiv.symm_apply_apply _ _
  right_inv := A.compose f _ fun _ _ => Equiv.apply_symm_apply _ _

@[simp] theorem rename_pos (f : Renaming k q) (i u) :
    A.rename f (A.pos i u) = A.pos i (f i u) := A.act_pos f i u

theorem fixes (f : Renaming k q) : A.Fixes (A.rename f) :=
  fun _ h => A.act_out f h

@[simp] theorem rename_ref (f : Renaming k q) (i) :
    A.rename f (A.ref i) = A.ref i := A.fixes f _ (A.outside_ref i)

theorem equivariant (f : Renaming k q) (x : X) :
    A.color o (A.rename f x) = A.color o x := by
  by_cases e : x ∈ A.active
  · obtain ⟨⟨i,u⟩,_,rfl⟩ := mem_image.mp e
    simp
  rw [A.fixes f x e]

theorem depends (f g : Renaming k q) (x : X) (h : f (A.color o x) = g (A.color o x)) :
    A.rename f x = A.rename g x := by
  by_cases e : x ∈ A.active
  · obtain ⟨⟨i,u⟩,_,rfl⟩ := mem_image.mp e
    simpa using congrArg (fun t : Equiv.Perm (Fin q) => A.pos i (t u))
      (show f i = g i from by simpa using h)
  rw [A.fixes f x e,A.fixes g x e]

def place (a : Fin k → Fin q) := A.rename (fun i => Equiv.swap (a i) A.seed)

theorem produces [Fintype Y] (B : Side (Function.swap M) k q)
    (a : Fin k → Fin q) {r : Equiv.Perm Y} (v : B.Fixes r) :
    One A B (permuted M (A.place a,r)) a := by
  intro i u
  simp only [marked,permuted,place,rename_pos,v _ (probe_out A B)]
  rw [show M (A.pos i (Equiv.swap (a i) A.seed u)) (probe A B) = M A.pair.alt (probe A B) ↔
      Equiv.swap (a i) A.seed u = A.seed from seed_one A B i _]
  exact (Equiv.swap _ _).eq_symm_apply.symm.trans (by simp)

end Side

end TensorFrontier.Hom.Inj.Saturated
