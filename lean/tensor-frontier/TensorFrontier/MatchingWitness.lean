import TensorFrontier.MatchingWeight

/-!
# Every pair of words occurs

A matching need not be induced. Mark just its endpoints, with colors
given by the two projections from the square. The chosen matching
itself witnesses a colorful edge subset even when there are other
edges among its endpoints.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj


variable {A : Type} {G : Pattern} {n k q : ℕ}

/-- At most one edge between any two vertices. -/
def Simple (G : Pattern) := Function.Injective fun e => (G.left e,G.right e)

theorem Simple.degree {G : Pattern} (h : Simple G) : G.deg ≤ G.l*G.r := by
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ h

/-- A matching with n edges, indexed by a finite ordinal. -/
def Matching (G : Pattern) (n : ℕ) : Prop :=
  ∃ e : Fin n → G.E, Function.Injective (G.left ∘ e) ∧ Function.Injective (G.right ∘ e)

theorem Matching.bounds (h : Matching G n) : n ≤ G.l ∧ n ≤ G.r := by
  obtain ⟨e,a,b⟩ := h
  exact ⟨by simpa using Fintype.card_le_of_injective _ a,
    by simpa using Fintype.card_le_of_injective _ b⟩

variable (f : Pair k ↪ A) (p : Pair k → Fin k) (a : Fin k → Fin q)

def assign (i : A) : Code k q :=
  if h : i ∈ Set.range f then some (p h.choose,a (p h.choose)) else none

theorem assign_apply (j : Pair k) : assign f p a (f j) = some (p j,a (p j)) := by
  have h : f j ∈ Set.range f := ⟨j,rfl⟩
  simp only [assign,dite_eq_left h,f.injective h.choose_spec]

variable [Fintype A]

theorem assign_active : active (assign f p a) = Sq k := by
  have s : tally (assign f p a) none = (univ.image f)ᶜ.card := by
    rw [tally_filter]
    congr 1
    ext i
    let d : DecidablePred (fun i => assign f p a i = none) := fun _ => Classical.propDecidable _
    rw [Finset.mem_filter]
    simp only [mem_univ,true_and,mem_compl,mem_image,assign]
    split
    next h => simp [show ∃ j, f j = i from h]
    next h => simp [show ¬ ∃ j, f j = i from h]
  have h := active_sum (assign f p a)
  rw [s,card_compl,card_image_of_injective _ f.injective,card_univ] at h
  have d := Fintype.card_le_of_injective _ f.injective
  unfold Sq
  omega

variable [NeZero q]

theorem assign_word (hp : Function.Surjective p) :
    (used (assign f p a)).card = k ∧ read (assign f p a) = a := by
  let b : Fin k → Label k q := fun i => (i,a i)
  have v (i : Fin k) : (i,a i) ∈ used (assign f p a) := by
    obtain ⟨j,rfl⟩ := hp i
    exact (used_iff _ _).mpr ⟨_,assign_apply f p a j⟩
  have s : used (assign f p a) = univ.image b := by
    refine Subset.antisymm ?_ (image_subset_iff.mpr fun i _ => v i)
    intro z hz
    obtain ⟨i,h⟩ := (used_iff _ _).mp hz
    unfold assign at h
    split at h
    next u => exact mem_image.mpr ⟨p u.choose,mem_univ _,Option.some.inj h⟩
    · contradiction
  have inj : Function.Injective b := fun _ _ e => congrArg Prod.fst e
  have c : (used (assign f p a)).card = k := by
    rw [s,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  exact ⟨c,funext fun i => read_unique (fun j => ⟨a j,v j⟩) c (v i)⟩

theorem mass_pos (h : Matching G (Sq k)) (a b : Fin k → Fin q) : 0 < mass G a b := by
  obtain ⟨d,l,r⟩ := h
  let e := d ∘ (Fintype.equivFin (Pair k))
  let u : Pair k ↪ G.L := ⟨G.left ∘ e,l.comp (Fintype.equivFin (Pair k)).injective⟩
  let v : Pair k ↪ G.R := ⟨G.right ∘ e,r.comp (Fintype.equivFin (Pair k)).injective⟩
  let x := assign u Prod.fst a
  let y := assign v Prod.snd b
  obtain ⟨cx,rx⟩ := assign_word u Prod.fst a (fun i => ⟨(i,i),rfl⟩)
  obtain ⟨cy,ry⟩ := assign_word v Prod.snd b (fun i => ⟨(i,i),rfl⟩)
  have eq : words G (x,y) = (a,b) := Prod.ext rx ry
  have adm : admissible G x y := ⟨⟨assign_active _ _ _,cx⟩,assign_active _ _ _,cy⟩
  have i : Function.Injective e := fun _ _ t => u.injective (congrArg G.left t)
  unfold mass
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨⟨(x,y),eq⟩,mem_univ _,?_⟩
  refine weight_pos G x y adm ⟨univ.image e,by rw [card_image_of_injective _ i,card_univ],?_⟩
  intro z
  refine ⟨e z,mem_image_of_mem _ (mem_univ _),?_⟩
  change pair (assign u Prod.fst a (u z)) (assign v Prod.snd b (v z)) = _
  rw [assign_apply,assign_apply]
  rfl


end TensorFrontier.Hom.Inj
