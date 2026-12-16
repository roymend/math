import TensorFrontier.OrbitCircuits

/-!
# Constant support for gates and entire formula paths

The proof works with the ordered list of ancestor data. For a formula
the image of a gate determines the images of all its parents. Thus the
whole list has the same polynomial bound on its orbit as a single gate.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym

variable {n : ℕ} {F : Type} [Field F] {π ρ : Γ n}
  {S T U : Finset (Name n)} {m : Model} {k b : ℕ}

theorem factor_card {α β γ : Type} [Fintype α] [Nonempty γ]
    {f : α → β} {u : α → γ}
    (h : ∀ i j, f i = f j → u i = u j) :
    (univ.image u).card ≤ (univ.image f).card := by
  obtain ⟨e,he⟩ := (Function.factorsThrough_iff u (f := f)).mp (fun _ _ => h _ _)
  rw [he,← image_image]
  exact card_image_le

def K (b : ℕ) := 2*b+2

structure Room (b n : ℕ) : Prop where
  large : K b + K b < n
  bags : ∀ {α : Type} (A : Action n α) x,
    A.Distinguishable (K b+K b) x → (A.orbit ∅ x).card ≤ n^b → (A.names x).card ≤ 2*b
  traces : ∀ {α : Type} (A : Action n α) x,
    A.Distinguishable (K b) x → (A.orbit ∅ x).card ≤ n^b → (A.names x).card ≤ 2*b

theorem room (b : ℕ) : ∃ N, ∀ n ≥ N, Room b n := by
  obtain ⟨C,hc⟩ := Action.support_bound b (K b + K b)
  obtain ⟨T,ht⟩ := Action.support_bound b (K b)
  exact ⟨C+T+K b+K b+1,fun n hn => ⟨by omega,hc _ (by omega),ht _ (by omega)⟩⟩

namespace DAG
variable {D : DAG F n} {g h : D.G} {L : List (Data F n)}

theorem orbit_bound {α : Type} {A : Action n α} {x : α}
    (small : D.SmallOrbits (n^b))
    (rel : ∀ π ρ, D.lift π g = D.lift ρ g → A.move π x = A.move ρ x) :
    (A.orbit ∅ x).card ≤ n^b := by
  let _ : Nonempty α := ⟨x⟩
  exact (card_le_card (image_mono _ (filter_subset _ _) :
    A.orbit ∅ x ⊆ univ.image (fun π => A.move π x))).trans
      ((factor_card (f := fun π => D.lift π g) rel).trans (small g))

theorem supported (s : (act F n).Supports S (D.data g)) :
    (moves F n).Supports S (D.val g) := by
  intro π hp
  rw [D.eq,combine_move,s π hp]

theorem data_small (r : Room b n) (small : D.SmallOrbits (n^b)) (g : D.G) :
    (act F n).Small (K b) (D.data g) := by
  induction g using D.induction with
  | step g ih =>
    have orb : ((act F n).orbit ∅ (D.data g)).card ≤ n^b :=
      orbit_bound (g := g) small (fun π ρ e => by rw [← D.data_move,← D.data_move,e])
    refine ⟨_,le_trans (r.bags _ _ ?_ orb) (by unfold K;omega),(act F n).least_names _ |>.supports⟩
    apply Action.pair_witness
    · apply Action.bag_witness
      intro y hy
      obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨S,hs,h⟩ := input_small v
      exact ⟨S,by unfold K;omega,h⟩
    · apply Action.bag_witness
      intro y hy
      obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hy
      obtain ⟨S,hs,h⟩ := ih v hv
      exact ⟨S,hs,supported h⟩

/-- A list of data whose joint image is determined by the current gate. -/
structure Trace (D : DAG F n) (g : D.G) (L : List (Data F n)) : Prop where
  current : D.data g ∈ L
  valid : ∀ x ∈ L, ∃ h, x = D.data h
  determined : ∀ π ρ, D.lift π g = D.lift ρ g →
    (act F n).chain.move π L = (act F n).chain.move ρ L

theorem trace (D : DAG F n) (g : D.G) : D.Trace g [D.data g] := by
  refine ⟨by simp,?_,?_⟩
  · intro x hx
    exact ⟨g,by simpa using hx⟩
  · intro π ρ he
    simp only [Action.chain,List.map_cons,List.map_nil,← D.data_move,he]

theorem Trace.cons (t : D.Trace g L) (f : D.Formula) (child : h ∈ D.children g) :
    D.Trace h (D.data h :: L) := by
  refine ⟨by simp,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · exact ⟨h,eq⟩
    exact t.valid _ mem
  intro π ρ eq
  have parent : D.lift π g = D.lift ρ g := by
    apply f.2 _ _ (D.lift π h)
    · rw [D.children_eq]
      exact Multiset.mem_map.mpr ⟨h,child,rfl⟩
    · rw [D.children_eq,eq]
      exact Multiset.mem_map.mpr ⟨h,child,rfl⟩
  change _ :: (act F n).chain.move π L = _ :: (act F n).chain.move ρ L
  rw [t.determined π ρ parent,← D.data_move,← D.data_move,eq]

def labels (L : List (Data F n)) := (act F n).chain.names L

theorem Trace.bound (t : D.Trace g L) (r : Room b n) (small : D.SmallOrbits (n^b)) :
    (labels L).card ≤ 2*b := by
  apply r.traces _ _ _ (orbit_bound small t.determined)
  apply Action.chain_witness
  intro x hx
  obtain ⟨w,rfl⟩ := t.valid x hx
  exact data_small r small w

theorem Trace.support (t : D.Trace g L) : (act F n).Supports (labels L) (D.data g) :=
  Action.chain_support.mp ((act F n).chain.least_names L).supports _ t.current

theorem Trace.nest (t : D.Trace g L) (r : Room b n) (small : D.SmallOrbits (n^b))
    (f : D.Formula) (child : h ∈ D.children g) :
    labels L ⊆ labels (D.data h :: L) := by
  have u := t.cons f child
  apply ((act F n).chain.least_names L).sub
  · exact Action.chain_support.mpr fun y hy =>
      Action.chain_support.mp ((act F n).chain.least_names (D.data h :: L)).supports y
        (List.mem_cons_of_mem _ hy)
  change (labels L).card + _ < n
  have := t.bound r small
  have := u.bound r small
  have z := r.large
  unfold K at z
  omega

theorem root_empty (D : DAG F n) : labels [D.data D.root] = ∅ := by
  have h : (act F n).chain.Supports ∅ [D.data D.root] := by
    intro π _
    simp [Action.chain,← D.data_move,D.output]
  exact card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (((act F n).chain.least_names _).min _ h))

end DAG

end TensorFrontier.Hom.Sym
