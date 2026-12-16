import OAI.Hierarchy.GridBalancedCuts

/-!
# The split grid has large balanced cuts

At each grid position an incoming and an outgoing half are joined by a
link. A row (or column) with no cut edge is monochromatic, including both
halves of every vertex. Thus if fewer than n/3 edges cross, a single
monochromatic column forces all but fewer than n/3 rows to have its color.
-/

noncomputable section
open OAI OAI.Hierarchy IncidenceGraph Finset
open scoped Classical
namespace TensorFrontier.Split

abbrev V (n : ℕ) := Fin n × Fin n × Bool
abbrev E (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin (n-1)) ⊕ (Fin n × Fin (n-1))

def graph (n : ℕ) : IncidenceGraph where
  V := V n
  E := E n
  left := Sum.elim (fun e => (e.1,e.2,false))
    (Sum.elim (fun e => (e.1,(path n).left e.2,true))
      (fun e => ((path n).left e.2,e.1,true)))
  right := Sum.elim (fun e => (e.1,e.2,true))
    (Sum.elim (fun e => (e.1,(path n).right e.2,false))
      (fun e => ((path n).right e.2,e.1,false)))
  loopless := by rintro (e | e | e) h <;> cases congrArg (fun v : V n => v.2.2) h

theorem order (n : ℕ) : Fintype.card (graph n).V = n*(n*2) := by
  change Fintype.card (V n) = _
  simp [V]

variable {n : ℕ}

def index : E n → Fin 3 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

private theorem unique (v : V n) (e f : (graph n).Incident v)
    (eq : index e.1 = index f.1) : e = f := by
  apply Subtype.ext
  rcases e with ⟨⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩, he⟩ <;>
    rcases f with ⟨⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩, hf⟩ <;>
    simp [index] at eq
  all_goals
    rcases v with ⟨r,c,s⟩
    cases s <;>
      simp [graph, path, Fin.ext_iff] at he hf ⊢ <;> omega

theorem degree (v : (graph n).V) : (graph n).degree v ≤ 3 := by
  have inj : Function.Injective (fun e : (graph n).Incident v => index e.1) := unique v
  exact (Fintype.card_le_of_injective _ inj).trans_eq (Fintype.card_fin 3)

theorem occupied (v : (graph n).V) : Nonempty ((graph n).Incident v) := by
  rcases v with ⟨r,c,s⟩
  exact ⟨⟨.inl (r,c),by cases s <;> simp [graph]⟩⟩

private theorem along (p : Fin n → Prop)
    (step : ∀ e : (path n).E, p ((path n).left e) ↔ p ((path n).right e))
    (i j : Fin n) : p i ↔ p j := by
  have h := path_connected n i j
  induction h with
  | refl => rfl
  | tail _ he ih =>
    apply ih.trans
    rcases he with ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact step e
    · exact (step e).symm

def row (e : E n) : Fin n := ((graph n).left e).1
def col (e : E n) : Fin n := ((graph n).left e).2.1

variable (U : Finset (graph n).V)
abbrev boundary := (graph n).boundaryEdges U

private theorem crossing (G : IncidenceGraph) (S : Finset G.V) (e : G.E)
    (h : ¬(G.left e ∈ S ↔ G.right e ∈ S)) : e ∈ G.boundaryEdges S := by
  simp only [boundaryEdges,mem_filter,mem_univ,true_and]
  exact h

private theorem clean (f : E n → Fin n) (a : Fin n) (ha : a ∉ (boundary U).image f)
    (e : E n) (he : f e = a) : (graph n).left e ∈ U ↔ (graph n).right e ∈ U := by
  by_contra h
  have hh : e ∈ boundary U := crossing _ U e h
  exact ha (mem_image.mpr ⟨e,hh,he⟩)

private theorem row_same (r : Fin n) (hr : r ∉ (boundary U).image row)
    (j l : Fin n) (s : Bool) : (r,j,s) ∈ U ↔ (r,l,false) ∈ U := by
  have link (i : Fin n) : (r,i,false) ∈ U ↔ (r,i,true) ∈ U :=
    clean U row r hr (.inl (r,i)) rfl
  have go (e : (path n).E) : (r,(path n).left e,false) ∈ U ↔ (r,(path n).right e,false) ∈ U :=
    (link _).trans (clean U row r hr (.inr (.inl (r,e))) rfl)
  apply Iff.trans _ (along (fun a => (r,a,false) ∈ U) go j l)
  cases s
  · rfl
  · exact (link j).symm

private theorem col_same (c : Fin n) (hc : c ∉ (boundary U).image col)
    (i k : Fin n) : (i,c,false) ∈ U ↔ (k,c,false) ∈ U := by
  have link (r : Fin n) : (r,c,false) ∈ U ↔ (r,c,true) ∈ U :=
    clean U col c hc (.inl (r,c)) rfl
  have go (e : (path n).E) : ((path n).left e,c,false) ∈ U ↔ ((path n).right e,c,false) ∈ U :=
    (link _).trans (clean U col c hc (.inr (.inr (c,e))) rfl)
  exact along (fun a => (a,c,false) ∈ U) go i k

theorem balanced (hn : 0 < n) (lo : n*(n*2) ≤ 3*U.card)
    (hi : n*(n*2) ≤ 3*Uᶜ.card) : n ≤ 3*(boundary U).card := by
  by_contra! bad
  have ex : ∃ c : Fin n, c ∉ (boundary U).image col := by
    by_contra! h
    have h' := (card_le_card (show univ ⊆ (boundary U).image col from fun c _ => h c)).trans
      card_image_le
    rw [card_univ,Fintype.card_fin] at h'
    exact bad.not_ge (h'.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))
  obtain ⟨c,hc⟩ := ex
  let base : Fin n := ⟨0,hn⟩
  have same (i j : Fin n) (s : Bool) (h : i ∉ (boundary U).image row) :
      (i,j,s) ∈ U ↔ (base,c,false) ∈ U :=
    (row_same U i h j c s).trans (col_same U c hc i base)
  let D := (boundary U).image row ×ˢ (univ : Finset (Fin n × Bool))
  have size {T : Finset (graph n).V} (h : T ⊆ D) : 3*T.card < n*(n*2) := by
    have cD : D.card = ((boundary U).image row).card * (n*2) := by
      dsimp only [D]
      rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have ct := (card_le_card h).trans_eq cD
    have hb : 3*((boundary U).image row).card < n :=
      (Nat.mul_le_mul_left _ card_image_le).trans_lt bad
    exact (Nat.mul_le_mul_left 3 ct).trans_lt (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hb (by omega))
  by_cases h : (base,c,false) ∈ U
  · apply (size (T := Uᶜ) _).not_ge hi
    rintro ⟨i,j,s⟩ hu
    exact mem_product.mpr ⟨Classical.byContradiction fun hh => mem_compl.mp hu ((same i j s hh).mpr h), mem_univ _⟩
  · apply (size (T := U) _).not_ge lo
    rintro ⟨i,j,s⟩ hu
    exact mem_product.mpr ⟨Classical.byContradiction fun hh => h ((same i j s hh).mp hu), mem_univ _⟩

end TensorFrontier.Split
