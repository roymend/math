import TensorFrontier.OrderedGrid

/-!
# Many blocked columns yield one common ordered crossing

For each demand we fix one critical horizontal linkage before
examining the columns. Only finitely many choices of a demand and
a tuple of its horizontal rows are possible.
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

structure Choice (p : Columns E U J) (A B : Finset V) (h : ℕ) where
  D : V → V → Prop
  crit : Critical p A B h D
  g : Rails D U A B h

theorem choose_link [Fintype V] (s : Sym E) (p : Columns E U J) (q : Linked E U A B h) :
    Nonempty (Choice p A B h) := by
  obtain ⟨D,c,⟨g⟩⟩ := minimum s p q
  exact ⟨⟨D,c,g⟩⟩

variable [Fintype I]

def quota (I : Type) [Fintype I] (m d h : ℕ) :=
  Fintype.card (I × (Fin m → Fin h)) * (d*(2*h)) + h + 1

theorem avoid [Fintype V] (s : Sym E) (p : Columns E U (Fin N))
    {S : Finset I} {L R : I → Finset V} (q : ∀ i ∈ S, Linked E U (L i) (R i) h)
    (pos : 0 < m) (enough : k+m ≤ h) (big : quota I m d h ≤ N)
    (no : ¬ Nonempty (Crossing E m d)) :
    ∃ j, ∀ i ∈ S, Linked E (U \ p.bag j) (L i) (R i) k := by
  by_contra! failed
  let H (i : I) (hi : i ∈ S) := Classical.choice (choose_link s p (q i hi))
  let Code := I × (Fin m → Fin h)
  have record (j) : ∃ c : Code, ∃ hi : c.1 ∈ S, Function.Injective c.2 ∧
      ∀ i, ((H c.1 hi).g.row (c.2 i)).Hit (p.bag j) := by
    obtain ⟨u,hu,f⟩ := failed j
    let o := H u hu
    obtain ⟨a,inj,hit⟩ := o.g.avoiding o.crit.sym o.crit.sub (p.bag j) enough f
    exact ⟨(u,a),hu,inj,hit⟩
  choose code prop using record
  have c : Fintype.card Code * (d*(2*h)) < N := by
    unfold Code; unfold quota at big; omega
  obtain ⟨u,X,cx,he⟩ := many_same code c
  have rec' (j) (hj : j ∈ X) : ∃ hi : u.1 ∈ S, Function.Injective u.2 ∧
      ∀ i, ((H u.1 hi).g.row (u.2 i)).Hit (p.bag j) := by
    rw [← he _ hj];exact prop j
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_of_lt cx)
  obtain ⟨l,inj,_⟩ := rec' _ hj
  exact no (crossing_of_many (H u.1 l).crit (H u.1 l).g pos cx.le inj
    (fun v hv => (rec' v hv).choose_spec.2))

theorem Linked.fewer (a : Linked E U A B h) (small : k ≤ h) : Linked E U A B k := by
  obtain ⟨p⟩ := a
  exact ⟨p.pick (Fin.castLE small) (Fin.castLE_injective small)⟩

def reserve (I : Type) [Fintype I] (m d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => quota I m d (reserve I m d n + m)

theorem reserve_pos (I : Type) [Fintype I] (m d n : ℕ) : 0 < reserve I m d n := by
  cases n <;> simp [reserve,quota]

end TensorFrontier.Route
