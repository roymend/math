import TensorFrontier.Arrival

/-!
# From one row of the mesh to a common order

The first h columns reached by a row cannot all meet a cut of
order less than h. Keep one untouched column, discard at most 2h
columns, and repeat. No quantitative grid-minor bound is needed.
-/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

variable {p : Columns E U J} {g : Rails D U A B h} {X : Finset J} {i : Fin h}

namespace Critical

theorem peel (c : Critical p A B h D) (hit : ∀ j ∈ X, (g.row i).Hit (p.bag j))
    (sz : 2*h ≤ X.card) :
    ∃ v ∈ X, ∃ Z ⊆ X, X.card ≤ Z.card + 2*h ∧ v ∉ Z ∧
      ∀ j ∈ Z, g.Ordered (p.bag v) (p.bag j) := by
  have hp : 0 < h := i.pos
  let f (j) := (g.row i).arrival (p.bag j)
  obtain ⟨u,hu,Y,hy,Z,hz,cy,cz,first,last⟩ :=
    threshold f (p.arrival_inj _ hit) (show h < X.card by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Y.card by omega)
  have pos : 0 < f u := Nat.zero_lt_of_lt (first v hv)
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨l,no⟩ := p.transition _ (hit u hu) ht
  obtain ⟨q,small⟩ := barrier (c.sym.clip _ _) (c.needed ((g.row i).step _ l) no)
  have pres := c.toPreserves.drop no
  obtain ⟨le,ri,ord⟩ := g.split_at l q small
  obtain ⟨W,sw,cw,mw⟩ := p.miss_many Y q.wall
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < W.card by omega)
  have hx := hy (sw hw)
  have lw : p.bag w ⊆ q.left := by
    have lt := first w (sw hw)
    exact p.contained pres q _ (Track.arrives (hit w hx)).2
      (le (f w) (by omega)) (mw w hw)
  obtain ⟨R,sr,cr,mr⟩ := p.miss_many Z q.wall
  have rr (j) (hj : j ∈ R) : p.bag j ⊆ q.right := by
    have hi := last j (sr hj)
    obtain ⟨b,r⟩ := Track.arrives (hit j (hz (sr hj)))
    exact p.contained pres (q.swap pres.sym) _ r
      (ri (f j) (by omega) b) (by rw [Cut.swap_wall];exact mr j hj)
  refine ⟨w,hx,R,sr.trans hz,by omega,?_,?_⟩
  · intro m
    have a := (Track.arrives (hit w hx)).2
    exact q.apart (lw a) (rr w m a)
  · intro j hj b a ha left k hk right
    exact ord b a ha (lw left) k hk (rr _ hj right)

theorem sequence (c : Critical p A B h D) (hit : ∀ j ∈ X, (g.row i).Hit (p.bag j))
    (sz : d*(2*h) ≤ X.card) :
    ∃ f : Fin d → J, Function.Injective f ∧ (∀ j, f j ∈ X) ∧
      ∀ j l, j < l → g.Ordered (p.bag (f j)) (p.bag (f l)) := by
  induction d generalizing X with
  | zero => exact ⟨Fin.elim0,fun x => Fin.elim0 x,fun x => Fin.elim0 x,fun x => Fin.elim0 x⟩
  | succ d ih =>
    rw [Nat.succ_mul] at sz
    obtain ⟨v,hv,Z,s,z,n,ord⟩ := c.peel hit (by omega)
    obtain ⟨f,inj,mem,rel⟩ := ih (X := Z) (fun j hj => hit j (s hj)) (by omega)
    let a : Fin (d+1) → J := Fin.cons v f
    have su (i) : a (Fin.succ i) = f i := Fin.cons_succ ..
    have az : a 0 = v := Fin.cons_zero ..
    refine ⟨a,?_,?_,?_⟩
    · intro i j eq
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · next j => rw [az,su] at eq;exact (n (eq.symm ▸ mem j)).elim
      · next i => rw [az,su] at eq;exact (n (eq ▸ mem i)).elim
      · rw [su,su] at eq;exact congrArg Fin.succ (inj eq)
    · intro j
      cases j using Fin.cases
      · rwa [az]
      · rw [su];exact s (mem _)
    · intro j l h
      cases l using Fin.cases
      · exact (Fin.not_lt_zero _ h).elim
      · rw [su]
        cases j using Fin.cases
        · rw [az];exact ord _ (mem _)
        · rw [su];exact rel _ _ (Fin.succ_lt_succ_iff.mp h)

end Critical
end TensorFrontier.Route
