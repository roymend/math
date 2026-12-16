import TensorFrontier.EdgeSweeper

/-! # Time cost and correctness of the two-stack implementation -/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Hardness.Sweeper

variable {H A Q C B : Type} [Fintype H] [Fintype Q] [Fintype C]
    (M : Sweeper H A Q C B)

def tape (H : Type) (x : List C) : List (Tape H C) := x.map Sum.inr

def run (t : ℕ) (d : Bool) (q : Q) (l r : List C) :=
  if d then M.machine.run t (some (true,q)) (tape H l) (tape H r)
  else M.machine.run t (some (false,q)) (tape H r) (tape H l)

theorem read_cell (t : ℕ) (d : Bool) (q : Q) (l r : List C) (x : C) :
    M.run (t+1) d q l (x::r) =
      (M.run t d (M.act q x).1 ((M.act q x).2.1 :: l) r).map ((M.act q x).2.2 ++ ·) := by
  cases d <;> cases l <;>
    simp [run, Machine.run, machine, instruction, sweep, tape] <;> rfl

theorem at_end (t : ℕ) (d : Bool) (q : Q) (l : List C) {p : Q} {w : List B}
    (h : M.turn q = some (p,w)) :
    M.run (t+1) d q l [] = (M.run t (!d) p [] l).map (w ++ ·) := by
  cases d <;> cases l <;>
    simp [run, Machine.run, machine, instruction, sweep, tape, h] <;> rfl

theorem stop (t : ℕ) (d : Bool) (q : Q) (l : List C) (h : M.turn q = none) :
    M.run (t+1) d q l [] = some [] := by
  cases d <;> cases l <;>
    simp [run, Machine.run, machine, instruction, sweep, tape, h]

theorem travel (t : ℕ) (d : Bool) (l : List C) {q p : Q} {x y : List C} {u : List B}
    (h : M.scan q x = (p,y,u)) :
    M.run (t+x.length) d q l x =
      (M.run t d p (y.reverse ++ l) []).map (u ++ ·) := by
  induction x generalizing q l y u with
  | nil =>
    simp only [scan,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    simp
  | cons c cs ih =>
    generalize f : M.scan (M.act q c).1 cs = val
    rcases val with ⟨s,b,z⟩
    simp only [scan, f, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rw [List.length_cons, ← Nat.add_assoc, read_cell, ih _ f]
    simp [Function.comp_def]

theorem sweeps {q : Q} {x : List C} {n : ℕ} {u : List B}
    (h : M.Computes n q x u) (d : Bool) :
    M.run (n * (x.length+1)) d q [] x = some u := by
  induction h generalizing d with
  | @halt p q x y u h stop =>
    rw [one_mul, Nat.add_comm, travel _ _ _ _ h, M.stop 0 _ _ _ stop]
    simp
  | @more p q r x y u v z n h next rest ih =>
    rw [Nat.add_mul, one_mul, show n * (x.length+1) + (x.length+1) =
      n * (x.length+1) + 1 + x.length by omega, travel _ _ _ _ h,
      List.append_nil, M.at_end _ _ _ _ next]
    have hs := ih (!d)
    rw [List.length_reverse,M.length h] at hs
    rw [hs]
    simp

def input (head : List H) (body : List A) : List (H ⊕ A) :=
  head.map Sum.inl ++ body.map Sum.inr

theorem startup (t : ℕ) (head : List H) (body : List A) :
    M.machine.eval (t+1+head.length) (input head body) =
      (M.run t true M.start [] (body.map M.read)).map (head.map M.copy ++ ·) := by
  induction head with
  | nil =>
    cases body <;> simp [Machine.eval,input,machine,Machine.run,instruction,run,tape,
      List.map_map,Function.comp_def]
  | cons a l ih =>
    change (M.machine.eval (t+1+l.length) (input l body)).map (M.copy a :: ·) = _
    rw [ih]
    simp [Function.comp_def]

theorem eval {head : List H} {body : List A} {n : ℕ} {u : List B}
    (h : M.Computes n M.start (body.map M.read) u) :
    M.machine.eval (n * (body.length+1) + 1 + head.length) (input head body) =
      some (head.map M.copy ++ u) := by
  rw [startup]
  have e := M.sweeps h true
  rw [List.length_map] at e
  rw [e]
  rfl

end TensorFrontier.Cubic.Hardness.Sweeper
