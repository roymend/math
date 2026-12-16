import TensorFrontier.Menger

/-! # Extracting simple paths with a numerical parametrization -/
noncomputable section
open Finset
open scoped Classical
namespace TensorFrontier.Route
variable {V : Type} {E D : V → V → Prop} {U A B S T L R : Finset V}
  {x y z : V} {k n : ℕ}
variable {h d r m N : ℕ} {I J : Type}

structure Line (E : V → V → Prop) (U : Finset V) (x y : V) (n : ℕ) (f : ℕ → V) : Prop where
  first : f 0 = x
  last : f n = y
  mem : ∀ i ≤ n, f i ∈ U
  step : ∀ i < n, E (f i) (f (i+1))

theorem Reach.line (p : Reach E U x y) : ∃ n f, Line E U x y n f := by
  induction p with
  | stay hx => exact ⟨0,fun _ => _,rfl,rfl,fun _ _ => hx,by simp⟩
  | @step x y z hx e _ ih =>
    obtain ⟨n,f,h⟩ := ih
    let g : ℕ → V
      | 0 => x
      | t+1 => f t
    refine ⟨n+1,g,rfl,h.last,?_,?_⟩
    · rintro (_|i) hi
      · exact hx
      · exact h.mem i (by omega)
    · rintro (_|i) hi
      · exact (h.first.symm ▸ e : E x (f 0))
      · exact h.step i (by omega)

namespace Line
variable {f : ℕ → V} (p : Line E U x y n f)
include p

theorem bypass {i j : ℕ} (h : i < j) (l : j ≤ n) (eq : f i = f j) :
    ∃ g, Line E U x y (i + (n-j)) g := by
  let g (t : ℕ) := if t ≤ i then f t else f (t + (j-i))
  have a {t} (ht : t ≤ i) : g t = f t := ite_eq_left ht
  have b {t} (ht : i ≤ t) : g t = f (t + (j-i)) := by
    rcases ht.eq_or_lt with rfl|s
    · rw [a le_rfl,show i + (j-i) = j by omega,eq]
    exact ite_eq_right s.not_ge
  refine ⟨g,(a (Nat.zero_le _)).trans p.first,?_,?_,?_⟩
  · rw [b (by omega),show i + (n-j) + (j-i) = n by omega,p.last]
  · intro t ht
    rcases le_total t i with u|u
    · rw [a u];exact p.mem _ (by omega)
    rw [b u];exact p.mem _ (by omega)
  · intro t ht
    rcases lt_or_ge t i with u|u
    · rw [a u.le,a (by omega)];exact p.step _ (by omega)
    rw [b u,b (by omega),show t+1+(j-i)=t+(j-i)+1 by omega]
    exact p.step _ (by omega)

theorem segment (S : Finset V) {i j : ℕ} (l : i ≤ j) (r : j ≤ n)
    (incl : ∀ t, i ≤ t → t ≤ j → f t ∈ S) : Reach E S (f i) (f j) := by
  induction j, l using Nat.le_induction with
  | base => exact .stay (incl _ le_rfl le_rfl)
  | succ j l ih =>
    exact (ih (by omega) (fun _ u v => incl _ u (by omega))).join
      (.step (incl _ l (by omega)) (p.step j r) (.stay (incl _ (by omega) le_rfl)))

end Line

structure Track (E : V → V → Prop) (U A B : Finset V) where
  len : ℕ
  node : ℕ → V
  start : node 0 ∈ A
  finish : node len ∈ B
  mem : ∀ i ≤ len, node i ∈ U
  step : ∀ i < len, E (node i) (node (i+1))
  simple : ∀ i ≤ len, ∀ j ≤ len, node i = node j → i = j

theorem Pack.track (p : Pack E U A B S) :
    ∃ q : Track E U A B, ∀ i ≤ q.len, q.node i ∈ S := by
  obtain ⟨x,hx,ha⟩ := p.start
  obtain ⟨y,hy,hb⟩ := p.finish
  have h := (p.solid hx hy).line
  let n := Nat.find h
  obtain ⟨f,hf⟩ : ∃ f, Line E S x y n f := Nat.find_spec h
  have ord {i j} (ij : i < j) (hj : j ≤ n) (e : f i = f j) : False := by
    have l : n ≤ i + (n-j) := Nat.find_min' h (hf.bypass ij hj e)
    omega
  let q : Track E U A B := ⟨n,f,hf.first.symm ▸ ha,hf.last.symm ▸ hb,
    fun i l => p.inside (hf.mem i l),hf.step,by
      intro i hi j hj eq
      exact le_antisymm (le_of_not_gt (fun l => ord l hi eq.symm))
        (le_of_not_gt (fun l => ord l hj eq))⟩
  exact ⟨q,hf.mem⟩

namespace Track
variable (q : Track E U A B)

theorem line : Line E U (q.node 0) (q.node q.len) q.len q.node :=
  ⟨rfl,rfl,q.mem,q.step⟩

def Hit (S : Finset V) := ∃ t ≤ q.len, q.node t ∈ S

def range := (Finset.range (q.len+1)).image q.node

theorem mem_range : x ∈ q.range ↔ ∃ t ≤ q.len, q.node t = x := by
  simp [range]

theorem pack (s : Sym E) : Pack E U A B q.range := by
  refine ⟨?_,?_,⟨_,q.mem_range.mpr ⟨0,Nat.zero_le _,rfl⟩,q.start⟩,
    ⟨_,q.mem_range.mpr ⟨_,le_rfl,rfl⟩,q.finish⟩⟩
  · intro x hx
    obtain ⟨i,l,rfl⟩ := q.mem_range.mp hx
    exact q.mem i l
  · intro x hx y hy
    obtain ⟨i,l,rfl⟩ := q.mem_range.mp hx
    obtain ⟨j,r,rfl⟩ := q.mem_range.mp hy
    rcases le_total i j with u|u
    · exact q.line.segment _ u r fun t _ h => q.mem_range.mpr ⟨t,h.trans r,rfl⟩
    exact (q.line.segment _ u l fun t _ h => q.mem_range.mpr ⟨t,h.trans l,rfl⟩).rev s

end Track

structure Rails (E : V → V → Prop) (U A B : Finset V) (h : ℕ) where
  row : Fin h → Track E U A B
  sep : ∀ ⦃i j⦄, ∀ t ≤ (row i).len, ∀ u ≤ (row j).len, (row i).node t = (row j).node u → i = j

theorem rails (p : Linked E U A B h) : Nonempty (Rails E U A B h) := by
  obtain ⟨p⟩ := p
  choose f hf using fun i => (p.ok i).track
  exact ⟨⟨f,fun i j t ht u hu e => p.sep (hf i t ht) (e.symm ▸ hf j u hu)⟩⟩

end TensorFrontier.Route
