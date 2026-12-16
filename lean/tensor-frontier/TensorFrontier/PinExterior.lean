import TensorFrontier.DecodeTypes

/-!
# The conditions to impose on exterior entries

Freeze the exterior rectangle. For an active row also freeze every
exterior coordinate on which the selected types agree. The same rule
is applied to columns. A single exterior coordinate now distinguishes
the only two possible types of each active row or column.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Inj.Saturated

variable {X Y : Type} [Fintype X] [Fintype Y] {M : X → Y → Bool} {k q : ℕ}
  (A : Side M k q) (B : Side (Function.swap M) k q)

abbrev Shuffle (X Y : Type) := Equiv.Perm X × Equiv.Perm Y

def permuted (M : X → Y → Bool) (p : Shuffle X Y) : X → Y → Bool :=
  fun x y => M (p.1 x) (p.2 y)

def locked (x : X) (y : Y) := B.Out y ∧ (A.Out x ∨ M A.pair.base y = M A.pair.alt y)
def frozen (x : X) (y : Y) := locked A B x y ∨ locked B A y x
def Pins (N : X → Y → Bool) := ∀ x y, frozen A B x y → N x y = M x y

theorem pins_flip {N : X → Y → Bool} (h : Pins A B N) : Pins B A (Function.swap N) :=
  fun y x e => h x y (Or.symm e)

theorem outside {N : X → Y → Bool} (h : Pins A B N)
    {x y} (a : A.Out x) (b : B.Out y) : N x y = M x y :=
  h _ _ (.inl ⟨b,.inl a⟩)

theorem exterior_types {p : Shuffle X Y} (h : Pins A B (permuted M p)) : A.Distinct p.1 := by
  intro x hx z hz e
  apply Side.ext B
  intro y hy
  rw [← outside A B h hx hy,← outside A B h hz hy]
  exact congrFun e _

theorem separating : ∃ y, B.Out y ∧ M A.pair.base y ≠ M A.pair.alt y := by
  by_contra! no
  exact A.pair.distinct (Side.ext B no)

def probe := (separating A B).choose
theorem probe_out : B.Out (probe A B) := (separating A B).choose_spec.1
theorem different : M A.pair.base (probe A B) ≠ M A.pair.alt (probe A B) :=
  (separating A B).choose_spec.2

def marked (N : X → Y → Bool) (x : X) := N x (probe A B) = M A.pair.alt (probe A B)

def read (N : X → Y → Bool) (x : X) :=
  if A.Out x then x else if marked A B N x then A.pair.alt else A.pair.base

theorem recover {p : Shuffle X Y} (h : Pins A B (permuted M p)) (x : X) :
    ∃ z, A.Out z ∧ M (p.1 z) = M (p.1 x) ∧ M z = M (read A B (permuted M p) x) := by
  by_cases out : A.Out x
  · exact ⟨x,out,rfl,by rw [read,ite_eq_left out]⟩
  have act := not_not.mp out
  obtain ⟨z,u,v,w⟩ := Side.decode_large (exterior_types A B h) act
  have ext (y) (hy : B.Out y) : permuted M p x y = M z y :=
    (congrFun v (p.2 y)).symm.trans (outside A B h u hy)
  have t : Between M A.pair.base A.pair.alt z := by
    intro y e
    obtain ⟨j,m,s⟩ := B.exterior y
    have eq (i) : M i j = M i y := congrFun s i
    have live : M A.pair.base j = M A.pair.alt j := by rw [eq,eq,e]
    rw [← eq,← ext j m,h _ _ (.inl ⟨m,.inr live⟩),eq]
    rcases A.original act with a|a
    · exact congrFun a _
    · exact (congrFun a _).trans e.symm
  refine ⟨z,u,v,?_⟩
  rw [read,ite_eq_right out]
  unfold marked
  rw [ext _ (probe_out A B)]
  rcases A.pair.isolate z w t with a|a
  · rw [a,ite_eq_right (different A B)]
  · rw [a,ite_eq_left rfl]

theorem entries {p : Shuffle X Y} (h : Pins A B (permuted M p)) (x y) :
    permuted M p x y = M (read A B (permuted M p) x)
      (read B A (Function.swap (permuted M p)) y) := by
  obtain ⟨u,hu,a,b⟩ := recover A B h x
  obtain ⟨v,hv,c,d⟩ := recover B A (p := p.swap) (pins_flip A B h) y
  exact (congrFun a (p.2 y)).symm.trans ((congrFun c (p.1 u)).symm.trans
    ((outside A B h hu hv).trans ((congrFun b v).trans (congrFun d _))))

end TensorFrontier.Hom.Inj.Saturated
