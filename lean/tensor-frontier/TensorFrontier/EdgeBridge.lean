import TensorFrontier.EdgeAlphabet
import TensorFrontier.EdgeConvert
import TensorFrontier.PlainCover

/-!
# From ordinary edge-list hardness to the single unpadded table

The two machines implement a change of representation. The transfer
of disjointness is independent of any complexity hypothesis.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

variable {D k : ℕ} {A B : Type}

def marked (D k : ℕ) : Problem (Letter (Meta D (Labels k) (Labels k))) := fun s b =>
  ∃ (n w : ℕ) (G : Graph n w (Labels k) (Labels k)),
    s = encode G (data D G) ∧ promise G D b

def Converts (N : Machine A B) (p : Problem A) (q : Problem B) :=
  ∀ s b, p s b → ∃ y, q y b ∧ ∃ t ≤ timeBound 5 2 s.length, N.eval t s = some y

theorem Converts.disjoint {N : Machine A B} {p : Problem A} {q : Problem B}
    (h : Converts N p q) (hq : DisjointAnswers q) : DisjointAnswers p := by
  intro s b c hb hc
  obtain ⟨y,hy,t,ht,et⟩ := h s b hb
  obtain ⟨z,hz,u,hu,eu⟩ := h s c hc
  have eq := Option.some.inj ((N.fuel et ht).symm.trans (N.fuel eu hu))
  cases eq
  exact hq _ _ _ hy hz

theorem Converts.hard [Finite A] [Finite B] {N : Machine A B} {p : Problem A}
    {q : Problem B} (h : Converts N p q) (hp : NPHard p) : NPHard q :=
  hp.post N 5 2 h

theorem first (D k : ℕ) :
    Converts ((annotate D (Labels k → Labels k)).sweeper Sum.inl).machine
      (fixed D k) (marked D k) := by
  rintro _ b ⟨n,w,G,rfl,p⟩
  refine ⟨encode G (data D G),⟨n,w,G,rfl,p⟩,?_⟩
  exact annotation_time D G

theorem second (D k : ℕ) :
    Converts ((tabulate D (Labels k) (Labels k)).sweeper writeHead).machine
      (marked D k) (cover D k) := by
  rintro _ b ⟨n,w,G,rfl,hn,hd,h⟩
  refine ⟨(game G hd).raw,⟨n,game G hd,hn,rfl,correct G hd b h⟩,?_⟩
  exact table_time G hd

theorem disjoint (D k : ℕ) : DisjointAnswers (problem D k) := by
  have h := (first D k).disjoint ((second D k).disjoint (cover_unique D k))
  exact fun s b c hb hc => h _ b c (change_problem s b hb) (change_problem s c hc)

theorem Source.bounded (source : Source) : BoundedCover := by
  obtain ⟨D,k,h⟩ := source
  have : Finite (LetterOf D k) := Fintype.finite inferInstance
  exact ⟨D,k,(second D k).hard ((first D k).hard (fixed_hard h))⟩

end TensorFrontier.Cubic.Parity.Projection.EdgeList
