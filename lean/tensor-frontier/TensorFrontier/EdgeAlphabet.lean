import TensorFrontier.EdgeSource

/-!
# Changing the two alphabets by a letterwise map
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

variable {n w D k : ℕ} (a c : Fin (k+1))

def up (x : Labels a.val) : Labels k := ⟨x.val,by have := x.isLt; have := a.isLt;omega⟩

def down (x : Labels k) : Labels a.val := ⟨min x.val a.val,by omega⟩

theorem retract (x : Labels a.val) : down a (up a x) = x := by
  apply Fin.ext
  change min x.val a.val = x.val
  exact min_eq_left (by have := x.isLt;omega)

def extend (t : Tables k) : Labels k → Labels k :=
  fun x => up t.2.1 (t.2.2 (down t.1 x))

variable (G : Graph n w (Labels a.val) (Labels c.val))

def enlarged : Graph n w (Labels k) (Labels k) :=
  ⟨G.src,G.dst,fun e => extend ⟨a,c,G.map e⟩⟩

theorem lift_yes (h : perfect G) : perfect (enlarged a c G) := by
  obtain ⟨f,g,h⟩ := h
  refine ⟨fun x => up a (f x),fun x => up c (g x),fun e => ?_⟩
  change up c (G.map e (down a (up a (f (G.src e))))) = up c (g (G.dst e))
  rw [retract,h]

theorem lift_no (h : small G) : small (enlarged a c G) := by
  intro f g
  apply le_trans _ (h (down a ∘ f) (down c ∘ g))
  apply Finset.sum_le_sum
  intro e _
  let j := down a (f (G.src e))
  let i := g (G.dst e)
  change win (fun x => up c (G.map e (down a x))) (f (G.src e)) i ≤
    win (G.map e) j (down c i)
  by_cases hc : up c (G.map e j) = i
  · have he : G.map e j = down c i := by rw [← hc,retract]
    unfold win
    rw [ite_eq_left he]
    split <;> norm_num
  · unfold win
    split
    · exact (hc (by assumption)).elim
    · split <;> norm_num

def changeLetters : Letter (Tables k) → Letter (Labels k → Labels k) :=
  Sum.map id (Sum.map extend id)

theorem map_encode :
    (encode G (fun e => (⟨a,c,G.map e⟩ : Tables k))).map changeLetters =
      encode (enlarged a c G) (enlarged a c G).map := by
  simp [encode,Rule.word,Sweeper.input,Rule.record,List.map_flatMap,Function.comp_def,
    changeLetters,cols,enlarged]

theorem change_problem : ∀ s b, problem D k s b → fixed D k (s.map changeLetters) b := by
  rintro _ ans ⟨n,w,a,c,G,rfl,hn,bound,hcase⟩
  refine ⟨n,w,enlarged a c G,map_encode a c G,hn,bound,?_⟩
  cases ans
  · exact lift_no a c G hcase
  · exact lift_yes a c G hcase

theorem fixed_hard (hard : NPHard (problem D k)) : NPHard (fixed D k) :=
  hard.map changeLetters change_problem

end TensorFrontier.Cubic.Parity.Projection.EdgeList
