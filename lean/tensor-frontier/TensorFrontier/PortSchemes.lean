import TensorFrontier.PortEncoding
import TensorFrontier.CubicGap
import TensorFrontier.PlugSimple

/-! # Both replacements act by fixed substitutions on graph words -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Hardness

open Node
variable {n : ℕ} (G : Network (Fin n))

def smallRule : Scheme Node where
  pin i := (terminal i,0)
  route p :=
    match query (((),p.1),p.2) with
    | .read z => .inl z.2
    | .fixed t => .inr (t.1.2,t.2)

theorem small_connects : smallRule.Connects G G.inflate := by
  rintro v ⟨x,i⟩
  cases x <;> fin_cases i <;> rfl

theorem small_word (q : Parameter) :
    (encode q (matrix G)).map (convert smallRule.letter) = encode q (block G.inflate) :=
  smallRule.translate G G.inflate (small_connects G) q

open Girth
variable {X : Type} (D : Plug X)

def largeRule : Scheme (Block X) where
  pin i := (.inl (terminal i),0)
  route p :=
    match request D (((),p.1),p.2) with
    | .source z => .inl z.2
    | .fixed t => .inr (t.1.2,t.2)

theorem large_connects : (largeRule D).Connects G (Girth.replace G D) := by
  rintro v ⟨x|⟨l,z⟩,i⟩
  · change start G D v (entry.symm (x,i)) = _
    simp only [largeRule,request]
    rcases entry.symm (x,i) with j|⟨l,b⟩ <;> rfl
  · change resume D v l z i = _
    simp only [largeRule,request,resume]
    split <;> rfl

theorem large_word (q : Parameter) :
    (encode q (matrix G)).map (convert (largeRule D).letter) =
      encode q (block (Girth.replace G D)) :=
  (largeRule D).translate _ _ (large_connects G D) q

end TensorFrontier.Cubic.Hardness
