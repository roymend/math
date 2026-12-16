import TensorFrontier.ProjectionGame

/-!
# Indexing the appearances of each table bit

The fourth query is a bijective change of the third string with all
other coins fixed. Thus both positions on a given side use each bit
equally often, even when two queries happen to be identical.
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

variable {X Y : Type}

abbrev LeftTag (X Y : Type) := Bool × Cube Y × Cube X × (X → Trial)
abbrev RightTag (X Y : Type) := Bool × Cube Y × Cube Y × (X → Trial)
abbrev Query (X Y : Type) :=
  (Cube Y × LeftTag X Y) ⊕ (Cube X × RightTag X Y)

def locateQuery (π : X → Y) (q : Coins X Y) : Four → Query X Y :=
  let (x,y,z,w) := q
  vec (.inl (x,false,y,z,w)) (.inl (y,true,x,z,w))
    (.inr (z,false,x,y,w)) (.inr (lastQuery π x y z w,true,x,y,w))

def undoQuery (π : X → Y) : Query X Y → Coins X Y × Four
  | .inl (x,false,y,z,w) => ((x,y,z,w),0)
  | .inl (y,true,x,z,w) => ((x,y,z,w),1)
  | .inr (z,false,x,y,w) => ((x,y,z,w),2)
  | .inr (z,true,x,y,w) => ((x,y,lastQuery π x y z w,w),3)

def occurrences (π : X → Y) : Coins X Y × Four ≃ Query X Y where
  toFun q := locateQuery π q.1 q.2
  invFun := undoQuery π
  left_inv := by
    rintro ⟨⟨x,y,z,w⟩,i⟩
    fin_cases i <;> simp [locateQuery,vec,undoQuery,last_twice]
  right_inv := by
    rintro (⟨x,b,y,z,w⟩|⟨z,b,x,y,w⟩) <;> cases b <;>
      simp [undoQuery,locateQuery,vec,last_twice]

def readQuery (a : Table Y) (b : Table X) : Query X Y → Bool
  | .inl (x,_) => a x
  | .inr (z,_) => b z

theorem answer_eq (π : X → Y) (a : Table Y) (b : Table X) (q : Coins X Y) (i : Four) :
    readQuery a b (locateQuery π q i) = answer π a b q i := by
  fin_cases i <;> rfl

end TensorFrontier.Cubic.Parity.Projection
