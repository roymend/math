import TensorFrontier.Allowance
import TensorFrontier.DistinctRegime
import TensorFrontier.NarrowRegime
import TensorFrontier.Detection

/-! # Two ways to recover a weighted table from a signed sum -/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom
open Net

variable {S : Net} {p q B n a b d : ℕ}
variable {H : ℕ} {K T : Type} [Field K] [Fintype T] {G : T → Pattern}
  {c : T → K} {i : T}


structure Recovers (S : Net) (G : T → Pattern) (c : T → K) (n d q : ℕ) : Prop where
  detects : Detects S (source G c n)
  extract : ∃ W : (S.E → Fin q) → K, (∀ b, W b ≠ 0) ∧
    Quadratic ((2*S.target+1)*(d+1)^4) (source G c n) (State.tableSum S.G W)

variable [CharZero K]

theorem recover {o l m k : ℕ}
    (hd : ∀ i, (G i).deg ≤ d) (fit : (palette S p o l m).slotsUsed ≤ n)
    (live : ∃ w, (palette S p o l m).live G c k w) :
    Recovers S G c n d (2^p) := by
  refine ⟨(palette S p o l m).detects fit live,?_⟩
  rw [← palette_card S p o l m]
  exact (palette S p o l m).extraction d fit hd live

theorem ordinary (hG : Reduced G) (hc : ∀ j, c j ≠ 0) (hd : ∀ i, (G i).deg ≤ d)
    (hm : Kit.Maximal S G B i) (he : Eligible S (G i) B)
    (bound : max (G i).l (G i).r + overhead S*((2^p)^3+B) ≤ n) :
    Recovers S G c n d (2^p) := by
  let o := max (G i).l (G i).r
  let D := palette S p o B 1
  obtain ⟨k,_,live⟩ := D.distinct_live c hc hG hm he (le_max_left ..) (le_max_right ..)
    (serial_room ..) (by exact Nat.one_pos)
  exact recover hd ((slots_le ..).trans (by simpa [o] using bound)) live

theorem narrow (hG : Reduced G) (hc : ∀ j, c j ≠ 0) (hd : ∀ i, (G i).deg ≤ d)
    (he : Eligible S (G i) B)
    (small : ∀ j, Eligible S (G j) B → min (G j).l (G j).r ≤ (2^p)^5)
    (le : 8 ≤ H) (large : 2*H+8 ≤ 2^p) (cost : copiesNeeded S 1 ≤ 2^p)
    (hh : Fintype.card T ≤ 2^((2^p)^(H-1))) (room : (2^p)^(2*H+8) ≤ n) :
    Recovers S G c n d (2^p) := by
  let D := palette S p 1 0 ((2^p)^(2*H+4))
  obtain ⟨k,_,live⟩ := D.narrow_live c hc hG he small
    (auxiliary_size le large hh) (auxiliary_room le (by omega))
    (by exact Nat.one_pos) (by exact Nat.succ_pos _)
  exact recover hd (auxiliary_fit S cost room) live

end TensorFrontier.Hom
