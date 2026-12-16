import TensorFrontier.RecoverGame

/-!
# The table fixes satisfaction under all renamings of the vertices
-/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic.Parity.Projection

open Hardness Tabulate
variable {D n m : ℕ} {X Y : Type}

namespace Endpoints

theorem joined (S : Endpoints D n) (e f : Fin n) :
    (S.pairInfo (S.slots e) (S.slots f)).isSome ↔ S.site f = S.site e := by
  unfold site
  rcases S.slots e with ⟨i,x⟩
  rcases S.slots f with ⟨j,y⟩
  simp [pairInfo]

theorem transfer (S T : Endpoints D n)
    (h : ∀ e f, S.pairInfo (S.slots e) (S.slots f) =
      T.pairInfo (T.slots e) (T.slots f)) (x : Fin S.count → X) :
    ∃ y : Fin T.count → X, ∀ e, y (T.site e) = x (S.site e) := by
  refine ⟨fun i => x (S.site (T.slots.symm ⟨i,0⟩)),fun e => ?_⟩
  apply congrArg x
  rw [← S.joined,h,T.joined]
  simp [site]

end Endpoints
namespace Game

theorem same_perfect (G H : Game D n X Y) (h : G.raw = H.raw) (p : G.perfect) :
    H.perfect := by
  obtain ⟨x,y,ok⟩ := p
  obtain ⟨a,ha⟩ := G.src.transfer H.src
    (fun e f => congrArg (·.2.2.2.2) (G.recover_view h e f)) x
  obtain ⟨b,hb⟩ := G.dst.transfer H.dst
    (fun e f => congrArg (·.2.2.2.1) (G.recover_view h e f)) y
  refine ⟨a,b,fun e => ?_⟩
  have hm : G.map e = H.map e := congrArg (·.2.1) (G.recover_view h e e)
  rw [ha,hb,← hm,ok]

theorem incompatible (G : Game D n X Y) (H : Game D m X Y) (hn : 0 < n)
    (eq : G.raw = H.raw) (p : G.perfect) (s : H.small) : False := by
  have e := congrArg (fun w => (w.filterMap sizeOfEntry).length) eq
  simp only [raw,length_read] at e
  subst m
  obtain ⟨x,y,ok⟩ := G.same_perfect H eq p
  have h := s x y
  simp [win,ok] at h
  linarith only [h, (Nat.cast_pos.mpr hn : (0:ℝ) < n)]

end Game

end TensorFrontier.Cubic.Parity.Projection
