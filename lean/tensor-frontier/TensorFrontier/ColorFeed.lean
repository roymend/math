import TensorFrontier.Blocks
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators

/-!
# Injecting the three shared indices

A symbol for a pair of color classes is a word of length s on every
crossing edge. Internal edges are fixed to one symbol on both ends.
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.OddGraph
open Color
variable {V : Type} {E : V → V → Prop} {g : V → Color} {d s i j k : ℕ}

structure Code (E : V → V → Prop) (g : V → Color) (a b : Color) (d s r : ℕ) where
  get : Fin r → V → V → Fin s → Fin d
  identify : ∀ x y, (∀ u v, g u = a → g v = b → E u v → ∀ t,
    get x u v t = get y u v t) → x = y

def makeCode [Fintype V] (E : V → V → Prop) (g : V → Color) (a b : Color)
    {z : ℕ} (hd : 0 < d) (s : ℕ) (hc : Fintype.card (Cross E g a b) = z) :
    Code E g a b d s (d^(s*z)) := by
  classical
  let e : Fin (d^(s*z)) ≃ (Cross E g a b → Fin s → Fin d) :=
    Fintype.equivOfCardEq (by simp [hc,pow_mul])
  refine ⟨fun x u v t =>
    if h : g u = a ∧ g v = b ∧ E u v then e x ⟨(u,v),h⟩ t else ⟨0,hd⟩,?_⟩
  intro x y he
  apply e.injective
  funext p t
  obtain ⟨⟨u,v⟩,h⟩ := p
  simpa [h] using he u v h.1 h.2.1 h.2.2 t

structure Codes (E : V → V → Prop) (g : V → Color) (d s i j k : ℕ) where
  zero : Fin d
  ab : Code E g A B d s i
  cb : Code E g C B d s j
  ac : Code E g A C d s k

namespace Codes
variable (L : Codes E g d s i j k)

def xword (x : Fin i × Fin k) (u : V) (t : Fin s) (v : {v // E u v}) : Fin d :=
  match g v.val with
  | A => L.zero
  | B => L.ab.get x.1 u v.val t
  | C => L.ac.get x.2 u v.val t

def yword (y : Fin k × Fin j) (u : V) (t : Fin s) (v : {v // E u v}) : Fin d :=
  match g v.val with
  | A => L.ac.get y.1 v.val u t
  | B => L.cb.get y.2 u v.val t
  | C => L.zero

def zword (z : Fin i × Fin j) (u : V) (t : Fin s) (v : {v // E u v}) : Fin d :=
  match g v.val with
  | A => L.ab.get z.1 v.val u t
  | B => L.zero
  | C => L.cb.get z.2 v.val u t

def feed (x : Fin i × Fin k) (y : Fin k × Fin j) (z : Fin i × Fin j) (u : V) :
    Fin s → Leg E d u :=
  match g u with
  | A => L.xword x u
  | B => L.zword z u
  | C => L.yword y u

theorem consistent (sym : ∀ u v, E u v → E v u)
    (x : Fin i × Fin k) (y : Fin k × Fin j) (z : Fin i × Fin j) :
    (∀ t u v (h : E u v), L.feed x y z u t ⟨v,h⟩ = L.feed x y z v t ⟨u,sym u v h⟩) ↔
      x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 := by
  constructor
  · intro h
    refine ⟨L.ab.identify _ _ ?_,L.ac.identify _ _ ?_,L.cb.identify _ _ ?_⟩ <;>
      intro u v hu hv e t <;>
      simpa only [feed,hu,hv,xword,yword,zword] using h t u v e
  · rintro ⟨a,b,c⟩ t u v h
    cases hu : g u <;> cases hv : g v <;>
      simp only [feed,hu,hv,xword,yword,zword,a,b,c]

theorem entry (F : Type*) [Field F] (sym : ∀ u v, E u v → E v u)
    (x : Fin i × Fin k) (y : Fin k × Fin j) (z : Fin i × Fin j) :
    ((graphTensor F E sym d).power s) (L.feed x y z) =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0 := by
  unfold ArrayTensor.power graphTensor
  rw [Fintype.prod_boole]
  have h := L.consistent sym x y z
  split_ifs with a b b
  · rfl
  · exact (b (h.mp a)).elim
  · exact (a (h.mpr b)).elim
  · rfl

end Codes

end TensorFrontier.OddGraph
