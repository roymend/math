import TensorFrontier.RectSides
import TensorFrontier.RectTransfer

/-!
# From orbit bounds to linear combinations of homomorphism polynomials

The argument uses two support bounds on each gate's child multiset.
Each union of a parent and child support fits in one square expression.
The input permutation extensions may be nonunique and need not
satisfy a group law.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Rectangular

namespace Restriction
open TensorFrontier.Hom.Sym (Name Γ R Expr Term Assign init collect Described ix Fixes moves)
open MvPolynomial
variable {n m d k : ℕ} {F : Type} [Field F]
variable [CharZero F]
variable {i : Name (n+m)} {U V S T : Finset (Name (n+m))} {p : Moves n m}
  {x y : R F (n+m)} {u v : Value n m F} {f : Term F (n+m)}

variable {s t b N : ℕ}

def space (b N : ℕ) := 2*(2*b+1+N)

def Good (b N : ℕ) (v : Value n m F) :=
  (∃ U, U.card ≤ Limit b N n ∧ Holds (rows n m F) U v) ∧
  (∃ V, V.card ≤ Limit b N m ∧ Holds (cols n m F) V v) ∧
  Brief (space b N + space b N) (space b N) v

theorem input (b N : ℕ) (i : Label F (Fin n) (Fin m)) :
    Good b N (fun X => read F X (leaf i)) := by
  obtain ⟨a,r,_⟩ := input_exposed b N 0 i
  refine ⟨a,r,?_⟩
  rcases i with c|⟨i,j⟩
  · refine ⟨∅,by simp [Active],by simp,C c,Described.const ..,?_⟩
    rw [shadow_C]
    simp [leaf,read]
  let S := pack ({i} : Finset (Fin n)) ({j} : Finset (Fin m))
  let z := (Square.row m i,Square.col n j)
  refine ⟨S,real_pack {i} {j},(pack_bound _ _).trans (by simp [space];omega),
    1 * MvPolynomial.X z,Described.one.times ?_ ?_,?_⟩
  · exact mem_union_left _ (mem_image_of_mem (fun i => (false,Square.row m i))
      (mem_singleton_self i))
  · exact mem_union_right _ (mem_image_of_mem (fun j => (true,Square.col n j))
      (mem_singleton_self j))
  funext X
  simp [z,shadow_X,Square.original,leaf,read]

variable {D : Circuit F (Fin n) (Fin m)}

theorem simulate (h : D.Sides s t) (ok : Ready b N) (l : N ≤ n → s ≤ n^b)
    (r : N ≤ m → t ≤ m^b) (g : D.G) : Good b N (D.value g) := by
  induction g using D.induction with
  | step g ih =>
    cases eq : D.op g with
    | inl i =>
      rw [D.atom eq]
      exact input _ _ _
    | inr op =>
      have all (v) (hv : v ∈ D.kids g) : Good b N v := by
        obtain ⟨i,u,rfl⟩ := Multiset.mem_map.mp hv
        exact ih i u
      obtain ⟨a,c⟩ := h.bags g
      obtain ⟨U,u,x⟩ := supported (A := rows n m F) (B := D.kids g) (fun _ _ => rfl) ok
        (fun z => a.trans (l z)) (fun v hv => (all v hv).1)
      obtain ⟨V,v,y⟩ := supported (A := cols n m F) (B := D.kids g) (fun _ _ => rfl) ok
        (fun z => c.trans (r z)) (fun v hv => (all v hv).2.1)
      have size : (pack U V).card ≤ space b N := by
        have := (pack_bound U V).trans (Nat.add_le_add
          (u.trans (Circuit.cap ..)) (v.trans (Circuit.cap ..)))
        unfold space
        omega
      rw [D.internal eq]
      exact ⟨⟨U,u,row_merge x op⟩,⟨V,v,col_merge y op⟩,pack U V,real_pack U V,size,
        assembled (real_pack U V) size (stability x y) (fun _ hv => (all _ hv).2.2) op⟩

theorem lower (h : D.Sides s t) (ok : Ready b N)
    (l : N ≤ n → s ≤ n^b) (r : N ≤ m → t ≤ m^b) :
    Span .circuit (space b N + space b N) (D.val D.root) := by
  obtain ⟨T,a,z,w⟩ := (simulate h ok l r D.root).2.2
  have e := eliminate (empty_subset _) a (z.trans (Nat.le_add_right ..)) w
  rw [stays (fun p _ => h.fixed p)] at e
  exact present e

end Restriction

variable {I F : Type} [Field F] [CharZero F] {n m : I → ℕ} {P : Family (F := F) n m}

theorem Separate.span (h : Separate P) : Representable .circuit P := by
  obtain ⟨s,t,e⟩ := h
  obtain ⟨b,N,a,o⟩ := t.side
  refine ⟨Restriction.space b N + Restriction.space b N,fun i => ?_⟩
  obtain ⟨D,r,w⟩ := e i
  rw [← r]
  exact Restriction.lower w a (o _) (o _)

theorem SmallOrbits.span (h : SmallOrbits P) (a : Comparable n m) :
    Representable .circuit P := by
  obtain ⟨s,t,e⟩ := h
  obtain ⟨b,N,z,o⟩ := a.side t
  refine ⟨Restriction.space b N + Restriction.space b N,fun i => ?_⟩
  obtain ⟨D,r,w⟩ := e i
  rw [← r]
  exact Restriction.lower w.sides z (o i _ (.inl rfl)) (o i _ (.inr rfl))

end TensorFrontier.Hom.Rectangular
