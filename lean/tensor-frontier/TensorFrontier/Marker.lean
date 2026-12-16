import TensorFrontier.Addresses

/-!
# Zero gates with recognizable inputs

A marker is an unshared product with no internal children. Along with
zero, it receives a positive integer encoding its color, label position
and sort, and the variables in one row or column. This retains the
original value when appended at a sum. Its input wires have no repeats.
-/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace TensorFrontier.Hom.Sym


open MvPolynomial
variable {n : ℕ} {F : Type} {C I : Type} [Fintype C] [Fintype I]
namespace Marker

def line (v : Name n) (i : Fin n) : Cell n :=
  if v.1 then (i,v.2) else (v.2,i)

theorem line_injective (v : Name n) : Function.Injective (line v) := by
  rcases v with ⟨_|_,a⟩ <;> intro i j e <;> simpa [line] using e

theorem line_value (v u : Name n) (h : v.1 = u.1) {i j : Fin n}
    (e : line v i = line u j) : v = u := by
  apply Prod.ext h
  unfold line at e
  rw [h] at e
  split at e
  · exact congrArg (fun z : Cell n => z.2) e
  · exact congrArg Prod.fst e

def names (F : Type) (x : Option (Name n)) : Multiset (Input F n) :=
  match x with
  | none => 0
  | some v => univ.val.map (Sum.inr ∘ line v)

theorem no_const (c : F) (x : Option (Name n)) : Sum.inl c ∉ names F x := by
  cases x <;> simp [names]

theorem names_distinct (F : Type) (x : Option (Name n)) : (names F x).Nodup := by
  cases x with
  | none => simp [names]
  | some v => exact univ.nodup.map (Sum.inr_injective.comp (line_injective v))

theorem names_eq (π : Γ n) (x : Option (Name n)) :
    names F (x.map (ix π)) = (names F x).map (change π) := by
  cases x with
  | none => simp [names]
  | some v =>
    let σ := π (!v.1)
    have heq : univ.map σ.toEmbedding = univ := by ext; simp
    have perm : univ.val.map σ = (univ : Finset (Fin n)).val := congrArg Finset.val heq
    simp only [Option.map_some,names,Multiset.map_map]
    conv => lhs; arg 2; rw [← perm]
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i _
    rcases v with ⟨_|_,a⟩ <;> rfl

theorem recover {x y : Option (Name n)} (sort : x.map Prod.fst = y.map Prod.fst)
    (h : names F x = names F y) : x = y := by
  cases x <;> cases y <;> simp only [Option.map_some,Option.map_none,
    Option.some.injEq,reduceCtorEq] at sort ⊢
  rename_i v u
  have e : (Sum.inr (line v v.2) : Input F n) ∈ names F (some u) := by
    rw [← h]
    simp only [names]
    exact Multiset.mem_map.mpr ⟨v.2,by simp,rfl⟩
  simp only [names] at e
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp e
  exact line_value _ _ sort (Sum.inr.inj hi.symm)

variable [Field F] [CharZero F]

def tag (F : Type) [Field F] (c : C) (i : I) (s : Option Bool) : F :=
  ↑((Fintype.equivFin (C × I × Option Bool) (c,i,s)).val + 1)

theorem nonzero (c : C) (i : I) (s : Option Bool) : tag F c i s ≠ 0 := by
  unfold tag
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

theorem decode {c d : C} {i j : I} {s t : Option Bool} (e : tag F c i s = tag F d j t) :
    c = d ∧ i = j ∧ s = t := by
  have eq : (c,i,s) = (d,j,t) := (Fintype.equivFin _).injective
    (Fin.ext (Nat.succ.inj (Nat.cast_injective (R := F) e)))
  simpa using eq

def stamp (F : Type) [Field F] (c : C) (i : I) (x : Option (Name n)) : Multiset (Input F n) :=
  .inl 0 ::ₘ .inl (tag F c i (x.map Prod.fst)) ::ₘ names F x

theorem large (F : Type) [Field F] (c : C) (i : I) (x : Option (Name n)) :
    2 ≤ (stamp F c i x).card := by simp [stamp]

theorem distinct (c : C) (i : I) (x : Option (Name n)) : (stamp F c i x).Nodup := by
  simp [stamp,Multiset.nodup_cons,names_distinct,no_const,(nonzero (F := F) c i _).symm]

omit [CharZero F] in
theorem move (π : Γ n) (c : C) (i : I) (x : Option (Name n)) :
    stamp F c i (x.map (ix π)) = (stamp F c i x).map (change π) := by
  have e : (x.map (ix π)).map Prod.fst = x.map Prod.fst := by cases x <;> rfl
  rw [stamp,e,names_eq,stamp,Multiset.map_cons,Multiset.map_cons]
  rfl

theorem inject {c d : C} {i j : I} {x y : Option (Name n)}
    (h : stamp F c i x = stamp F d j y) : c = d ∧ i = j ∧ x = y := by
  unfold stamp at h
  simp only [← Multiset.singleton_add] at h
  replace h := add_left_cancel h
  simp only [Multiset.singleton_add] at h
  have mem := (show Sum.inl (tag F c i (x.map Prod.fst)) ∈
      Sum.inl (tag F d j (y.map Prod.fst)) ::ₘ names F y by
    rw [← h]
    exact Multiset.mem_cons_self ..)
  have e := Sum.inl.inj ((Multiset.mem_cons.mp mem).resolve_right (no_const _ _))
  obtain ⟨rfl,rfl,s⟩ := decode e
  rw [s] at h
  simp only [← Multiset.singleton_add] at h
  exact ⟨rfl,rfl,recover s (add_left_cancel h)⟩

end Marker

end TensorFrontier.Hom.Sym
