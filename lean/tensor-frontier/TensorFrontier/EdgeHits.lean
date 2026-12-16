import TensorFrontier.EdgePorts

/-!
# Reading equal identifiers and counting earlier edges
-/
noncomputable section
open scoped Classical
namespace TensorFrontier.Cubic.Parity.Projection.EdgeList

open Finset Hardness Hardness.Rows

variable {n w : ℕ} {X Y : Type}

theorem pair_test (x y : Fin n) (s : List (Rows.Col (Fin n))) :
    ((agree x y s).1 = true ↔ ∀ f ∈ s, (f x).1 = (f y).1) ∧
    ((agree x y s).2 = true ↔ ∀ f ∈ s, (f x).2 = (f y).2) := by
  induction s with
  | nil => simp [agree,Rows.ok]
  | cons a s ih => simp [agree,both,same,ih]

theorem bits_match (G : Graph n w X Y) (x y : Fin n) :
    agree x y (cols G) = (decide (G.dst x = G.dst y),decide (G.src x = G.src y)) := by
  apply Prod.ext
  · rw [Bool.eq_iff_iff, (pair_test x y _).1]
    simp only [cols,List.forall_mem_map]
    simp [funext_iff]
  · rw [Bool.eq_iff_iff, (pair_test x y _).2]
    simp only [cols,List.forall_mem_map]
    simp [funext_iff]

def hits {I : Type} (p : I → Bool) (l : List I) := (l.filter p).length

theorem all_hits (f : Fin n → Address w) (x : Fin n) :
    hits (fun y => decide (f x = f y)) (List.finRange n) = degree f (f x) := by
  rw [hits,← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  simp [List.toFinset_filter,degree,eq_comm]

theorem earlier_hits (f : Fin n → Address w) (x : Fin n) (pre post : List (Fin n))
    (h : pre ++ x :: post = List.finRange n) :
    hits (fun y => decide (f x = f y)) pre = Ports.order f x := by
  have nd := List.nodup_finRange n
  have sort := (List.sortedLT_finRange n).pairwise
  rw [← h] at nd sort
  rw [List.pairwise_append] at sort
  have a := (List.nodup_append.mp nd).1
  rw [hits,← List.toFinset_card_of_nodup (a.filter _), List.toFinset_filter,Ports.order]
  congr 1
  ext i
  simp only [mem_filter,List.mem_toFinset,decide_eq_true_eq,mem_univ,true_and]
  constructor
  · rintro ⟨hi,eq⟩
    exact ⟨sort.2.2 i hi x (by simp),eq.symm⟩
  · rintro ⟨lt,eq⟩
    refine ⟨?_,eq.symm⟩
    have hi : i ∈ pre ++ x::post := by rw [h];simp
    rcases List.mem_append.mp hi with hp|ht
    · exact hp
    rcases List.mem_cons.mp ht with rfl|ht
    · exact (lt_irrefl _ lt).elim
    · exact (asymm lt ((List.pairwise_cons.mp sort.2.1).1 i ht)).elim

end TensorFrontier.Cubic.Parity.Projection.EdgeList
