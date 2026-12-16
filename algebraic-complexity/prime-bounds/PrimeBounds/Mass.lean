import PrimeBounds.Alternation
/-!
# Signed counts of ends at each A index

These integer vectors control both the order test and the Euclidean
part of the displacement estimate.
-/
noncomputable section
open scoped Classical BigOperators
namespace PrimeBounds
namespace Path
open Circuit.Solve
variable {k : ℕ}

abbrev Count (k : ℕ) := Vertex k → ℤ
def delta (i : Vertex k) : Count k := Pi.single i 1
def key : End k → Vertex k
  | (none,false) => 0
  | (none,true) => Fin.last k
  | (some (.inl i),_) => i
  | (some (.inr j),false) => j.castSucc
  | (some (.inr j),true) => j.succ

def weight (e : End k) : ℤ :=
  match e.1 with
  | some (.inl _) => 1
  | _ => -1

def vector (e : End k) : Count k := weight e • delta (key e)
def mass (s : Finset (End k)) := ∑ e ∈ s, vector e
def total (c : Count k) := ∑ i, c i

@[simp] theorem total_delta (i : Vertex k) : total (delta i) = 1 := by
  simp [total,delta,Pi.single_apply]

@[simp] theorem total_add (c b : Count k) : total (c+b) = total c + total b := by
  simp [total,Finset.sum_add_distrib]

@[simp] theorem total_neg (c : Count k) : total (-c) = -total c := by
  simp [total,Finset.sum_neg_distrib]

@[simp] theorem total_sub (c b : Count k) : total (c-b) = total c - total b := by
  simp [total,Finset.sum_sub_distrib]

@[simp] theorem total_zero : total (0 : Count k) = 0 := by simp [total]

theorem delta_inj : Function.Injective (delta (k:=k)) := by
  intro i j h
  by_contra he
  have e := congrFun h i
  simp [delta,he] at e

@[simp] theorem mass_A (i : Vertex k) : mass (toes (A i)) = delta i + delta i := by
  simp [mass,toes,vector,weight,key,A]

@[simp] theorem mass_B (j : Edge k) : mass (toes (B j)) = -delta j.castSucc - delta j.succ := by
  simp [mass,toes,vector,weight,key,B,sub_eq_add_neg]

theorem mass_union {s t : Finset (End k)} (h : Disjoint s t) :
    mass (s ∪ t) = mass s + mass t := Finset.sum_union h

theorem mass_front (s : Finset (Slot k)) : mass (front s) = -delta 0 + mass (feet s) := by
  unfold mass front initial
  rw [Finset.sum_insert (by simp)]
  simp [vector,weight,key]

theorem mass_more {s : Finset (Slot k)} {i : Slot k} (h : i ∉ s) :
    mass (front (insert i s)) = mass (front s) + mass (toes i) := by
  have hd : Disjoint (toes i) (feet s) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨(_|j),b⟩ h₁ h₂
    · simp at h₁
    · simp at h₁
      simp [h₁,h] at h₂
  rw [mass_front,mass_front,feet_insert,mass_union hd]
  abel

theorem mass_pre (i : Vertex k) : mass (front (pre i)) = -delta i := by
  induction i using Fin.induction with
  | zero => rw [mass_front]; simp [feet,mass]
  | succ j ih =>
    rw [← post_insert,mass_more (by simp),← pre_insert,mass_more (not_A_pre _),ih,mass_A,mass_B]
    abel

@[simp] theorem mass_post (i : Vertex k) : mass (front (post i)) = delta i := by
  rw [← pre_insert,mass_more (not_A_pre _),mass_pre,mass_A]
  abel

theorem mass_all : mass (Finset.univ : Finset (End k)) = 0 := by
  have he : Finset.univ = insert (terminal (Slot k)) (front (post (Fin.last k))) := by
    ext ⟨(_|i),b⟩
    · cases b <;> simp [terminal,front,initial]
    · simp [front]
  rw [he]
  unfold mass
  rw [Finset.sum_insert (by simp [front,initial,terminal])]
  change vector (terminal _) + mass _ = 0
  rw [mass_post]
  simp [terminal,vector,weight,key]

theorem mass_compl (s : Finset (End k)) : mass sᶜ = -mass s := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mass_union disjoint_compl_left,show sᶜ ∪ s = Finset.univ by ext i; simp [or_iff_not_imp_left],mass_all]

end Path
end PrimeBounds
