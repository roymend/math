import SingleSolve.Projection

namespace SingleSolve
open Matrix MvPolynomial
noncomputable section
variable {F I : Type} [Field F] {n m : ℕ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

def inputs (F J : Type) [Field F] : Set (P F J) := Set.range C ∪ Set.range X

lemma aff_sum {J : Type} (s : Finset J) (f : J → V F I) (h : ∀ j, Aff (f j)) :
    Aff (fun x y z => ∑ j ∈ s, f j x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aff_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact aff_add (h a) ih

def Y (d : Blocks m n) (a : Fin n →₀ ℕ) (F : Type) [Field F] (x y z : Idx m) :=
  test d x y z (epsA F) (epsB F) (epsC (res d a z F))

lemma aff_Y (d : Blocks m n) (a : Fin n →₀ ℕ) (F : Type) [Field F] (i j : Fin n) :
    Aff (fun x y z => Y d a F x y z i j) := by
  let p (x : Idx m) : F := if d.a x.1 = i ∧ d.b x.2 = j then 1 else 0
  let q (y : Idx m) : F := if d.b y.1 = i ∧ d.c y.2 = j then 1 else 0
  let r (z : Idx m) : F := if d.c z.1 = i ∧ d.a z.2 = j then res d a z F else 0
  refine ⟨(1 : Mat F (Fin n)) i j,fun x y z => jet 0 (p x) (q y) (r z),⟨p,q,r,fun _ _ _ => rfl⟩,?_⟩
  funext x y z
  simp only [Y,test,Matrix.add_apply,single_apply,one_apply,Pi.add_apply,ct,p,q,r]
  split_ifs <;> ext <;> simp [jet,epsA,epsB,epsC]

lemma aff_matrix (A B : Mat F (Fin n)) (d : Blocks m n) (a : Fin n →₀ ℕ) (i j : Fin n) :
    Aff (fun x y z => ((inc F).mapMatrix A * Y d a F x y z * (inc F).mapMatrix B) i j) := by
  simp only [Matrix.mul_apply,RingHom.mapMatrix_apply,map_apply]
  refine aff_sum _ (fun k x y z => (∑ l, inc F (A i l) * Y d a F x y z l k) * inc F (B k j)) ?_
  intro k
  simp_rw [mul_comm _ (inc F (B k j))]
  apply aff_mul (B k j) (v := fun x y z => ∑ l, inc F (A i l) * Y d a F x y z l k)
  exact aff_sum _ (fun l x y z => inc F (A i l) * Y d a F x y z l k)
    (fun l => aff_mul _ (aff_Y d a F l k))

def subY (A B : Mat F (Fin n)) (b : Fin n → F) (d : Blocks m n) (a : Fin n →₀ ℕ) :
    P F (Fin n) →+* V F (Idx m) :=
  RingHom.pi fun x => RingHom.pi fun y => RingHom.pi fun z =>
    put (inc F) ((inc F).mapMatrix A * Y d a F x y z * (inc F).mapMatrix B)
      (fun i => inc F (b i))

lemma subY_aff (A B : Mat F (Fin n)) (b : Fin n → F) (d : Blocks m n) (a : Fin n →₀ ℕ)
    (v : P F (Fin n)) (hv : v ∈ inputs F (Fin n)) : Aff (subY A B b d a v) := by
  rcases hv with ⟨k,rfl⟩|⟨⟨i,j⟩|i,rfl⟩
  · convert aff_ct (I := Idx m) k using 1
    funext x y z
    simp [subY,RingHom.pi,put,ct_eq]
  · convert aff_matrix A B d a i j using 1
    funext x y z
    simp [subY,RingHom.pi,put]
  · convert aff_ct (I := Idx m) (b i) using 1
    funext x y z
    simp [subY,RingHom.pi,put,ct_eq]
end
end SingleSolve
