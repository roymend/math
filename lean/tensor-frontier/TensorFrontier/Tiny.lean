import TensorFrontier.Build

/-! # A degree-two label can be expanded using quadratically many terms -/
noncomputable section
open OAI OAI.Hierarchy OAI.Computability.VPVNP
open Finset MvPolynomial
open scoped Classical BigOperators
namespace TensorFrontier
namespace Build
variable {F σ : Type} [Field F] {m : Model} {A B : Set (MvPolynomial σ F)}
  {p q : MvPolynomial σ F} {s t : ℕ}

def atom : Option σ → σ →₀ ℕ
  | none => 0
  | some i => Finsupp.single i 1

theorem two_atoms (v : σ →₀ ℕ) (hv : v.degree ≤ 2) :
    ∃ i j, v = atom i + atom j := by
  have h : (Finsupp.toMultiset v).card = v.degree := Finsupp.card_toMultiset _
  rcases (show v.degree = 0 ∨ v.degree = 1 ∨ v.degree = 2 by omega) with h0|h1|h2
  · exact ⟨none,none,by rw [(Finsupp.degree_eq_zero_iff v).mp h0]; simp [atom]⟩
  · obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp (h.trans h1)
    exact ⟨some i,none,by simpa [atom] using congrArg Multiset.toFinsupp hi⟩
  · obtain ⟨i,j,hij⟩ := Multiset.card_eq_two.mp (h.trans h2)
    refine ⟨some i,some j,?_⟩
    have e : Finsupp.toMultiset v = ({i} : Multiset σ) + {j} :=
      hij.trans (Multiset.singleton_add i {j}).symm
    have he := congrArg Multiset.toFinsupp e
    rw [Multiset.toFinsupp_add] at he
    simpa [atom] using he

theorem small_support [Fintype σ] (h : p.totalDegree ≤ 2) :
    p.support.card ≤ (Fintype.card σ+1)^2 := by
  let u (x : Option σ × Option σ) := atom x.1 + atom x.2
  have sub : p.support ⊆ univ.image u := by
    intro v hv
    obtain ⟨i,j,e⟩ := two_atoms v ((le_totalDegree hv).trans h)
    exact mem_image.mpr ⟨(i,j),mem_univ _,e.symm⟩
  exact ((card_le_card sub).trans card_image_le).trans_eq (by simp [sq])

theorem extend_atom (i : Option σ) (v : σ →₀ ℕ) (c : F) (h : Build m A s (q * monomial v c)) :
    Build m A (s+1) (q * monomial (v+atom i) c) := by
  cases i with
  | none => simpa [atom] using h.relax (Nat.le_succ s)
  | some j => simpa [atom,monomial_add_single,mul_assoc] using var j h

theorem one_term (v : σ →₀ ℕ) (c : F) (hv : v.degree ≤ 2) (hq : Build m A 0 q) :
    Build m A 3 (q * monomial v c) := by
  obtain ⟨i,j,rfl⟩ := two_atoms v hv
  apply extend_atom
  simpa using extend_atom i 0 c (by simpa using scale c hq)

def labelCost (σ : Type) [Fintype σ] := (Fintype.card σ + 1)^2 * 4

theorem label [Fintype σ] (h : p.totalDegree ≤ 2) (hq : Build m A 0 q) :
    Build m A (labelCost σ) (q*p) := by
  have e := as_sum p
  rw [e,mul_sum]
  exact (Build.sum _ _ (fun v hv => one_term _ _ ((le_totalDegree hv).trans h) hq)).relax
    (Nat.mul_le_mul_right 4 (small_support h))

theorem small [Fintype σ] (h : p.totalDegree ≤ 2) : Build m A (labelCost σ) p := by
  simpa using label h (unit (m := m) A)

theorem label_pos (σ : Type) [Fintype σ] : 1 ≤ labelCost σ := by
  unfold labelCost
  exact Nat.succ_le_of_lt (by positivity)

end Build
end TensorFrontier
