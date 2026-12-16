import TensorFrontier.Conservation
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Output table entries

Write one variable at the distinguished port of each hub. Shift the
coordinate of the second endpoint of each wire by its recorded total
change. The product then comes from an ordinary edge labeling.
-/
noncomputable section
open Finset OAI OAI.Hierarchy
open scoped Classical BigOperators
namespace TensorFrontier.Hom

open Net
namespace Kit
variable (D : Kit)

open MvPolynomial
variable (K : Type) [Field K]

def token (w : D.Hist) : D.Base → MvPolynomial D.Table K
  | .inr (.inl z) =>
    X ⟨z.1,fun e => Fintype.equivFin D.A
      (if D.S.G.left e.val = z.1 then z.2 e else z.2 e + D.delta w e.val)⟩
  | _ => 1

def emit (w : D.Hist) (c : D.Base) (o : Option D.S.E) : MvPolynomial D.Table K :=
  if ∃ u, D.role c = .hub u ∧ o = some (D.S.pick u).1 then D.token K w c else 1

theorem emit_degree (w : D.Hist) (c : D.Base) (o : Option D.S.E) :
    (D.emit K w c o).totalDegree ≤ 1 := by
  unfold emit
  split
  · rcases c with i | ⟨u,z⟩ | ⟨e,x,j⟩ <;> simp [token]
  · simp

theorem emit_eq (w : D.Hist) (c : D.Base) (o : Option D.S.E) :
    D.emit K w c o = ∏ u, if o = some (D.S.pick u).1 ∧ D.role c = .hub u
      then D.token K w c else 1 := by
  unfold emit
  split
  · rename_i he
    obtain ⟨u,hu,ho⟩ := he
    rw [prod_eq_single u]
    · rw [ite_eq_left ⟨ho,hu⟩]
    · intro v _ hv
      exact ite_eq_right (fun e => hv (Role.hub.inj (e.2.symm.trans hu)))
    · simp
  · rename_i no
    exact (prod_eq_one fun u _ => ite_eq_right fun e => no ⟨u,e.2,e.1⟩).symm

variable {P : Pattern} (x : P.V → D.Base) (a : D.S.Act P) (h : Flow (D.roles x) a)

def labels (h : Flow (D.roles x) a) : D.Shifts :=
  fun e => D.portValues x a h (e,false)

def number : D.Shifts ≃ (D.S.E → Fin D.q) :=
  Equiv.arrowCongr (Equiv.refl _) (Fintype.equivFin D.A)

/-- The correction w is chosen once for all terms. Terms with another
history still group by their original labeling and their history. -/
def address (w v : D.Hist) (b : D.Shifts) (u : D.S.V) : D.Table :=
  ⟨u,fun e => Fintype.equivFin D.A (if D.S.G.left e.val = u then b e.val
    else (b e.val + D.delta v e.val) + D.delta w e.val)⟩

def word (w v : D.Hist) (b : D.Shifts) : MvPolynomial D.Table K :=
  ∏ u, X (D.address w v b u)

theorem word_same (w : D.Hist) (b : D.Shifts) :
    D.word K w w b = D.S.G.assignmentMonomial K (D.number b) := by
  simp only [word,address,D.twice,ite_self]
  rfl

theorem token_at (w : D.Hist) (u : D.S.V) :
    D.token K w (x (h.hub u)) = X (D.address w (D.hist x a) (D.labels x a h) u) := by
  have hr : D.role (x (h.hub u)) = .hub u := h.role_hub u
  have tuple : ∃ z : D.Tuple u, x (h.hub u) = .inr (.inl ⟨u,z⟩) := by
    generalize x (h.hub u) = c at *
    rcases c with i | ⟨v,z⟩ | ⟨e,y,j⟩
    · contradiction
    · have e : v = u := Role.hub.inj hr
      subst v
      exact ⟨z,rfl⟩
    · contradiction
  obtain ⟨z,hz⟩ := tuple
  rw [hz,token,address]
  apply congrArg X
  apply congrArg (Sigma.mk u)
  funext e
  apply congrArg (Fintype.equivFin D.A)
  have read (p : Bool) (he : D.S.owner (e.val,p) = u) :
      D.portValues x a h (e.val,p) = z e := by
    simp only [portValues,he,hz,showAt,dite_eq_left e.property]
  by_cases he : D.S.G.left e.val = u
  · simp only [ite_eq_left he,labels,read false he]
  · have tr := D.conservation x a h e.val
    rw [read true (e.property.resolve_left he)] at tr
    simp only [ite_eq_right he,labels,tr,← add_assoc,D.xor,zero_add]

theorem emission (w : D.Hist) :
    (∏ i : P.Flag, D.emit K w (x (P.endpoint i)) (a i.1)) =
      D.word K w (D.hist x a) (D.labels x a h) := by
  simp_rw [emit_eq]
  rw [prod_comm,word]
  apply prod_congr rfl
  intro u _
  have test (i : P.Flag) :
      (a i.1 = some (D.S.pick u).1 ∧ D.role (x (P.endpoint i)) = .hub u)
        ↔ i = h.atPort (D.S.pick u) := by
    have he := h.identified (D.S.pick u) i
    rw [owner_pick] at he
    exact he
  simp only [test,prod_ite_eq',mem_univ,ite_true]
  exact D.token_at K x a h w u

end Kit
end TensorFrontier.Hom
