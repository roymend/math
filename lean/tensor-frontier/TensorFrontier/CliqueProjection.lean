import TensorFrontier.Glue
import TensorFrontier.Tables

/-!
# A field-independent clique projection

A global edge assignment contributes once, without a factorial.
The coefficient of each chosen subset can be an arbitrary scalar.
-/
noncomputable section
open Finset MvPolynomial OAI OAI.Hierarchy OAI.Computability.VPVNP
open scoped Classical BigOperators
namespace TensorFrontier.Clique
variable {F : Type} [Field F] {n k d q : ℕ}
  {S T : Finset (Fin n)} {i j : Fin n}
variable {G : IncidenceGraph} {f : G.TableVar q ↪ Fin n}
  {a b : G.E → Fin q} {u v : G.V}

def projection (F : Type) [Field F] (f : G.TableVar q ↪ Fin n) :
    Var n → MvPolynomial (G.TableVar q) F
  | .inl i => if h : valid f i then X h.code.choose else 0
  | .inr (i,j) => if compatible f i j then 1 else 0

theorem proj_degree (F : Type) [Field F] (f : G.TableVar q ↪ Fin n) (x) :
    (projection F f x).totalDegree ≤ 2 := by
  rcases x with i|⟨i,j⟩ <;> rw [projection] <;> split <;> simp

theorem proj_var (F : Type) [Field F] (f : G.TableVar q ↪ Fin n) (a : G.E → Fin q) (v) :
    projection F f (.inl (f (G.tableIndex a v))) = X (G.tableIndex a v) := by
  have h : valid f (f (G.tableIndex a v)) := ⟨a,shown.mpr ⟨_,rfl⟩⟩
  rw [projection,dite_eq_left h,f.injective h.code.choose_spec]

theorem proj_term (F : Type) [Field F] (f : G.TableVar q ↪ Fin n) (a) :
    aeval (projection F f) (term F (display f a)) = G.assignmentMonomial F a := by
  have edges (z : Fin n × Fin n) (hz : z ∈ pairs (display f a)) :
      projection F f (.inr z) = 1 := by
    rcases z with ⟨i,j⟩
    exact ite_eq_left ((display_good f a).2 _ hz)
  simp only [term,map_mul,map_prod,aeval_X]
  rw [prod_eq_one edges,mul_one,display,prod_image (place_inj f a).injOn]
  simp only [proj_var,IncidenceGraph.assignmentMonomial]

theorem vanishes (F : Type) [Field F] (bad : ¬Good f S) :
    aeval (projection F f) (term F S) = 0 := by
  simp only [term,map_mul,map_prod,aeval_X]
  unfold Good at bad
  rcases not_and_or.mp bad with l|r
  · push Not at l
    obtain ⟨i,hi,no⟩ := l
    have eq : projection F f (.inl i) = 0 := dite_eq_right no
    rw [prod_eq_zero hi eq,zero_mul]
  · push Not at r
    obtain ⟨⟨i,j⟩,h,no⟩ := r
    have eq : projection F f (.inr (i,j)) = 0 := ite_eq_right no
    rw [prod_eq_zero h eq,mul_zero]

theorem projection_eq (f : G.TableVar q ↪ Fin n) (w : Finset (Fin n) → F) :
    aeval (projection F f) (weighted (Fintype.card G.V) w) =
      State.tableSum G (w ∘ display f) := by
  let Y := (univ : Finset (Fin n)).powersetCard (Fintype.card G.V)
  have sub : univ.image (display f) ⊆ Y := by
    intro T ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _,display_size ..⟩
  rw [weighted,map_sum]
  rw [← sum_subset sub, sum_image (display_inj f).injOn]
  · simp only [map_mul,aeval_C,proj_term,State.tableSum,Function.comp_apply]
    rfl
  · intro T ht no
    have ng : ¬Good f T := by
      intro ok
      obtain ⟨a,h⟩ := ok.glue (mem_powersetCard.mp ht).2
      exact no (mem_image.mpr ⟨a,mem_univ _,h.symm⟩)
    rw [map_mul,vanishes F ng,mul_zero]

theorem projection_step (f : G.TableVar q ↪ Fin n) (w : Finset (Fin n) → F) :
    Quadratic 1 (weighted (Fintype.card G.V) w) (State.tableSum G (w ∘ display f)) := by
  refine ⟨{0},fun _ => 1,fun _ => projection F f,by simp,fun _ => proj_degree F f,?_⟩
  simp only [sum_singleton,map_one,one_mul,projection_eq]

end TensorFrontier.Clique
