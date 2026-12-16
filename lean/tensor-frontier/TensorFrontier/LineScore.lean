import TensorFrontier.PlugNetwork
import TensorFrontier.PlugCost

/-! # The port sum within a single replacement -/
noncomputable section
open Finset Equiv
open scoped Classical BigOperators
namespace TensorFrontier.Cubic

namespace Girth
variable {g : ℕ} {X V : Type}

variable (G : Network V) (D : Plug X)
  (v : V) (l : Line) {d : Vertex V X → Vertex V X → ℝ}

def endAt (v : V) (l : Line) (b : Bool) : Vertex V X := (port v (.inr (l,b))).1

def rim (d : Vertex V X → Vertex V X → ℝ) :=
  d (endAt v l true) (inner v l (false,D.origin)) +
    d (endAt v l false) (inner v l (true,D.origin))

def shore (v : V) (l : Line) (b : Bool) (x : X) := inner v l (b,x)

def outgoing (d : Vertex V X → Vertex V X → ℝ) (z : Vertex V X) :=
  ∑ i, d z ((replace G D).dst z i)

variable [Fintype V] [Fintype X]

def cost (d : Vertex V X → Vertex V X → ℝ) :=
  D.span (shore v l true) (shore v l false) d (endAt v l true) (endAt v l false)

def outerZero (d : Vertex V X → Vertex V X → ℝ) (x : X) :=
  d (D.source (shore v l true) (endAt v l true) x) (shore v l false x)

def discrepancy (d : Vertex V X → Vertex V X → ℝ) :=
  d (shore v l true D.origin) (endAt v l false) -
    d (endAt v l true) (shore v l false D.origin)

def travel (d : Vertex V X → Vertex V X → ℝ) (i : Letter) (x : X) :=
  d (shore v l true x) (shore v l false (D.link i x))

omit [Fintype V] [Fintype X] in
theorem top_edges (d : Vertex V X → Vertex V X → ℝ) (x : X) :
    outgoing G D d (shore v l true x) =
      (outerZero D v l d x + if x = D.origin then discrepancy D v l d else 0) +
      travel D v l d 1 x + travel D v l d 2 x := by
  rw [outgoing,Fin.sum_univ_three]
  by_cases e : x = D.origin
  · subst x
    simp [Network.dst,replace,shore,splice,inner,resume,outerZero,Plug.source,
      discrepancy,travel,Plug.step,endAt]
  · simp [Network.dst,replace,shore,splice,inner,resume,outerZero,Plug.source,
      travel,Plug.step,e,D.zero]

theorem bottom_edges (h : Valid d) (x : X) :
    outgoing G D d (shore v l false x) =
      outerZero D v l d x + travel D v l d 1 ((D.link 1).symm x) +
      travel D v l d 2 ((D.link 2).symm x) := by
  rw [outgoing,Fin.sum_univ_three]
  by_cases e : x = D.origin
  · subst x
    simp [Network.dst,replace,shore,splice,inner,resume,outerZero,Plug.source,
      travel,Plug.step,endAt,h.sym]
  · simp [Network.dst,replace,shore,splice,inner,resume,outerZero,Plug.source,
      travel,Plug.step,e,D.zero,h.sym]

theorem total_line (h : Valid d) :
    rim D v l d + (∑ z : Site X, outgoing G D d (inner v l z)) =
      2 * cost D v l d := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change rim D v l d + ((∑ x, outgoing G D d (shore v l true x)) +
    ∑ x, outgoing G D d (shore v l false x)) = _
  simp_rw [top_edges,bottom_edges G D v l h,sum_add_distrib]
  rw [Equiv.sum_comp (D.link 1).symm (travel D v l d 1),
    Equiv.sum_comp (D.link 2).symm (travel D v l d 2)]
  simp only [sum_ite_eq' _ D.origin, mem_univ, ↓reduceIte]
  have e : d (endAt v l false) (inner v l (true,D.origin)) =
      d (shore v l true D.origin) (endAt v l false) := h.sym ..
  simp only [cost,Plug.span,travel,outerZero,discrepancy,rim,e]
  unfold shore
  ring

end Girth

end TensorFrontier.Cubic
