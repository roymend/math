import TensorFrontier.CutTables
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Cubic graphs in the local neighbor representation

Each vertex has three numbered ports. A fixed-point-free matching
joins the ports and gives the number of the reverse port. Parallel
edges are permitted in the source graph. The output will be simple.
-/
open Finset
open scoped BigOperators Classical
namespace TensorFrontier.Cubic

variable {V W : Type} {d : V → V → ℝ} {u v x y z P Q : V}

abbrev Port (V : Type) := V × Fin 3

structure Network (V : Type) where
  mate : Port V → Port V
  back : Function.Involutive mate
  other : ∀ z, (mate z).1 ≠ z.1

namespace Network
variable (G : Network V)

def dst (v : V) (i : Fin 3) := (G.mate (v,i)).1

def Simple := ∀ v, Function.Injective (G.dst v)
def Adj (v u : V) := ∃ i, G.dst v i = u

theorem ir (v : V) : ¬ G.Adj v v := by
  rintro ⟨i,h⟩
  exact G.other (v,i) h

theorem sym (u v : V) (a : G.Adj u v) : G.Adj v u := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨(G.mate (u,i)).2,congrArg Prod.fst (G.back (u,i))⟩

def TriangleFree := ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj w u

def mates : Port V ≃ Port V := ⟨G.mate,G.mate,G.back,G.back⟩

noncomputable section
variable [Fintype V]

theorem three (simple : G.Simple) (v : V) :
    Fintype.card {u // G.Adj v u} = 3 := by
  let e : Fin 3 ≃ {u // G.Adj v u} := Equiv.ofBijective
    (fun i => ⟨G.dst v i, i, rfl⟩)
    ⟨fun _ _ h => simple v (congrArg Subtype.val h),by rintro ⟨_,i,rfl⟩;exact ⟨i,rfl⟩⟩
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

def score (d : V → V → ℝ) : ℝ := (∑ v, ∑ i, d v (G.dst v i))/2
def value (c : V → Bool) : ℝ := G.score (cut c)

theorem reverse (f : Port V → ℝ) :
    (∑ v, ∑ i, f (G.mate (v,i))) = ∑ v, ∑ i, f (v,i) := by
  have h := G.mates.sum_comp f
  simp only [Fintype.sum_prod_type] at h
  exact h

theorem value_exists : ∃ c, ∀ a, G.value a ≤ G.value c := by
  obtain ⟨c,_,h⟩ := exists_max_image univ G.value univ_nonempty
  exact ⟨c,fun a => h a (mem_univ _)⟩

def best := G.value_exists.choose
def maxCut := G.value G.best

theorem cut_le (c : V → Bool) : G.value c ≤ G.maxCut := G.value_exists.choose_spec c

def geometric (C : (V → V → ℝ) → Prop) : ℝ := sSup (G.score '' {d | C d})
def kappa := G.geometric CAT
def kappaP := G.geometric Valid

theorem sandwiched (C : (V → V → ℝ) → Prop) (base : ∀ c, C (cut c))
    (admissible : ∀ d, C d → Valid d) {b : ℝ} (lo : b ≤ G.maxCut)
    (high : ∀ d, Valid d → G.score d ≤ b) :
    G.geometric C = b := by
  have mem : G.maxCut ∈ G.score '' {d | C d} := ⟨_,base G.best,rfl⟩
  have up : ∀ x ∈ G.score '' {d | C d}, x ≤ b := by
    rintro _ ⟨d,h,rfl⟩
    exact high d (admissible d h)
  exact le_antisymm (csSup_le ⟨_,mem⟩ up) (lo.trans (le_csSup ⟨_,up⟩ mem))

end
end Network

end TensorFrontier.Cubic
