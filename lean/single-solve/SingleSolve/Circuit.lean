import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Ring.Hom.Defs

namespace SingleSolve
variable {R K : Type} [CommRing R] [Field K]

inductive Run (S : Set K) : ℕ → Set K → Prop
  | nil : Run S 0 S
  | add {m T x y} : Run S m T → x ∈ T → y ∈ T → Run S (m+1) (insert (x+y) T)
  | sub {m T x y} : Run S m T → x ∈ T → y ∈ T → Run S (m+1) (insert (x-y) T)
  | mul {m T x y} : Run S m T → x ∈ T → y ∈ T → Run S (m+1) (insert (x*y) T)
  | div {m T x y} : Run S m T → x ∈ T → y ∈ T → y ≠ 0 → Run S (m+1) (insert (x/y) T)

inductive Free (S : Set R) : ℕ → Set R → Prop
  | nil : Free S 0 S
  | add {m T x y} : Free S m T → x ∈ T → y ∈ T → Free S m (insert (x+y) T)
  | sub {m T x y} : Free S m T → x ∈ T → y ∈ T → Free S m (insert (x-y) T)
  | mul {m T x y} : Free S m T → x ∈ T → y ∈ T → Free S (m+1) (insert (x*y) T)
  | pad {m T} : Free S m T → Free S (m+1) T

def Represents (f : R →+* K) (B : Set R) (v : K) :=
  ∃ p ∈ B, ∃ q ∈ B, f q ≠ 0 ∧ f p = v*f q

theorem extend_rep {f : R →+* K} {B C : Set R} {T : Set K} {v : K}
    (h : ∀ x ∈ T, Represents f B x) (sub : B ⊆ C) (hv : Represents f C v) :
    ∀ x ∈ insert v T, Represents f C x := by
  rintro x (rfl|hx)
  · exact hv
  obtain ⟨p,hp,q,hq,hn,e⟩ := h x hx
  exact ⟨p, sub hp,q,sub hq,hn,e⟩

theorem clear_run (f : R →+* K) {S : Set R} (one : 1 ∈ S) {m : ℕ} {T : Set K}
    (run : Run (f '' S) m T) :
    ∃ B, Free S (3*m) B ∧ ∀ x ∈ T, Represents f B x := by
  induction run with
  | nil =>
    refine ⟨S,.nil,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,hp,1,one,by simp,by simp⟩
  | add _ hx hy ih =>
    obtain ⟨B,r,h⟩ := ih
    obtain ⟨a,ha,b,hb,nb,ea⟩ := h _ hx
    obtain ⟨c,hc,d,hd,nd,ec⟩ := h _ hy
    rw [Nat.mul_succ]
    refine ⟨_,(((r.mul ha hd).mul (Set.mem_insert_of_mem _ hc) (Set.mem_insert_of_mem _ hb)).mul
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hb)) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hd))).add (x := a*d) (y := c*b)
          (by exact .inr (.inr (.inl (rfl : a*d=a*d)))) (by exact .inr (.inl (rfl : c*b=c*b))),
        extend_rep h (fun _ g => .inr (.inr (.inr (.inr g))))
          ⟨_,Set.mem_insert _ _,b*d,.inr (.inl rfl),by rw [map_mul]; exact mul_ne_zero nb nd,by
            simp only [map_add,map_mul,ea,ec]; ring⟩⟩
  | sub _ hx hy ih =>
    obtain ⟨B,r,h⟩ := ih
    obtain ⟨a,ha,b,hb,nb,ea⟩ := h _ hx
    obtain ⟨c,hc,d,hd,nd,ec⟩ := h _ hy
    rw [Nat.mul_succ]
    refine ⟨_,(((r.mul ha hd).mul (Set.mem_insert_of_mem _ hc) (Set.mem_insert_of_mem _ hb)).mul
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hb)) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hd))).sub (x := a*d) (y := c*b)
          (by exact .inr (.inr (.inl (rfl : a*d=a*d)))) (by exact .inr (.inl (rfl : c*b=c*b))),
        extend_rep h (fun _ g => .inr (.inr (.inr (.inr g))))
          ⟨_,Set.mem_insert _ _,b*d,.inr (.inl rfl),by rw [map_mul]; exact mul_ne_zero nb nd,by
            simp only [map_sub,map_mul,ea,ec]; ring⟩⟩
  | mul _ hx hy ih =>
    obtain ⟨B,r,h⟩ := ih
    obtain ⟨a,ha,b,hb,nb,ea⟩ := h _ hx
    obtain ⟨c,hc,d,hd,nd,ec⟩ := h _ hy
    rw [Nat.mul_succ]
    refine ⟨_,((r.mul ha hc).mul (Set.mem_insert_of_mem _ hb) (Set.mem_insert_of_mem _ hd)).pad,
        extend_rep h (fun _ g => .inr (.inr g))
          ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert _ _),_,Set.mem_insert _ _,by rw [map_mul]; exact mul_ne_zero nb nd,by
            simp only [map_mul,ea,ec]; ring⟩⟩
  | div _ hx hy _ ih =>
    obtain ⟨B,r,h⟩ := ih
    obtain ⟨a,ha,b,hb,nb,ea⟩ := h _ hx
    obtain ⟨c,hc,d,hd,nd,ec⟩ := h _ hy
    rw [Nat.mul_succ]
    refine ⟨_,((r.mul ha hd).mul (Set.mem_insert_of_mem _ hb) (Set.mem_insert_of_mem _ hc)).pad,
        extend_rep h (fun _ g => .inr (.inr g))
          ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert _ _),_,Set.mem_insert _ _,by rw [map_mul,ec]; exact mul_ne_zero nb (mul_ne_zero (by assumption) nd),by
            simp only [map_mul,ea,ec]; field_simp⟩⟩
end SingleSolve
