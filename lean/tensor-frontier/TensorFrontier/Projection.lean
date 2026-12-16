import TensorFrontier.Comparison

/-!
# The four point Cauchy–Schwarz inequality

A self-contained subdivision proof of the inequality of
Berg and Nikolaev. The elementary quadrilateral bound is refined
independently along either segment. An integer approximation removes
the squared-length error.
-/
noncomputable section
namespace TensorFrontier.CAT0
variable {X : Type*} [MetricSpace X]

private theorem divide (h : CAT0 X) (f : X → ℝ) (A B : ℝ)
    (law : ∀ x y, f x-f y ≤ A*dist x y^2 + B)
    (x y : X) {n : ℕ} (hn : 0 < n) :
    n*(f x - f y) ≤ A*dist x y^2 + (n:ℝ)^2*B := by
  let g := Classical.choice (h x y)
  let l := dist x y/(n:ℝ)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 ≤ l := div_nonneg dist_nonneg hp.le
  have e : n*l = dist x y := mul_div_cancel₀ _ hp.ne'
  have mem (i : ℕ) (hi : i ≤ n) : i*l ∈ Set.Icc 0 (dist x y) :=
    ⟨mul_nonneg (by positivity) hl, e ▸ by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hl⟩
  have point (i : ℕ) (hi : i ≤ n) :
      f x - f (g.pt (i*l)) ≤ i*(A*l^2 + B) := by
    induction i with
    | zero => simp [g.start]
    | succ i ih =>
      have H := law (g.pt (i*l)) (g.pt ((i.succ:ℝ)*l))
      rw [g.iso _ (mem i (by omega)) _ (mem _ hi),sq_abs] at H
      push_cast at H ⊢
      linarith only [H, ih (by omega)]
  have H := point n le_rfl
  rw [e,g.finish] at H
  calc
    _ ≤ n*(n*(A*l^2+B)) := mul_le_mul_of_nonneg_left H hp.le
    _ = A*(n*l)^2 + (n:ℝ)^2*B := by ring
    _ = _ := by rw [e]

private theorem optimize {u v z : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (b : ∀ n m : ℕ, 0 < n → 0 < m → (m:ℝ)*n*z ≤ m^2*u^2+n^2*v^2) :
    z ≤ 2*u*v := by
  by_contra! he
  have hp := sub_pos.mpr he
  obtain ⟨n,hn⟩ := exists_nat_gt (u^2/(z-2*u*v))
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let m := ⌊(n:ℝ)*v/u⌋₊+1
  have hm : 0 < m := Nat.succ_pos _
  have h1 : (m:ℝ)*u-(n:ℝ)*v ≤ u := by
    have h := (le_div_iff₀ hu).mp (Nat.floor_le (show 0 ≤ (n:ℝ)*v/u by positivity))
    unfold m
    push_cast
    linarith
  have h2 : 0 ≤ (m:ℝ)*u-(n:ℝ)*v := by
    have h := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one ((n:ℝ)*v/u))
    unfold m
    push_cast
    linarith
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h3 := (div_lt_iff₀ hp).mp hn
  linarith only [b n m (by exact_mod_cast hn') hm, pow_le_pow_left₀ h2 h1 2,h3,
    mul_le_mul_of_nonneg_right hm' (mul_pos hn' hp).le]

theorem cauchy (h : CAT0 X) (a b u v : X) (hab : 0 < dist a b) :
    dist a v^2 + dist b u^2 - dist a u^2 - dist b v^2 ≤ 2*dist a b*dist u v := by
  apply optimize hab dist_nonneg
  intro n m hn hm
  have first (x y : X) :
      (n:ℝ)*(dist b x^2 - dist a x^2) - n*(dist b y^2 - dist a y^2) ≤
        (n:ℝ)^2*dist x y^2 + dist a b^2 := by
    have step (c d : X) : (dist c y^2-dist c x^2) - (dist d y^2-dist d x^2) ≤
        1*dist c d^2 + dist x y^2 := by
      have w := h.quad c x y d (s := 1/2) (t := 1/2)
        (by constructor <;> norm_num) (by constructor <;> norm_num)
      rw [dist_comm x d,dist_comm y x,dist_comm y d] at w
      linarith
    have hh := divide h (fun i => dist i y^2-dist i x^2) 1 (dist x y^2) step a b hn
    linarith only [hh]
  have H := divide h (fun i => (n:ℝ)*(dist b i^2 - dist a i^2)) ((n:ℝ)^2)
    (dist a b^2) first u v hm
  linarith only [H]

end TensorFrontier.CAT0
