import Kirby333.Filling
import Kirby333.Pinching

/-! The two consequences of the geometric construction for repeated sums. -/
noncomputable section
namespace Kirby333
open Filter Topology

variable {D : Geometry} {N Y : Closed3} {k h : ℕ}

/-- A central punctured sphere with k marked summands. The orientation
of the central region here is chosen so its coordinates agree with those
on the punctured summands. The witness p lies in summand zero. -/
structure Display (D : Geometry) (N : Closed3) (k h : ℕ) where
  p : N.X
  W : Window N p
  core : Region k
  oriented : D.oriented core
  center : C(core.X,↥W.U)
  arm : Fin k → Arm
  ok : ∀ i, D.summand h (arm i)
  inc : ∀ i, C((arm i).T,N.X)
  inj : ∀ i, Function.Injective (inc i)
  seam : ∀ i, (inc i).comp (arm i).hole = W.inc.comp (center.comp (core.face i))
  marked : ∀ i, i.val = 0 → inc i (arm i).mark = p
  off : ∀ i, i.val ≠ 0 → Avoids (inc i) p

/-- Ordinary chart description of repeated sums, with each puncture
placed in a collar of a minimal splitting. -/
def DisplayFacts (D : Geometry) : Prop :=
  ∀ {Y : Closed3} (P : Powers Y) k, 2 ≤ k → Nonempty (Display D (P.term k) k (genus Y))

structure Inputs (D : Geometry) : Prop where
  handles : HandleFacts D.toModels
  collars : CollarFacts D.toAtlas
  sumCharts : SumCharts D.toCharts
  filling : FillingFacts D
  displays : DisplayFacts D

theorem construct (J : Inputs D) (d : Display D N (k+1) h) :
    ∃ M, DegreeOne M N ∧ genus M ≤ rank N + h := by
  obtain ⟨s,hs⟩ := generators (Pi N)
  apply close_chain J.collars J.filling d.W d.core d.center d.oriented hs
  apply assemble J.collars J.handles hs (Nat.succ_pos _)
  intro i
  rw [← d.seam i]
  exact block J.collars J.handles (pinching J.sumCharts) (d.ok i) d.p (d.inc i) (d.inj i) _
    (fun e => d.marked i e.2) (fun n => d.off i (fun eq => n ⟨trivial,eq⟩))

theorem upper (J : Inputs D) (P : Powers Y) (k : ℕ) (hk : 2 ≤ k) :
    ∃ M, DegreeOne M (P.term k) ∧ genus M ≤ rank (P.term k) + genus Y := by
  obtain ⟨d⟩ := J.displays P k hk
  cases k with
  | zero => omega
  | succ n => exact construct J d

theorem family (J : Inputs D) (S : Sums) (bz : BZ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ M N, DegreeOne M N ∧ genus M ≤ 2*k+3 ∧ genus N = 3*k := by
  obtain ⟨Y,hr,hg⟩ := bz
  obtain ⟨P⟩ := S.exist Y
  obtain ⟨M,f,b⟩ := upper J P k hk
  have pos : 0 < k := by omega
  replace b := b.trans (Nat.add_le_add_right (rank_bound S P k pos) (genus Y))
  rw [hr, hg, mul_comm k] at b
  exact ⟨M,P.term k,f,b,by rw [additive P genus S.add k pos,hg,mul_comm]⟩

theorem eleven_twelve (J : Inputs D) (S : Sums) (bz : BZ) :
    ∃ M N, DegreeOne M N ∧ genus M ≤ 11 ∧ genus N = 12 :=
  family J S bz 4 (by decide)

theorem negative (J : Inputs D) (S : Sums) (bz : BZ) : ¬ GenusMonotonicity := by
  obtain ⟨M,N,f,u,v⟩ := eleven_twelve J S bz
  intro mono
  have h := mono M N f
  omega

theorem unbounded (J : Inputs D) (S : Sums) (bz : BZ) (n : ℕ) :
    ∃ M N, DegreeOne M N ∧ genus M + n < genus N := by
  obtain ⟨M,N,f,u,v⟩ := family J S bz (n+4) (by omega)
  exact ⟨M,N,f,by omega⟩

theorem sandwich (J : Inputs D) (S : Sums) (L : LowerInputs) (P : Powers Y)
    (k : ℕ) (hk : 2 ≤ k) :
    k * rank Y ≤ least (P.term k) ∧ least (P.term k) ≤ k * rank Y + genus Y := by
  obtain ⟨M,f,u⟩ := upper J P k hk
  rw [← additive P rank (rank_add S L) k (by omega)]
  exact ⟨lower L _, (Nat.sInf_le (s := candidates (P.term k)) ⟨M,f,rfl⟩).trans u⟩

theorem stable (J : Inputs D) (S : Sums) (L : LowerInputs) (P : Powers Y) :
    Tendsto (fun k : ℕ => (least (P.term k) : ℝ) / k) atTop (𝓝 (rank Y : ℝ)) := by
  have bounds : ∀ᶠ k : ℕ in atTop, (rank Y : ℝ) ≤ (least (P.term k) : ℝ) / k ∧
      (least (P.term k) : ℝ) / k ≤ (rank Y : ℝ) + (genus Y : ℝ) / k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨lo,hi⟩ := sandwich J S L P k hk
    have pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    constructor
    · rw [le_div_iff₀ pos,mul_comm]
      exact_mod_cast lo
    · rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne',mul_comm]
      exact_mod_cast hi
  have lim : Tendsto (fun k : ℕ => (rank Y : ℝ) + (genus Y : ℝ) / k)
      atTop (𝓝 (rank Y : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (rank Y : ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (genus Y : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (bounds.mono fun _ a => a.1) (bounds.mono fun _ a => a.2)

end Kirby333
