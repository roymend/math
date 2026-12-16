import TensorFrontier.AngleWeights

/-!
# Sine comparison on concatenated arcs of total length below π

It suffices to check comparison inside the pieces and at each joint.
The proof is a three-term trigonometric identity with positive divisors.
-/
noncomputable section
open Real Set
namespace TensorFrontier.Angles

def Joint (a b x y z : ℝ) : Prop :=
  sin b * x + sin a * z ≤ sin (a+b) * y

theorem Joint.flip {a b x y z : ℝ} (h : Joint a b x y z) : Joint b a z y x := by
  unfold Joint at *
  rwa [add_comm b,add_comm (sin a * z)]

private theorem sine_cross (a b c : ℝ) :
    sin (a+b)*sin (b+c)-sin a*sin c = sin b*sin (a+b+c) := by
  simp only [sin_add,cos_add]
  linarith only [congrArg (fun u => sin a * sin c * u) (sin_sq_add_cos_sq b)]

theorem Joint.extend {a b c w x y z : ℝ} (hb : 0 < b) (hc : c ∈ Icc 0 π)
    (hab : a+b ∈ Icc 0 π) (hbp : b < π) (h : Joint a b w x y) (k : Joint b c x y z) :
    Joint (a+b) c w y z := by
  have sc := sin_nonneg_of_nonneg_of_le_pi hc.1 hc.2
  have sab := sin_nonneg_of_nonneg_of_le_pi hab.1 hab.2
  unfold Joint at *
  apply le_of_mul_le_mul_left _ (sin_pos_of_pos_of_lt_pi hb hbp)
  linarith only [mul_le_mul_of_nonneg_left h sc,mul_le_mul_of_nonneg_left k sab,
    congrArg (fun t => t*y) (sine_cross a b c)]

theorem Joint.interior {a b c w x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : a+b+c < π) (hab : 0 < a+b)
    (h : Joint a b w x y) (k : Joint (a+b) c w y z) :
    Joint a (b+c) w x z := by
  have sa := sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  have sp := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ a+b+c by linarith) hp.le
  unfold Joint at *
  rw [← add_assoc]
  apply le_of_mul_le_mul_left _ (sin_pos_of_pos_of_lt_pi hab (by linarith))
  linarith only [mul_le_mul_of_nonneg_left h sp,mul_le_mul_of_nonneg_left k sa,
    congrArg (fun t => t*w) (sine_cross a b c)]

theorem Joint.support {a b f g d : ℝ} (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π)
    (hf : f ≤ cos (d+a)) (hg : g ≤ cos (d-b)) : Joint a b f (cos d) g := by
  unfold Joint
  refine (add_le_add (mul_le_mul_of_nonneg_left hf (sin_nonneg_of_nonneg_of_le_pi hb.1 hb.2))
    (mul_le_mul_of_nonneg_left hg (sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2))).trans_eq ?_
  rw [cos_add,cos_sub,sin_add]
  ring

variable {D : Type*} {F : D → D → ℝ} {x y z : D} {a b : ℝ}

def Span (F : D → D → ℝ) (x y : D) (a : ℝ) : Prop :=
  ∀ t ∈ Icc 0 a, ∃ p, ∀ u, Joint t (a-t) (F u x) (F u p) (F u y)

theorem Span.flip (h : Span F x y a) : Span F y x a := by
  intro t ht
  obtain ⟨p,hp⟩ := h (a-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  exact ⟨p,fun u => by simpa using (hp u).flip⟩

theorem Span.append (h : Span F x y a) (k : Span F y z b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : a+b < π) (e : ∀ u, Joint a b (F u x) (F u y) (F u z)) :
    Span F x z (a+b) := by
  intro t ht
  obtain ⟨ht₀,ht₁⟩ := ht
  rcases lt_trichotomy t a with hta|rfl|hta
  · obtain ⟨p,q⟩ := h t ⟨ht₀,hta.le⟩
    refine ⟨p,fun u => ?_⟩
    have r := Joint.interior (c := b) ht₀ (sub_nonneg.mpr hta.le) hb (by linarith)
      (by linarith) (q u) (by simpa using e u)
    rwa [show a+b-t = a-t+b by ring]
  · exact ⟨y,fun u => by simpa using e u⟩
  · obtain ⟨p,q⟩ := k (t-a) ⟨by linarith,by linarith⟩
    refine ⟨p,fun u => ?_⟩
    have r := Joint.interior (c := a) (show 0 ≤ b-(t-a) by linarith) (by linarith)
      ha (by linarith) (by linarith) (q u).flip (by simpa using (e u).flip)
    convert r.flip using 1 <;> ring

end TensorFrontier.Angles
