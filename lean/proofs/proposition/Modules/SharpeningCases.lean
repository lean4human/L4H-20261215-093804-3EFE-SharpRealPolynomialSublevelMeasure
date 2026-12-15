import SharpReduction

open Set MeasureTheory Polynomial
open scoped ENNReal

namespace PolynomialSublevel

noncomputable def logPrimitive (x : ℝ) := x - x * Real.log x

private theorem log_interval_ineq {p q a z : ℝ}
    (hx : q - 1 ≤ z) (hy : z ≤ q + 1)
    (ha : 0 < q - 1) (hb : q + 1 < a)
    (hw : 0 ≤ p)
    (h₁ : 0 < Real.log (q - 1) + p * Real.log (a - (q - 1)))
    (h₂ : 0 < Real.log (q + 1) + p * Real.log (a - (q + 1))) :
    0 < Real.log z + p * Real.log (a - z) := by
  let u : ℝ := (q + 1 - z) / 2
  let v : ℝ := (z - (q - 1)) / 2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : u + v = 1 := by dsimp [u, v]; ring
  have hlog := strictConcaveOn_log_Ioi.concaveOn
  have he : u • (q - 1) + v • (q + 1) = z := by
    change u * (q - 1) + v * (q + 1) = z
    dsimp [u, v]
    ring
  have he' : u • (a - (q - 1)) + v • (a - (q + 1)) = a - z := by
    change u * (a - (q - 1)) + v * (a - (q + 1)) = a - z
    dsimp [u, v]
    ring
  have hA := hlog.2 (show q - 1 ∈ Ioi 0 from ha)
    (show q + 1 ∈ Ioi 0 from by change 0 < q + 1; linarith) hu hv huv
  have hB := hlog.2 (show a - (q - 1) ∈ Ioi 0 from by change 0 < a - (q - 1); linarith)
    (show a - (q + 1) ∈ Ioi 0 from sub_pos.mpr hb) hu hv huv
  rw [he] at hA
  rw [he'] at hB
  simp only [smul_eq_mul] at hA hB
  have hpos : 0 < u * (Real.log (q - 1) + p * Real.log (a - (q - 1))) +
      v * (Real.log (q + 1) + p * Real.log (a - (q + 1))) := by
    rcases hu.eq_or_lt with hzero | hpositive
    · have hv' : v = 1 := by linarith
      simpa [← hzero, hv'] using h₂
    · exact add_pos_of_pos_of_nonneg (mul_pos hpositive h₁) (mul_nonneg hv h₂.le)
  have hwB := mul_le_mul_of_nonneg_left hB hw
  linarith only [hpos, hA, hwB, show
    u * (Real.log (q - 1) + p * Real.log (a - (q - 1))) +
      v * (Real.log (q + 1) + p * Real.log (a - (q + 1))) =
      (u * Real.log (q - 1) + v * Real.log (q + 1)) +
        p * (u * Real.log (a - (q - 1)) + v * Real.log (a - (q + 1))) by ring]

private theorem sqrt_two_bounds : (1.4142 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  constructor <;> by_contra! h <;> nlinarith

private theorem firstCertificate {p : ℝ} (hp : p < -Real.sqrt 2) (hcut : -p ≤ 1.7624)
    (hcase : -Real.log (-p - 1) * -Real.log (2 * Real.sqrt 2 - (-p + 1)) <
      Real.log (-p + 1) * Real.log (2 * Real.sqrt 2 - (-p - 1))) :
    SharpCertificate p := by
  let q := -p
  let a := 2 * Real.sqrt 2
  have hlo : (1.4142 : ℝ) < q := by linarith [sqrt_two_bounds.1]
  have hhi : q ≤ 1.7624 := hcut
  have ha : (2.8284 : ℝ) < a := by dsimp [a]; linarith [sqrt_two_bounds.1]
  have hb : a < 2.8286 := by dsimp [a]; linarith [sqrt_two_bounds.2]
  have hL : 0 < Real.log (a - (q - 1)) := Real.log_pos (by linarith)
  have hR : 0 < -Real.log (a - (q + 1)) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hQ : 0 < -Real.log (q - 1) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hsep : -Real.log (q - 1) / Real.log (a - (q - 1)) <
      Real.log (q + 1) / -Real.log (a - (q + 1)) := (div_lt_div_iff₀ hL hR).2 hcase
  obtain ⟨w, hlow, hhigh⟩ := exists_between hsep
  have hw : 0 ≤ w := (div_pos hQ hL).le.trans hlow.le
  have hleft : 0 < Real.log (q - 1) + w * Real.log (a - (q - 1)) := by
    have h := (div_lt_iff₀ hL).1 hlow
    linarith
  have hright : 0 < Real.log (q + 1) + w * Real.log (a - (q + 1)) := by
    have h := (lt_div_iff₀ hR).1 hhigh
    linarith
  refine ⟨-1, -1, w, 0, 0, le_rfl, by linarith, le_rfl, by linarith,
    hw, le_rfl, le_rfl, fun _ => by linarith, ?_⟩
  intro t ht
  have hl : q - 1 ≤ t - p := by linarith [ht.1]
  have hr : t - p ≤ q + 1 := by linarith [ht.2]
  have hres := log_interval_ineq hl hr (by linarith) (by linarith) hw hleft hright
  have hneg : Real.log (p - t) = Real.log (t - p) := by
    rw [show p - t = -(t - p) by ring, Real.log_neg_eq_log]
  rw [hneg]
  simpa only [a, sub_sub_eq_add_sub, zero_mul, add_zero, add_comm p] using hres

private theorem integral_eq_primitive (p l a t : ℝ) :
    (∫ x in (p + l)..(p + a), Real.log (x - t)) =
      -(logPrimitive (a - (t - p)) - logPrimitive (l - (t - p))) := by
  rw [intervalIntegral.integral_comp_sub_right, integral_log]
  dsimp [logPrimitive]
  have h₁ : p + a - t = a - (t - p) := by ring
  have h₂ : p + l - t = l - (t - p) := by ring
  rw [h₁, h₂]
  ring


def FirstEstimate : Prop :=
  ∀ q : ℝ, Real.sqrt 2 < q → q ≤ 1.7624 →
    -Real.log (q - 1) * -Real.log (2 * Real.sqrt 2 - (q + 1)) <
      Real.log (q + 1) * Real.log (2 * Real.sqrt 2 - (q - 1))

def SecondEstimate : Prop :=
  ∀ t ∈ Icc (0.7987 : ℝ) 3,
    0 < Real.log t - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - t) - logPrimitive (2.268742 - t))

def ThirdEstimate : Prop :=
  ∀ t ∈ Icc (0.7624 : ℝ) 2.7987,
    0 < Real.log t + 0.155 * Real.log (2 * Real.sqrt 2 - t) -
      0.192829 * (logPrimitive (2 * Real.sqrt 2 - t) - logPrimitive (1.63 - t)) -
      0.224 * (logPrimitive (2 * Real.sqrt 2 - t) - logPrimitive (1.919 - t))

theorem sharp_bound_of_estimates (h₁ : FirstEstimate) (h₂ : SecondEstimate)
    (h₃ : ThirdEstimate) :
    ((⨆ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
    (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
    volume {x : ℝ | |f.1.eval x| < 1}) = ENNReal.ofReal (2 * Real.sqrt 2)) := by
  apply sharp_bound_of_certificate
  intro p hp
  have hpmin := hp.1
  have hpmax := hp.2
  have hs := sqrt_two_bounds.1
  by_cases hfirst : -p ≤ 1.7624
  · exact firstCertificate hpmax hfirst (h₁ (-p) (by linarith) hfirst)
  by_cases hsecond : 1.7987 ≤ -p
  · refine ⟨p + 2.268742, -1, 0, 0.7233, 0, by linarith, by linarith, le_rfl,
      by linarith, le_rfl, by norm_num, le_rfl, fun h => (lt_irrefl 0 h).elim, ?_⟩
    intro t ht
    have harg : t - p ∈ Icc (0.7987 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlog : Real.log (p - t) = Real.log (t - p) := by
      rw [show p - t = -(t - p) by ring, Real.log_neg_eq_log]
    rw [hlog, integral_eq_primitive]
    simpa only [zero_mul, add_zero, mul_neg, sub_eq_add_neg] using h₂ (t - p) harg
  · refine ⟨p + 1.63, p + 1.919, 0.155, 0.192829, 0.224, by linarith, by linarith,
      by linarith, by linarith, by norm_num, by norm_num, by norm_num,
      fun _ => by linarith, ?_⟩
    intro t ht
    have harg : t - p ∈ Icc (0.7624 : ℝ) 2.7987 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlog : Real.log (p - t) = Real.log (t - p) := by
      rw [show p - t = -(t - p) by ring, Real.log_neg_eq_log]
    rw [hlog, integral_eq_primitive, integral_eq_primitive]
    have hlog' : p + 2 * Real.sqrt 2 - t = 2 * Real.sqrt 2 - (t - p) := by ring
    rw [hlog']
    simpa only [mul_neg, sub_eq_add_neg] using h₃ (t - p) harg

end PolynomialSublevel
