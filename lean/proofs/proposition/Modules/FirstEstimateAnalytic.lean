import CheckedEstimates

open Set

namespace PolynomialSublevel

open RationalInterval

noncomputable def logProduct (p x : ℝ) := Real.log (p + x) * Real.log (p - x)
noncomputable def logProductSlope (p x : ℝ) :=
  Real.log (p - x) / (p + x) - Real.log (p + x) / (p - x)
noncomputable def logProductCurvature (p x : ℝ) :=
  -Real.log (p - x) / (p + x)^2 - 2 / ((p + x) * (p - x)) -
    Real.log (p + x) / (p - x)^2

private theorem logProduct_deriv {p x : ℝ} (hplus : p + x ≠ 0) (hminus : p - x ≠ 0) :
    HasDerivAt (logProduct p) (logProductSlope p x) x := by
  have h₁ : HasDerivAt (fun y : ℝ => p + y) 1 x := (hasDerivAt_id x).const_add p
  have h₂ : HasDerivAt (fun y : ℝ => p - y) (-1) x := (hasDerivAt_id x).const_sub p
  have d₁ := (Real.hasDerivAt_log hplus).comp x h₁
  have d₂ := (Real.hasDerivAt_log hminus).comp x h₂
  convert d₁.mul d₂ using 1
  · rfl
  · dsimp [logProductSlope]
    ring

private theorem logProductSlope_deriv {p x : ℝ} (hplus : p + x ≠ 0) (hminus : p - x ≠ 0) :
    HasDerivAt (logProductSlope p) (logProductCurvature p x) x := by
  have h₁ : HasDerivAt (fun y : ℝ => p + y) 1 x := (hasDerivAt_id x).const_add p
  have h₂ : HasDerivAt (fun y : ℝ => p - y) (-1) x := (hasDerivAt_id x).const_sub p
  have d₁ := (Real.hasDerivAt_log hplus).comp x h₁
  have d₂ := (Real.hasDerivAt_log hminus).comp x h₂
  have d := (d₂.div h₁ hplus).sub (d₁.div h₂ hminus)
  convert d using 1
  · rfl
  · dsimp [logProductCurvature]
    field_simp
    ring

noncomputable def logProductGap (x : ℝ) :=
  logProduct (Real.sqrt 2 + 1) x - logProduct (Real.sqrt 2 - 1) x
noncomputable def logProductGapSlope (x : ℝ) :=
  logProductSlope (Real.sqrt 2 + 1) x - logProductSlope (Real.sqrt 2 - 1) x
noncomputable def logProductGapCurvature (x : ℝ) :=
  logProductCurvature (Real.sqrt 2 + 1) x - logProductCurvature (Real.sqrt 2 - 1) x

private theorem logProductGap_zero : logProductGap 0 = 0 := by
  have hs : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hp : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hlog := Real.log_mul (sub_pos.mpr hs).ne' (show Real.sqrt 2 + 1 ≠ 0 by linarith)
  rw [hp, Real.log_one] at hlog
  have hsym : Real.log (Real.sqrt 2 - 1) = -Real.log (Real.sqrt 2 + 1) := by linarith
  simp only [logProductGap, logProduct, add_zero, sub_zero, hsym]
  ring

theorem nearZero_logProductGap
    (hcurv : ∀ x ∈ Icc (0 : ℝ) 0.02, 0 < logProductGapCurvature x)
    {x : ℝ} (hx : 0 < x) (hx' : x ≤ 0.02) : 0 < logProductGap x := by
  have hS : (1.4 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hne (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 0.02) :
      Real.sqrt 2 + 1 + z ≠ 0 ∧ Real.sqrt 2 + 1 - z ≠ 0 ∧
      Real.sqrt 2 - 1 + z ≠ 0 ∧ Real.sqrt 2 - 1 - z ≠ 0 := by
    have ⟨h₁, h₂⟩ := hz
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hD (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 0.02) :
      HasDerivAt logProductGap (logProductGapSlope z) z := by
    obtain ⟨ha, hb, hc, hd⟩ := hne z hz
    exact (logProduct_deriv ha hb).sub (logProduct_deriv hc hd)
  have hDD (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 0.02) :
      HasDerivAt logProductGapSlope (logProductGapCurvature z) z := by
    obtain ⟨ha, hb, hc, hd⟩ := hne z hz
    exact (logProductSlope_deriv ha hb).sub (logProductSlope_deriv hc hd)
  have hmonoD : StrictMonoOn logProductGapSlope (Icc (0 : ℝ) 0.02) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun z hz => (hDD z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hDD z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => hcurv z (interior_subset hz))
  have hD0 : logProductGapSlope 0 = 0 := by
    simp [logProductGapSlope, logProductSlope]
  have hmono : StrictMonoOn logProductGap (Icc (0 : ℝ) 0.02) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun z hz => (hD z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hD z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz => hD0 ▸ hmonoD (by norm_num) (interior_subset hz) (by rw [interior_Icc] at hz; exact hz.1))
  exact logProductGap_zero ▸ hmono (by norm_num) ⟨hx.le, hx'⟩ hx

theorem first_of_gap (h : ∀ x : ℝ, 0 < x → x ≤ 0.34819 → 0 < logProductGap x) :
    FirstEstimate := by
  intro q hq₁ hq₂
  let x := q - Real.sqrt 2
  have hx : 0 < x := sub_pos.mpr hq₁
  have hs : (1.41421 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hupper : x ≤ 0.34819 := by dsimp [x]; linarith
  have hres := h x hx hupper
  have ha₁ : Real.sqrt 2 + 1 + x = q + 1 := by dsimp [x]; ring
  have ha₂ : Real.sqrt 2 + 1 - x = 2 * Real.sqrt 2 - (q - 1) := by dsimp [x]; ring
  have hb₁ : Real.sqrt 2 - 1 + x = q - 1 := by dsimp [x]; ring
  have hb₂ : Real.sqrt 2 - 1 - x = 2 * Real.sqrt 2 - (q + 1) := by dsimp [x]; ring
  simpa only [logProductGap, logProduct, ha₁, ha₂, hb₁, hb₂,
    sub_pos, neg_mul_neg] using hres

end PolynomialSublevel
