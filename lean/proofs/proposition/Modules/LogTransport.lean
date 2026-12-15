import ExpansiveDistance

open Set MeasureTheory

namespace PolynomialSublevel

theorem log_integral_of_expansion (φ : ℝ → ℝ) {t c l r : ℝ} (hlr : l ≤ r)
    (hmono : Monotone φ) (hdist : ∀ s, |s - c| ≤ |φ s - t|) :
    IntervalIntegrable (fun s => Real.log (φ s - t)) volume l r ∧
      (∫ s in l..r, Real.log (s - c)) ≤ ∫ s in l..r, Real.log (φ s - t) := by
  have hlogIntegral : IntervalIntegrable (fun s => Real.log (s - c)) volume l r := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := l - c) (b := r - c)).comp_sub_right c
  let μ := (volume : Measure ℝ).restrict (Ioc l r)
  let g (s : ℝ) := Real.log (s - c)
  let f (s : ℝ) := Real.log (φ s - t)
  let D := |φ l - t| + |φ r - t| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hmem : ∀ᵐ s ∂μ, s ∈ Ioc l r := ae_restrict_mem measurableSet_Ioc
  have hne : ∀ᵐ s ∂μ, s ≠ c := by
    rw [ae_iff]
    simp only [not_ne_iff, ofPred_eq_eq_singleton]
    exact measure_singleton c
  have hcompare : ∀ᵐ s ∂μ, g s ≤ f s ∧ f s ≤ Real.log D := by
    filter_upwards [hmem, hne] with s hs hsc
    have hleft := hmono hs.1.le
    have hright := hmono hs.2
    have hdist' := hdist s
    have hpos : 0 < |s - c| := abs_pos.mpr (sub_ne_zero.mpr hsc)
    have hp : 0 < |φ s - t| := hpos.trans_le hdist'
    have hDbound : |φ s - t| ≤ D := by
      rw [abs_le]
      dsimp [D]
      constructor <;> linarith [neg_abs_le (φ l - t), le_abs_self (φ r - t),
        abs_nonneg (φ l - t), abs_nonneg (φ r - t)]
    dsimp [f, g]
    rw [← Real.log_abs (s - c), ← Real.log_abs (φ s - t)]
    exact ⟨Real.log_le_log hpos hdist', Real.log_le_log hp hDbound⟩
  have hg : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).1 hlogIntegral
  have hf : Integrable f μ := by
    have hfinite : IsFiniteMeasure μ :=
      ⟨by simp [μ, Real.volume_Ioc]⟩
    refine Integrable.mono' (g := fun s => |g s| + |Real.log D|)
      (hg.abs.add (integrable_const _)) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      exact Real.measurable_log.comp (hmono.measurable.sub_const t)
    · filter_upwards [hcompare] with s hs
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le (g s), le_abs_self (Real.log D),
        abs_nonneg (g s), abs_nonneg (Real.log D)]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).2 hf, ?_⟩
  rw [intervalIntegral.integral_of_le hlr, intervalIntegral.integral_of_le hlr]
  exact integral_mono_ae hg hf (hcompare.mono fun _ h => h.1)

end PolynomialSublevel
