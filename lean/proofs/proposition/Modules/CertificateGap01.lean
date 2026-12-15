import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap01Segment1 :
    ∀ x ∈ Icc ((1 / 50) : ℝ) (1056819 / 51200000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(1 / 50), (1056819 / 51200000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(1 / 50), (1056819 / 51200000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap01Segment2 :
    ∀ x ∈ Icc ((1056819 / 51200000) : ℝ) (544819 / 25600000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(1056819 / 51200000), (544819 / 25600000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(1056819 / 51200000), (544819 / 25600000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap01Segment3 :
    ∀ x ∈ Icc ((544819 / 25600000) : ℝ) (1122457 / 51200000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(544819 / 25600000), (1122457 / 51200000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(544819 / 25600000), (1122457 / 51200000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap01Segment4 :
    ∀ x ∈ Icc ((1122457 / 51200000) : ℝ) (288819 / 12800000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(1122457 / 51200000), (288819 / 12800000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(1122457 / 51200000), (288819 / 12800000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap01Segment5 :
    ∀ x ∈ Icc ((288819 / 12800000) : ℝ) (237619 / 10240000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(288819 / 12800000), (237619 / 10240000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(288819 / 12800000), (237619 / 10240000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap01 :
    ∀ x ∈ Icc ((1 / 50) : ℝ) (237619 / 10240000), 0 < logProductGap x := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateGap01Segment1 certificateGap01Segment2) (intervalPredicateJoin certificateGap01Segment3 (intervalPredicateJoin certificateGap01Segment4 certificateGap01Segment5)))

end PolynomialSublevel
