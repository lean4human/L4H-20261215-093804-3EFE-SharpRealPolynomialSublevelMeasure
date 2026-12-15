import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap05Segment1 :
    ∀ x ∈ Icc ((162457 / 3200000) : ℝ) (357733 / 6400000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(162457 / 3200000), (357733 / 6400000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(162457 / 3200000), (357733 / 6400000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap05Segment2 :
    ∀ x ∈ Icc ((357733 / 6400000) : ℝ) (48819 / 800000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(357733 / 6400000), (48819 / 800000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(357733 / 6400000), (48819 / 800000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap05Segment3 :
    ∀ x ∈ Icc ((48819 / 800000) : ℝ) (423371 / 6400000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(48819 / 800000), (423371 / 6400000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(48819 / 800000), (423371 / 6400000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap05Segment4 :
    ∀ x ∈ Icc ((423371 / 6400000) : ℝ) (45619 / 640000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(423371 / 6400000), (45619 / 640000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(423371 / 6400000), (45619 / 640000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap05Segment5 :
    ∀ x ∈ Icc ((45619 / 640000) : ℝ) (130457 / 1600000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(45619 / 640000), (130457 / 1600000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(45619 / 640000), (130457 / 1600000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap05 :
    ∀ x ∈ Icc ((162457 / 3200000) : ℝ) (130457 / 1600000), 0 < logProductGap x := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateGap05Segment1 certificateGap05Segment2) (intervalPredicateJoin certificateGap05Segment3 (intervalPredicateJoin certificateGap05Segment4 certificateGap05Segment5)))

end PolynomialSublevel
