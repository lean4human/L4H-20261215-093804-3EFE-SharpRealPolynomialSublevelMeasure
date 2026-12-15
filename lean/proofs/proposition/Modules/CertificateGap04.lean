import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap04Segment1 :
    ∀ x ∈ Icc ((485733 / 12800000) : ℝ) (64819 / 1600000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(485733 / 12800000), (64819 / 1600000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(485733 / 12800000), (64819 / 1600000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap04Segment2 :
    ∀ x ∈ Icc ((64819 / 1600000) : ℝ) (551371 / 12800000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(64819 / 1600000), (551371 / 12800000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(64819 / 1600000), (551371 / 12800000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap04Segment3 :
    ∀ x ∈ Icc ((551371 / 12800000) : ℝ) (58419 / 1280000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(551371 / 12800000), (58419 / 1280000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(551371 / 12800000), (58419 / 1280000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap04Segment4 :
    ∀ x ∈ Icc ((58419 / 1280000) : ℝ) (617009 / 12800000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(58419 / 1280000), (617009 / 12800000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(58419 / 1280000), (617009 / 12800000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap04Segment5 :
    ∀ x ∈ Icc ((617009 / 12800000) : ℝ) (162457 / 3200000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 3 ⟨(617009 / 12800000), (162457 / 3200000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 3 ⟨(617009 / 12800000), (162457 / 3200000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap04 :
    ∀ x ∈ Icc ((485733 / 12800000) : ℝ) (162457 / 3200000), 0 < logProductGap x := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateGap04Segment1 certificateGap04Segment2) (intervalPredicateJoin certificateGap04Segment3 (intervalPredicateJoin certificateGap04Segment4 certificateGap04Segment5)))

end PolynomialSublevel
