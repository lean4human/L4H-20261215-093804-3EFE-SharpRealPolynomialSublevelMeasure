import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond05Segment1 :
    ∀ x ∈ Icc ((50587591 / 20480000) : ℝ) (202372377 / 81920000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(50587591 / 20480000), (202372377 / 81920000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(50587591 / 20480000), (202372377 / 81920000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond05Segment2 :
    ∀ x ∈ Icc ((202372377 / 81920000) : ℝ) (20239439 / 8192000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(202372377 / 81920000), (20239439 / 8192000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(202372377 / 81920000), (20239439 / 8192000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond05Segment3 :
    ∀ x ∈ Icc ((20239439 / 8192000) : ℝ) (404810793 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(20239439 / 8192000), (404810793 / 163840000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(20239439 / 8192000), (404810793 / 163840000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond05Segment4 :
    ∀ x ∈ Icc ((404810793 / 163840000) : ℝ) (202416403 / 81920000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(404810793 / 163840000), (202416403 / 81920000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(404810793 / 163840000), (202416403 / 81920000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond05Segment5 :
    ∀ x ∈ Icc ((202416403 / 81920000) : ℝ) (404854819 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(202416403 / 81920000), (404854819 / 163840000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(202416403 / 81920000), (404854819 / 163840000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond05 :
    ∀ x ∈ Icc ((50587591 / 20480000) : ℝ) (404854819 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond05Segment1 certificateSecond05Segment2) (intervalPredicateJoin certificateSecond05Segment3 (intervalPredicateJoin certificateSecond05Segment4 certificateSecond05Segment5)))

end PolynomialSublevel
