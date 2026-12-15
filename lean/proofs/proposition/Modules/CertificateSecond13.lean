import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond13Segment1 :
    ∀ x ∈ Icc ((25414867 / 10240000) : ℝ) (317961 / 128000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(25414867 / 10240000), (317961 / 128000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(25414867 / 10240000), (317961 / 128000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond13Segment2 :
    ∀ x ∈ Icc ((317961 / 128000) : ℝ) (12740453 / 5120000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(317961 / 128000), (12740453 / 5120000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(317961 / 128000), (12740453 / 5120000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond13Segment3 :
    ∀ x ∈ Icc ((12740453 / 5120000) : ℝ) (6381233 / 2560000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 3 ⟨(12740453 / 5120000), (6381233 / 2560000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 3 ⟨(12740453 / 5120000), (6381233 / 2560000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond13Segment4 :
    ∀ x ∈ Icc ((6381233 / 2560000) : ℝ) (3201623 / 1280000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(6381233 / 2560000), (3201623 / 1280000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(6381233 / 2560000), (3201623 / 1280000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond13Segment5 :
    ∀ x ∈ Icc ((3201623 / 1280000) : ℝ) (805909 / 320000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(3201623 / 1280000), (805909 / 320000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(3201623 / 1280000), (805909 / 320000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond13 :
    ∀ x ∈ Icc ((25414867 / 10240000) : ℝ) (805909 / 320000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond13Segment1 certificateSecond13Segment2) (intervalPredicateJoin certificateSecond13Segment3 (intervalPredicateJoin certificateSecond13Segment4 certificateSecond13Segment5)))

end PolynomialSublevel
