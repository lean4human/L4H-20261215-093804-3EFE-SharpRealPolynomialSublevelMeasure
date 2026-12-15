import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond02Segment1 :
    ∀ x ∈ Icc ((1545779 / 640000) : ℝ) (97987 / 40000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 5 ⟨(1545779 / 640000), (97987 / 40000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 5 ⟨(1545779 / 640000), (97987 / 40000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond02Segment2 :
    ∀ x ∈ Icc ((97987 / 40000) : ℝ) (6293181 / 2560000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 5 ⟨(97987 / 40000), (6293181 / 2560000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 5 ⟨(97987 / 40000), (6293181 / 2560000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond02Segment3 :
    ∀ x ∈ Icc ((6293181 / 2560000) : ℝ) (25194737 / 10240000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 3 ⟨(6293181 / 2560000), (25194737 / 10240000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 3 ⟨(6293181 / 2560000), (25194737 / 10240000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond02Segment4 :
    ∀ x ∈ Icc ((25194737 / 10240000) : ℝ) (100867 / 40960), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(25194737 / 10240000), (100867 / 40960)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(25194737 / 10240000), (100867 / 40960)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond02Segment5 :
    ∀ x ∈ Icc ((100867 / 40960) : ℝ) (25238763 / 10240000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(100867 / 40960), (25238763 / 10240000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(100867 / 40960), (25238763 / 10240000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond02 :
    ∀ x ∈ Icc ((1545779 / 640000) : ℝ) (25238763 / 10240000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond02Segment1 certificateSecond02Segment2) (intervalPredicateJoin certificateSecond02Segment3 (intervalPredicateJoin certificateSecond02Segment4 certificateSecond02Segment5)))

end PolynomialSublevel
