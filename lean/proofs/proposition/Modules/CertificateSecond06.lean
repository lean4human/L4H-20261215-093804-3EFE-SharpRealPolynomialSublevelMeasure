import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond06Segment1 :
    ∀ x ∈ Icc ((404854819 / 163840000) : ℝ) (12652401 / 5120000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(404854819 / 163840000), (12652401 / 5120000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(404854819 / 163840000), (12652401 / 5120000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond06Segment2 :
    ∀ x ∈ Icc ((12652401 / 5120000) : ℝ) (80979769 / 32768000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(12652401 / 5120000), (80979769 / 32768000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(12652401 / 5120000), (80979769 / 32768000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond06Segment3 :
    ∀ x ∈ Icc ((80979769 / 32768000) : ℝ) (202460429 / 81920000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(80979769 / 32768000), (202460429 / 81920000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(80979769 / 32768000), (202460429 / 81920000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond06Segment4 :
    ∀ x ∈ Icc ((202460429 / 81920000) : ℝ) (404942871 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(202460429 / 81920000), (404942871 / 163840000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(202460429 / 81920000), (404942871 / 163840000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond06Segment5 :
    ∀ x ∈ Icc ((404942871 / 163840000) : ℝ) (101241221 / 40960000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(404942871 / 163840000), (101241221 / 40960000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(404942871 / 163840000), (101241221 / 40960000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond06 :
    ∀ x ∈ Icc ((404854819 / 163840000) : ℝ) (101241221 / 40960000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond06Segment1 certificateSecond06Segment2) (intervalPredicateJoin certificateSecond06Segment3 (intervalPredicateJoin certificateSecond06Segment4 certificateSecond06Segment5)))

end PolynomialSublevel
