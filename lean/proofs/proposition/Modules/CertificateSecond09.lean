import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond09Segment1 :
    ∀ x ∈ Icc ((202592507 / 81920000) : ℝ) (405207027 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(202592507 / 81920000), (405207027 / 163840000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(202592507 / 81920000), (405207027 / 163840000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond09Segment2 :
    ∀ x ∈ Icc ((405207027 / 163840000) : ℝ) (5065363 / 2048000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(405207027 / 163840000), (5065363 / 2048000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(405207027 / 163840000), (5065363 / 2048000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond09Segment3 :
    ∀ x ∈ Icc ((5065363 / 2048000) : ℝ) (405251053 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(5065363 / 2048000), (405251053 / 163840000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(5065363 / 2048000), (405251053 / 163840000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond09Segment4 :
    ∀ x ∈ Icc ((405251053 / 163840000) : ℝ) (202636533 / 81920000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(405251053 / 163840000), (202636533 / 81920000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(405251053 / 163840000), (202636533 / 81920000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond09Segment5 :
    ∀ x ∈ Icc ((202636533 / 81920000) : ℝ) (405295079 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(202636533 / 81920000), (405295079 / 163840000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(202636533 / 81920000), (405295079 / 163840000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond09 :
    ∀ x ∈ Icc ((202592507 / 81920000) : ℝ) (405295079 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond09Segment1 certificateSecond09Segment2) (intervalPredicateJoin certificateSecond09Segment3 (intervalPredicateJoin certificateSecond09Segment4 certificateSecond09Segment5)))

end PolynomialSublevel
