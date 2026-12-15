import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond14Segment1 :
    ∀ x ∈ Icc ((805909 / 320000) : ℝ) (413961 / 160000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(805909 / 320000), (413961 / 160000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(805909 / 320000), (413961 / 160000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond14Segment2 :
    ∀ x ∈ Icc ((413961 / 160000) : ℝ) (217987 / 80000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 2 ⟨(413961 / 160000), (217987 / 80000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 2 ⟨(413961 / 160000), (217987 / 80000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond14Segment3 :
    ∀ x ∈ Icc ((217987 / 80000) : ℝ) 3, 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 0 ⟨(217987 / 80000), 3⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 0 ⟨(217987 / 80000), 3⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond14 :
    ∀ x ∈ Icc ((805909 / 320000) : ℝ) 3, 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin certificateSecond14Segment1 (intervalPredicateJoin certificateSecond14Segment2 certificateSecond14Segment3))

end PolynomialSublevel
