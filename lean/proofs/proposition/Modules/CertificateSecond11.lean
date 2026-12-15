import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond11Segment1 :
    ∀ x ∈ Icc ((40544917 / 16384000) : ℝ) (101373299 / 40960000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(40544917 / 16384000), (101373299 / 40960000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(40544917 / 16384000), (101373299 / 40960000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond11Segment2 :
    ∀ x ∈ Icc ((101373299 / 40960000) : ℝ) (202768611 / 81920000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(101373299 / 40960000), (202768611 / 81920000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(101373299 / 40960000), (202768611 / 81920000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond11Segment3 :
    ∀ x ∈ Icc ((202768611 / 81920000) : ℝ) (6337207 / 2560000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(202768611 / 81920000), (6337207 / 2560000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(202768611 / 81920000), (6337207 / 2560000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond11Segment4 :
    ∀ x ∈ Icc ((6337207 / 2560000) : ℝ) (4056693 / 1638400), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(6337207 / 2560000), (4056693 / 1638400)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(6337207 / 2560000), (4056693 / 1638400)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond11Segment5 :
    ∀ x ∈ Icc ((4056693 / 1638400) : ℝ) (50719669 / 20480000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(4056693 / 1638400), (50719669 / 20480000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(4056693 / 1638400), (50719669 / 20480000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond11 :
    ∀ x ∈ Icc ((40544917 / 16384000) : ℝ) (50719669 / 20480000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond11Segment1 certificateSecond11Segment2) (intervalPredicateJoin certificateSecond11Segment3 (intervalPredicateJoin certificateSecond11Segment4 certificateSecond11Segment5)))

end PolynomialSublevel
