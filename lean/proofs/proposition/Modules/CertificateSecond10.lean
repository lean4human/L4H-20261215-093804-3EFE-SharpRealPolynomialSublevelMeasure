import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond10Segment1 :
    ∀ x ∈ Icc ((405295079 / 163840000) : ℝ) (101329273 / 40960000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(405295079 / 163840000), (101329273 / 40960000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(405295079 / 163840000), (101329273 / 40960000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond10Segment2 :
    ∀ x ∈ Icc ((101329273 / 40960000) : ℝ) (81067821 / 32768000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(101329273 / 40960000), (81067821 / 32768000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(101329273 / 40960000), (81067821 / 32768000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond10Segment3 :
    ∀ x ∈ Icc ((81067821 / 32768000) : ℝ) (202680559 / 81920000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 3 ⟨(81067821 / 32768000), (202680559 / 81920000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 3 ⟨(81067821 / 32768000), (202680559 / 81920000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond10Segment4 :
    ∀ x ∈ Icc ((202680559 / 81920000) : ℝ) (50675643 / 20480000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(202680559 / 81920000), (50675643 / 20480000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(202680559 / 81920000), (50675643 / 20480000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond10Segment5 :
    ∀ x ∈ Icc ((50675643 / 20480000) : ℝ) (40544917 / 16384000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(50675643 / 20480000), (40544917 / 16384000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(50675643 / 20480000), (40544917 / 16384000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond10 :
    ∀ x ∈ Icc ((405295079 / 163840000) : ℝ) (40544917 / 16384000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond10Segment1 certificateSecond10Segment2) (intervalPredicateJoin certificateSecond10Segment3 (intervalPredicateJoin certificateSecond10Segment4 certificateSecond10Segment5)))

end PolynomialSublevel
