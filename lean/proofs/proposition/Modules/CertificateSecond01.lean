import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond01Segment1 :
    ∀ x ∈ Icc ((7987 / 10000) : ℝ) (37987 / 20000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 17 ⟨(7987 / 10000), (37987 / 20000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 17 ⟨(7987 / 10000), (37987 / 20000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond01Segment2 :
    ∀ x ∈ Icc ((37987 / 20000) : ℝ) (173961 / 80000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 0 ⟨(37987 / 20000), (173961 / 80000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 0 ⟨(37987 / 20000), (173961 / 80000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond01Segment3 :
    ∀ x ∈ Icc ((173961 / 80000) : ℝ) (73987 / 32000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 1 ⟨(173961 / 80000), (73987 / 32000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 1 ⟨(173961 / 80000), (73987 / 32000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond01Segment4 :
    ∀ x ∈ Icc ((73987 / 32000) : ℝ) (761883 / 320000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 2 ⟨(73987 / 32000), (761883 / 320000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 2 ⟨(73987 / 32000), (761883 / 320000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond01Segment5 :
    ∀ x ∈ Icc ((761883 / 320000) : ℝ) (1545779 / 640000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 2 ⟨(761883 / 320000), (1545779 / 640000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 2 ⟨(761883 / 320000), (1545779 / 640000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond01 :
    ∀ x ∈ Icc ((7987 / 10000) : ℝ) (1545779 / 640000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond01Segment1 certificateSecond01Segment2) (intervalPredicateJoin certificateSecond01Segment3 (intervalPredicateJoin certificateSecond01Segment4 certificateSecond01Segment5)))

end PolynomialSublevel
