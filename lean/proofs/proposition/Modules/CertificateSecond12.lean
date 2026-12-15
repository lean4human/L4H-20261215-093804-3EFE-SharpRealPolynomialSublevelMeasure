import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond12Segment1 :
    ∀ x ∈ Icc ((50719669 / 20480000) : ℝ) (101461351 / 40960000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(50719669 / 20480000), (101461351 / 40960000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(50719669 / 20480000), (101461351 / 40960000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond12Segment2 :
    ∀ x ∈ Icc ((101461351 / 40960000) : ℝ) (25370841 / 10240000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(101461351 / 40960000), (25370841 / 10240000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(101461351 / 40960000), (25370841 / 10240000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond12Segment3 :
    ∀ x ∈ Icc ((25370841 / 10240000) : ℝ) (10152739 / 4096000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(25370841 / 10240000), (10152739 / 4096000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(25370841 / 10240000), (10152739 / 4096000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond12Segment4 :
    ∀ x ∈ Icc ((10152739 / 4096000) : ℝ) (12696427 / 5120000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(10152739 / 4096000), (12696427 / 5120000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(10152739 / 4096000), (12696427 / 5120000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond12Segment5 :
    ∀ x ∈ Icc ((12696427 / 5120000) : ℝ) (25414867 / 10240000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(12696427 / 5120000), (25414867 / 10240000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(12696427 / 5120000), (25414867 / 10240000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond12 :
    ∀ x ∈ Icc ((50719669 / 20480000) : ℝ) (25414867 / 10240000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond12Segment1 certificateSecond12Segment2) (intervalPredicateJoin certificateSecond12Segment3 (intervalPredicateJoin certificateSecond12Segment4 certificateSecond12Segment5)))

end PolynomialSublevel
