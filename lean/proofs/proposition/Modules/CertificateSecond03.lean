import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond03Segment1 :
    ∀ x ∈ Icc ((25238763 / 10240000) : ℝ) (50499539 / 20480000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(25238763 / 10240000), (50499539 / 20480000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(25238763 / 10240000), (50499539 / 20480000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond03Segment2 :
    ∀ x ∈ Icc ((50499539 / 20480000) : ℝ) (3157597 / 1280000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(50499539 / 20480000), (3157597 / 1280000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(50499539 / 20480000), (3157597 / 1280000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond03Segment3 :
    ∀ x ∈ Icc ((3157597 / 1280000) : ℝ) (101065117 / 40960000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 3 ⟨(3157597 / 1280000), (101065117 / 40960000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 3 ⟨(3157597 / 1280000), (101065117 / 40960000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond03Segment4 :
    ∀ x ∈ Icc ((101065117 / 40960000) : ℝ) (10108713 / 4096000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(101065117 / 40960000), (10108713 / 4096000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(101065117 / 40960000), (10108713 / 4096000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond03Segment5 :
    ∀ x ∈ Icc ((10108713 / 4096000) : ℝ) (101109143 / 40960000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(10108713 / 4096000), (101109143 / 40960000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(10108713 / 4096000), (101109143 / 40960000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond03 :
    ∀ x ∈ Icc ((25238763 / 10240000) : ℝ) (101109143 / 40960000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond03Segment1 certificateSecond03Segment2) (intervalPredicateJoin certificateSecond03Segment3 (intervalPredicateJoin certificateSecond03Segment4 certificateSecond03Segment5)))

end PolynomialSublevel
