import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateThird01Segment1 :
    ∀ x ∈ Icc ((953 / 1250) : ℝ) (35611 / 20000), 0 < Real.log x + 0.155 * Real.log (2 * Real.sqrt 2 - x) -
      0.192829 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.63 - x)) -
      0.224 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.919 - x)) := by
  intro x hx
  have h : checkPositive thirdTest 5 ⟨(953 / 1250), (35611 / 20000)⟩ = true := by decide +kernel
  apply checkPositive_sound thirdTest _ thirdTest_sound 5 ⟨(953 / 1250), (35611 / 20000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateThird01Segment2 :
    ∀ x ∈ Icc ((35611 / 20000) : ℝ) (18317 / 8000), 0 < Real.log x + 0.155 * Real.log (2 * Real.sqrt 2 - x) -
      0.192829 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.63 - x)) -
      0.224 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.919 - x)) := by
  intro x hx
  have h : checkPositive thirdTest 5 ⟨(35611 / 20000), (18317 / 8000)⟩ = true := by decide +kernel
  apply checkPositive_sound thirdTest _ thirdTest_sound 5 ⟨(35611 / 20000), (18317 / 8000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateThird01Segment3 :
    ∀ x ∈ Icc ((18317 / 8000) : ℝ) (27987 / 10000), 0 < Real.log x + 0.155 * Real.log (2 * Real.sqrt 2 - x) -
      0.192829 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.63 - x)) -
      0.224 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.919 - x)) := by
  intro x hx
  have h : checkPositive thirdTest 6 ⟨(18317 / 8000), (27987 / 10000)⟩ = true := by decide +kernel
  apply checkPositive_sound thirdTest _ thirdTest_sound 6 ⟨(18317 / 8000), (27987 / 10000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateThird01 :
    ∀ x ∈ Icc ((953 / 1250) : ℝ) (27987 / 10000), 0 < Real.log x + 0.155 * Real.log (2 * Real.sqrt 2 - x) -
      0.192829 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.63 - x)) -
      0.224 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.919 - x)) := by
  exact (intervalPredicateJoin certificateThird01Segment1 (intervalPredicateJoin certificateThird01Segment2 certificateThird01Segment3))

end PolynomialSublevel
