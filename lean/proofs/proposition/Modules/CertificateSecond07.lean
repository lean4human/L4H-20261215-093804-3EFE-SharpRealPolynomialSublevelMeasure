import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond07Segment1 :
    ∀ x ∈ Icc ((101241221 / 40960000) : ℝ) (404986897 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(101241221 / 40960000), (404986897 / 163840000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(101241221 / 40960000), (404986897 / 163840000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond07Segment2 :
    ∀ x ∈ Icc ((404986897 / 163840000) : ℝ) (40500891 / 16384000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(404986897 / 163840000), (40500891 / 16384000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(404986897 / 163840000), (40500891 / 16384000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond07Segment3 :
    ∀ x ∈ Icc ((40500891 / 16384000) : ℝ) (405030923 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(40500891 / 16384000), (405030923 / 163840000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(40500891 / 16384000), (405030923 / 163840000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond07Segment4 :
    ∀ x ∈ Icc ((405030923 / 163840000) : ℝ) (50631617 / 20480000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(405030923 / 163840000), (50631617 / 20480000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(405030923 / 163840000), (50631617 / 20480000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond07Segment5 :
    ∀ x ∈ Icc ((50631617 / 20480000) : ℝ) (405074949 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  intro x hx
  have h : checkPositive secondTest 4 ⟨(50631617 / 20480000), (405074949 / 163840000)⟩ = true := by decide +kernel
  apply checkPositive_sound secondTest _ secondTest_sound 4 ⟨(50631617 / 20480000), (405074949 / 163840000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateSecond07 :
    ∀ x ∈ Icc ((101241221 / 40960000) : ℝ) (405074949 / 163840000), 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateSecond07Segment1 certificateSecond07Segment2) (intervalPredicateJoin certificateSecond07Segment3 (intervalPredicateJoin certificateSecond07Segment4 certificateSecond07Segment5)))

end PolynomialSublevel
