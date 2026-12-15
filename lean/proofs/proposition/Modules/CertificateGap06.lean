import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap06Segment1 :
    ∀ x ∈ Icc ((130457 / 1600000) : ℝ) (293733 / 3200000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(130457 / 1600000), (293733 / 3200000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(130457 / 1600000), (293733 / 3200000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap06Segment2 :
    ∀ x ∈ Icc ((293733 / 3200000) : ℝ) (40819 / 400000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(293733 / 3200000), (40819 / 400000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(293733 / 3200000), (40819 / 400000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap06Segment3 :
    ∀ x ∈ Icc ((40819 / 400000) : ℝ) (39219 / 320000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(40819 / 400000), (39219 / 320000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(40819 / 400000), (39219 / 320000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap06Segment4 :
    ∀ x ∈ Icc ((39219 / 320000) : ℝ) (114457 / 800000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(39219 / 320000), (114457 / 800000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(39219 / 320000), (114457 / 800000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap06Segment5 :
    ∀ x ∈ Icc ((114457 / 800000) : ℝ) (36819 / 200000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(114457 / 800000), (36819 / 200000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(114457 / 800000), (36819 / 200000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap06 :
    ∀ x ∈ Icc ((130457 / 1600000) : ℝ) (36819 / 200000), 0 < logProductGap x := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateGap06Segment1 certificateGap06Segment2) (intervalPredicateJoin certificateGap06Segment3 (intervalPredicateJoin certificateGap06Segment4 certificateGap06Segment5)))

end PolynomialSublevel
