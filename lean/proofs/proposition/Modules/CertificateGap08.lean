import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap08Segment1 :
    ∀ x ∈ Icc ((1081389 / 3200000) : ℝ) (2195597 / 6400000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 3 ⟨(1081389 / 3200000), (2195597 / 6400000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 3 ⟨(1081389 / 3200000), (2195597 / 6400000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap08Segment2 :
    ∀ x ∈ Icc ((2195597 / 6400000) : ℝ) (4424013 / 12800000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 3 ⟨(2195597 / 6400000), (4424013 / 12800000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 3 ⟨(2195597 / 6400000), (4424013 / 12800000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap08Segment3 :
    ∀ x ∈ Icc ((4424013 / 12800000) : ℝ) (1776169 / 5120000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 3 ⟨(4424013 / 12800000), (1776169 / 5120000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 3 ⟨(4424013 / 12800000), (1776169 / 5120000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap08Segment4 :
    ∀ x ∈ Icc ((1776169 / 5120000) : ℝ) (17794509 / 51200000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 3 ⟨(1776169 / 5120000), (17794509 / 51200000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 3 ⟨(1776169 / 5120000), (17794509 / 51200000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap08Segment5 :
    ∀ x ∈ Icc ((17794509 / 51200000) : ℝ) (35621837 / 102400000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 3 ⟨(17794509 / 51200000), (35621837 / 102400000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 3 ⟨(17794509 / 51200000), (35621837 / 102400000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap08 :
    ∀ x ∈ Icc ((1081389 / 3200000) : ℝ) (35621837 / 102400000), 0 < logProductGap x := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateGap08Segment1 certificateGap08Segment2) (intervalPredicateJoin certificateGap08Segment3 (intervalPredicateJoin certificateGap08Segment4 certificateGap08Segment5)))

end PolynomialSublevel
