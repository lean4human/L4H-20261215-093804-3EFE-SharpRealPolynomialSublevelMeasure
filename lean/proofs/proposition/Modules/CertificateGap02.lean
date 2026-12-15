import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap02Segment1 :
    ∀ x ∈ Icc ((237619 / 10240000) : ℝ) (610457 / 25600000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(237619 / 10240000), (610457 / 25600000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(237619 / 10240000), (610457 / 25600000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap02Segment2 :
    ∀ x ∈ Icc ((610457 / 25600000) : ℝ) (160819 / 6400000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(610457 / 25600000), (160819 / 6400000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(610457 / 25600000), (160819 / 6400000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap02Segment3 :
    ∀ x ∈ Icc ((160819 / 6400000) : ℝ) (135219 / 5120000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(160819 / 6400000), (135219 / 5120000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(160819 / 6400000), (135219 / 5120000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap02Segment4 :
    ∀ x ∈ Icc ((135219 / 5120000) : ℝ) (354457 / 12800000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(135219 / 5120000), (354457 / 12800000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(135219 / 5120000), (354457 / 12800000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap02Segment5 :
    ∀ x ∈ Icc ((354457 / 12800000) : ℝ) (741733 / 25600000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(354457 / 12800000), (741733 / 25600000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(354457 / 12800000), (741733 / 25600000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap02 :
    ∀ x ∈ Icc ((237619 / 10240000) : ℝ) (741733 / 25600000), 0 < logProductGap x := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateGap02Segment1 certificateGap02Segment2) (intervalPredicateJoin certificateGap02Segment3 (intervalPredicateJoin certificateGap02Segment4 certificateGap02Segment5)))

end PolynomialSublevel
