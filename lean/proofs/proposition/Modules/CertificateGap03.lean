import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap03Segment1 :
    ∀ x ∈ Icc ((741733 / 25600000) : ℝ) (96819 / 3200000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(741733 / 25600000), (96819 / 3200000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(741733 / 25600000), (96819 / 3200000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap03Segment2 :
    ∀ x ∈ Icc ((96819 / 3200000) : ℝ) (807371 / 25600000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(96819 / 3200000), (807371 / 25600000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(96819 / 3200000), (807371 / 25600000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap03Segment3 :
    ∀ x ∈ Icc ((807371 / 25600000) : ℝ) (84019 / 2560000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(807371 / 25600000), (84019 / 2560000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(807371 / 25600000), (84019 / 2560000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap03Segment4 :
    ∀ x ∈ Icc ((84019 / 2560000) : ℝ) (226457 / 6400000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 5 ⟨(84019 / 2560000), (226457 / 6400000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 5 ⟨(84019 / 2560000), (226457 / 6400000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap03Segment5 :
    ∀ x ∈ Icc ((226457 / 6400000) : ℝ) (485733 / 12800000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(226457 / 6400000), (485733 / 12800000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(226457 / 6400000), (485733 / 12800000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap03 :
    ∀ x ∈ Icc ((741733 / 25600000) : ℝ) (485733 / 12800000), 0 < logProductGap x := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateGap03Segment1 certificateGap03Segment2) (intervalPredicateJoin certificateGap03Segment3 (intervalPredicateJoin certificateGap03Segment4 certificateGap03Segment5)))

end PolynomialSublevel
