import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap09Segment1 :
    ∀ x ∈ Icc ((35621837 / 102400000) : ℝ) (34819 / 100000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 5 ⟨(35621837 / 102400000), (34819 / 100000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 5 ⟨(35621837 / 102400000), (34819 / 100000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap09 :
    ∀ x ∈ Icc ((35621837 / 102400000) : ℝ) (34819 / 100000), 0 < logProductGap x := by
  exact certificateGap09Segment1

end PolynomialSublevel
