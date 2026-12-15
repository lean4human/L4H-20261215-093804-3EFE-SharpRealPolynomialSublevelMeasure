import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap07Segment1 :
    ∀ x ∈ Icc ((36819 / 200000) : ℝ) (36019 / 160000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(36819 / 200000), (36019 / 160000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(36819 / 200000), (36019 / 160000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap07Segment2 :
    ∀ x ∈ Icc ((36019 / 160000) : ℝ) (106457 / 400000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 3 ⟨(36019 / 160000), (106457 / 400000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 3 ⟨(36019 / 160000), (106457 / 400000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap07Segment3 :
    ∀ x ∈ Icc ((106457 / 400000) : ℝ) (245733 / 800000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 4 ⟨(106457 / 400000), (245733 / 800000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 4 ⟨(106457 / 400000), (245733 / 800000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap07Segment4 :
    ∀ x ∈ Icc ((245733 / 800000) : ℝ) (104857 / 320000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 3 ⟨(245733 / 800000), (104857 / 320000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 3 ⟨(245733 / 800000), (104857 / 320000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap07Segment5 :
    ∀ x ∈ Icc ((104857 / 320000) : ℝ) (1081389 / 3200000), 0 < logProductGap x := by
  intro x hx
  have h : checkPositive gapTest 3 ⟨(104857 / 320000), (1081389 / 3200000)⟩ = true := by decide +kernel
  apply checkPositive_sound gapTest _ gapTest_sound 3 ⟨(104857 / 320000), (1081389 / 3200000)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateGap07 :
    ∀ x ∈ Icc ((36819 / 200000) : ℝ) (1081389 / 3200000), 0 < logProductGap x := by
  exact (intervalPredicateJoin (intervalPredicateJoin certificateGap07Segment1 certificateGap07Segment2) (intervalPredicateJoin certificateGap07Segment3 (intervalPredicateJoin certificateGap07Segment4 certificateGap07Segment5)))

end PolynomialSublevel
