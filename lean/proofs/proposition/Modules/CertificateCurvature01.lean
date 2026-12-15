import IntervalPredicateJoin
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateCurvature01Segment1 :
    ∀ x ∈ Icc (0 : ℝ) (1 / 50), 0 < logProductGapCurvature x := by
  intro x hx
  have h : checkPositive curvatureTest 1 ⟨0, (1 / 50)⟩ = true := by decide +kernel
  apply checkPositive_sound curvatureTest _ curvatureTest_sound 1 ⟨0, (1 / 50)⟩ h x
  simpa only [Contains, mem_Icc, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero] using hx

theorem certificateCurvature01 :
    ∀ x ∈ Icc (0 : ℝ) (1 / 50), 0 < logProductGapCurvature x := by
  exact certificateCurvature01Segment1

end PolynomialSublevel
