import CertificateCurvature01
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateCurvature :
    ∀ x ∈ Icc (0 : ℝ) (1 / 50), 0 < logProductGapCurvature x := by
  exact certificateCurvature01

end PolynomialSublevel
