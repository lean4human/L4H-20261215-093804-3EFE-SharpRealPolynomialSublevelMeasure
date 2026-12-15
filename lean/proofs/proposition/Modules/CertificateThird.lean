import CertificateThird01
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateThird :
    ∀ x ∈ Icc ((953 / 1250) : ℝ) (27987 / 10000), 0 < Real.log x + 0.155 * Real.log (2 * Real.sqrt 2 - x) -
      0.192829 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.63 - x)) -
      0.224 * (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (1.919 - x)) := by
  exact certificateThird01

end PolynomialSublevel
