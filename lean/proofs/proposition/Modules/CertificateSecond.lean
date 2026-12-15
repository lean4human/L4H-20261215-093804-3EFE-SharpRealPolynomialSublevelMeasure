import CertificateSecond01
import CertificateSecond02
import CertificateSecond03
import CertificateSecond04
import CertificateSecond05
import CertificateSecond06
import CertificateSecond07
import CertificateSecond08
import CertificateSecond09
import CertificateSecond10
import CertificateSecond11
import CertificateSecond12
import CertificateSecond13
import CertificateSecond14
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateSecond :
    ∀ x ∈ Icc ((7987 / 10000) : ℝ) 3, 0 < Real.log x - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - x) - logPrimitive (2.268742 - x)) := by
  exact (intervalPredicateJoin (intervalPredicateJoin (intervalPredicateJoin certificateSecond01 (intervalPredicateJoin certificateSecond02 certificateSecond03)) (intervalPredicateJoin (intervalPredicateJoin certificateSecond04 certificateSecond05) (intervalPredicateJoin certificateSecond06 certificateSecond07))) (intervalPredicateJoin (intervalPredicateJoin certificateSecond08 (intervalPredicateJoin certificateSecond09 certificateSecond10)) (intervalPredicateJoin (intervalPredicateJoin certificateSecond11 certificateSecond12) (intervalPredicateJoin certificateSecond13 certificateSecond14))))

end PolynomialSublevel
