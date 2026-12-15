import CertificateGap01
import CertificateGap02
import CertificateGap03
import CertificateGap04
import CertificateGap05
import CertificateGap06
import CertificateGap07
import CertificateGap08
import CertificateGap09
open Set

namespace PolynomialSublevel

open RationalInterval
theorem certificateGap :
    ∀ x ∈ Icc ((1 / 50) : ℝ) (34819 / 100000), 0 < logProductGap x := by
  exact (intervalPredicateJoin (intervalPredicateJoin (intervalPredicateJoin certificateGap01 certificateGap02) (intervalPredicateJoin certificateGap03 certificateGap04)) (intervalPredicateJoin (intervalPredicateJoin certificateGap05 certificateGap06) (intervalPredicateJoin certificateGap07 (intervalPredicateJoin certificateGap08 certificateGap09))))

end PolynomialSublevel
