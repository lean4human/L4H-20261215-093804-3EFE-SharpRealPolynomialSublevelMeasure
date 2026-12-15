import CertificateSecond
import CertificateThird
import CertificateGap
import CertificateCurvature

open Set

namespace PolynomialSublevel

theorem firstEstimateCertified : FirstEstimate := by
  apply first_of_gap
  intro x hx hx'
  by_cases hnear : x ≤ 0.02
  · apply nearZero_logProductGap _ hx hnear
    intro y hy
    exact certificateCurvature y ⟨hy.1, by linarith [hy.2]⟩
  · exact certificateGap x ⟨by linarith [le_of_not_ge hnear], by linarith⟩

theorem secondEstimateCertified : SecondEstimate := by
  intro x hx
  exact certificateSecond x ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem thirdEstimateCertified : ThirdEstimate := by
  intro x hx
  exact certificateThird x ⟨by linarith [hx.1], by linarith [hx.2]⟩

end PolynomialSublevel
