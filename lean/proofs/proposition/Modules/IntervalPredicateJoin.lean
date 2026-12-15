import FirstEstimateBounds

open Set

namespace PolynomialSublevel

open RationalInterval

theorem intervalPredicateJoin {P : ℝ → Prop} {a b c : ℝ}
    (left : ∀ x ∈ Icc a b, P x) (right : ∀ x ∈ Icc b c, P x) :
    ∀ x ∈ Icc a c, P x := by
  intro x hx
  rcases le_total x b with h | h
  · exact left x ⟨hx.1, h⟩
  · exact right x ⟨h, hx.2⟩

end PolynomialSublevel
