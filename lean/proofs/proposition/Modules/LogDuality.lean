import PolynomialLog

open MeasureTheory Polynomial
open scoped ENNReal

noncomputable section

namespace PolynomialSublevel

private theorem integral_rootLogSum (μ : Measure ℝ) (roots : Multiset ℝ)
    (hint : ∀ t ∈ roots, Integrable (fun x => Real.log (x - t)) μ) :
    Integrable (rootLogSum roots) μ ∧
      (∫ x, rootLogSum roots x ∂μ) =
        (roots.map fun t => ∫ x, Real.log (x - t) ∂μ).sum := by
  induction roots using Multiset.induction with
  | empty =>
    have hzero : rootLogSum 0 = (0 : ℝ → ℝ) := by
      funext x
      simp [rootLogSum]
    simp [hzero]
  | cons t roots ih =>
    obtain ⟨hIntegrable, hSum⟩ := ih (fun s hs => hint s (Multiset.mem_cons_of_mem hs))
    have ht := hint t (by simp)
    have hdecomp : rootLogSum (t ::ₘ roots) =
        (fun x => Real.log (x - t) + rootLogSum roots x) := by
      funext x
      simp [rootLogSum]
    rw [hdecomp]
    refine ⟨ht.add hIntegrable, ?_⟩
    rw [integral_add ht hIntegrable, hSum]
    simp

private theorem positive_multiset_sum {s : Multiset ℝ} (hne : s ≠ 0)
    (hpos : ∀ y ∈ s, 0 < y) : 0 < s.sum := by
  induction s using Multiset.induction with
  | empty => exact (hne rfl).elim
  | cons t s _ =>
    have ht := hpos t (by simp)
    have hs : 0 ≤ s.sum :=
      Multiset.sum_nonneg (fun y hy => (hpos y (Multiset.mem_cons_of_mem hy)).le)
    simpa using add_pos_of_pos_of_nonneg ht hs

theorem no_positive_log_test_measure
    (μ : Measure ℝ) {f : ℝ[X]} (hm : f.Monic) (h₁ : f ≠ 1)
    (hc : f.roots.card = f.natDegree)
    (hsupp : ∀ᵐ x ∂μ, x ∉ f.roots ∧ |f.eval x| ≤ 1)
    (hint : ∀ t ∈ f.roots, Integrable (fun x => Real.log (x - t)) μ) :
    ¬ (∀ t ∈ f.roots, 0 < ∫ x, Real.log (x - t) ∂μ) := by
  intro hpos
  have hroots : f.roots ≠ 0 := by
    intro hzero
    apply h₁
    simpa [hzero] using (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc).symm
  have hNonpos : ∫ x, rootLogSum f.roots x ∂μ ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hsupp] with x hx
    change rootLogSum f.roots x ≤ 0
    rw [← evaluation_log hm hc hx.1, ← Real.log_abs]
    exact Real.log_nonpos (abs_nonneg _) hx.2
  have hSum : 0 < (f.roots.map fun t => ∫ x, Real.log (x - t) ∂μ).sum := by
    apply positive_multiset_sum
    · intro hz
      apply hroots
      apply Multiset.card_eq_zero.mp
      simpa using congrArg Multiset.card hz
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
      exact hpos t ht
  exact hNonpos.not_gt ((integral_rootLogSum μ f.roots hint).2.symm ▸ hSum)

end PolynomialSublevel
