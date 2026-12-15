import Mathlib

open MeasureTheory Polynomial
open scoped ENNReal

noncomputable section

namespace PolynomialSublevel

def rootLogSum (roots : Multiset ℝ) (x : ℝ) : ℝ :=
  (roots.map fun t => Real.log (x - t)).sum

theorem admissible_roots (f : ℝ[X])
    (h : (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree) :
    f.roots.card = f.natDegree ∧ ∀ t ∈ f.roots, t ∈ Set.Icc (-1 : ℝ) 1 := by
  have hfilter : (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1) = f.roots :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ f.roots) (h ▸ f.card_roots')
  refine ⟨hfilter ▸ h, fun t ht => ?_⟩
  have : t ∈ f.roots.filter (fun x => x ∈ Set.Icc (-1 : ℝ) 1) := hfilter.symm ▸ ht
  exact (Multiset.mem_filter.1 this).2

theorem evaluation_product {f : ℝ[X]} (hm : f.Monic) (hc : f.roots.card = f.natDegree)
    (x : ℝ) : f.eval x = (f.roots.map fun t => x - t).prod := by
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  simp [eval_multiset_prod, Multiset.map_map]

theorem evaluation_log {f : ℝ[X]} (hm : f.Monic) (hc : f.roots.card = f.natDegree)
    {x : ℝ} (hx : x ∉ f.roots) :
    Real.log (f.eval x) = rootLogSum f.roots x := by
  rw [evaluation_product hm hc, Real.log_multiset_prod]
  · simp [rootLogSum, Multiset.map_map]
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
    exact sub_ne_zero.mpr (fun eq => hx (eq.symm ▸ ht))

end PolynomialSublevel
