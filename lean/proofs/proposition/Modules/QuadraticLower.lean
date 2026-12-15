import Mathlib

open MeasureTheory Polynomial
open scoped ENNReal

private theorem quadraticSublevel :
    {x : ℝ | |x ^ 2 - 1| < 1} = Set.Ioo (-Real.sqrt 2) (Real.sqrt 2) \ {0} := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext x
  change |x ^ 2 - 1| < 1 ↔
    ((-Real.sqrt 2 < x ∧ x < Real.sqrt 2) ∧ x ≠ 0)
  rw [abs_lt]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 2 - x by linarith)]
    · by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x + Real.sqrt 2 by linarith)]
    · rintro rfl
      norm_num at hlo
  · rintro ⟨⟨hlo, hhi⟩, hne⟩
    exact ⟨by linarith [sq_pos_of_ne_zero hne],
      by nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < x + Real.sqrt 2 by linarith)]⟩

theorem polynomialSublevel_lower :
    ENNReal.ofReal (2 * Real.sqrt 2) ≤
      ⨆ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
        (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
        volume {x : ℝ | |f.1.eval x| < 1} := by
  let q : ℝ[X] := X ^ 2 - C 1
  have hDegree : q.natDegree = 2 := natDegree_X_pow_sub_C
  have hNonconstant : q ≠ 1 := by
    intro h
    simp [h] at hDegree
  have hRoots : q.roots = {-1, 1} := nthRoots_two_one
  have hAdmissible : (q.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = q.natDegree := by
    rw [hRoots, hDegree]
    norm_num [Multiset.filter_singleton]
  refine le_iSup_of_le ⟨q, monic_X_pow_sub_C 1 two_ne_zero, hNonconstant, hAdmissible⟩ ?_
  simp only [q, eval_sub, eval_pow, eval_X, eval_C]
  rw [quadraticSublevel, measure_sdiff_null (by simp), Real.volume_Ioo]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))
