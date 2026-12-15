import Mathlib

open MeasureTheory
open scoped Real ENNReal

noncomputable def wishpool_target_prop : Prop :=
  (⨆ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
    (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
    volume {x : ℝ | |f.1.eval x| < 1}) = ENNReal.ofReal (2 * Real.sqrt 2)
