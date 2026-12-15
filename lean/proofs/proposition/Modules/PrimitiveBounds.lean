import SharpeningCases
import RationalInterval

open Set

namespace PolynomialSublevel

private theorem continuous_logPrimitive : Continuous logPrimitive := by
  exact continuous_id.sub Real.continuous_mul_log

private theorem hasDerivAt_logPrimitive {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt logPrimitive (-Real.log x) x := by
  have h := (hasDerivAt_id x).sub (Real.hasDerivAt_mul_log hx)
  convert h using 1
  · rfl
  · ring

private theorem logPrimitive_antitone_left : AntitoneOn logPrimitive (Iic (-1)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic _) continuous_logPrimitive.continuousOn
    (fun x hx => (hasDerivAt_logPrimitive (by rw [interior_Iic, mem_Iio] at hx; linarith)).hasDerivWithinAt) ?_
  · intro x hx
    rw [interior_Iic, mem_Iio] at hx
    exact neg_nonpos.mpr (Real.log_pos_of_lt_neg_one hx).le

private theorem logPrimitive_antitone_right : AntitoneOn logPrimitive (Ici 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) continuous_logPrimitive.continuousOn
    (fun x hx => (hasDerivAt_logPrimitive (by rw [interior_Ici, mem_Ioi] at hx; linarith)).hasDerivWithinAt) ?_
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    exact neg_nonpos.mpr (Real.log_pos hx).le

private theorem logPrimitive_mono_middle : MonotoneOn logPrimitive (Icc (-1) 1) := by
  have h₁ : MonotoneOn logPrimitive (Icc (-1) 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) continuous_logPrimitive.continuousOn
      (fun x hx => (hasDerivAt_logPrimitive (by rw [interior_Icc] at hx; exact hx.2.ne)).hasDerivWithinAt) ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact neg_nonneg.mpr (Real.log_neg_of_lt_zero hx.2 hx.1).le
  have h₂ : MonotoneOn logPrimitive (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) continuous_logPrimitive.continuousOn
      (fun x hx => (hasDerivAt_logPrimitive (by rw [interior_Icc] at hx; exact hx.1.ne')).hasDerivWithinAt) ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact neg_nonneg.mpr (Real.log_neg hx.1 hx.2).le
  intro x hx y hy hxy
  by_cases hy' : y ≤ 0
  · exact h₁ ⟨hx.1, hxy.trans hy'⟩ ⟨hy.1, hy'⟩ hxy
  by_cases hx' : 0 ≤ x
  · exact h₂ ⟨hx', hx.2⟩ ⟨hx'.trans hxy, hy.2⟩ hxy
  exact (h₁ ⟨hx.1, le_of_not_ge hx'⟩ (by norm_num) (le_of_not_ge hx')).trans
    (h₂ (by norm_num) ⟨le_of_not_ge hy', hy.2⟩ (le_of_not_ge hy'))

theorem logPrimitive_bounds {a b x lower upper : ℝ}
    (hx : x ∈ Icc a b)
    (ha : logPrimitive a ∈ Icc lower upper) (hb : logPrimitive b ∈ Icc lower upper)
    (hleft : (-1 : ℝ) ∈ Icc a b → -1 ∈ Icc lower upper)
    (hright : (1 : ℝ) ∈ Icc a b → 1 ∈ Icc lower upper) :
    logPrimitive x ∈ Icc lower upper := by
  have hfleft : logPrimitive (-1) = -1 := by simp [logPrimitive, Real.log_neg_eq_log]
  have hfright : logPrimitive 1 = 1 := by simp [logPrimitive]
  by_cases hx₁ : x ≤ -1
  · refine ⟨?_, ha.2.trans' (logPrimitive_antitone_left (hx.1.trans hx₁) hx₁ hx.1)⟩
    by_cases hb₁ : b ≤ -1
    · exact hb.1.trans (logPrimitive_antitone_left hx₁ hb₁ hx.2)
    · have h := hleft ⟨hx.1.trans hx₁, le_of_not_ge hb₁⟩
      rw [← hfleft] at h
      exact h.1.trans (logPrimitive_antitone_left hx₁ (show (-1 : ℝ) ≤ -1 from le_rfl) hx₁)
  by_cases hx₂ : 1 ≤ x
  · refine ⟨hb.1.trans (logPrimitive_antitone_right hx₂ (hx₂.trans hx.2) hx.2), ?_⟩
    by_cases ha₂ : 1 ≤ a
    · exact (logPrimitive_antitone_right ha₂ hx₂ hx.1).trans ha.2
    · have h := hright ⟨le_of_not_ge ha₂, hx₂.trans hx.2⟩
      rw [← hfright] at h
      exact (logPrimitive_antitone_right (show (1 : ℝ) ≤ 1 from le_rfl) hx₂ hx₂).trans h.2
  have hmid : x ∈ Icc (-1) 1 := ⟨le_of_not_ge hx₁, le_of_not_ge hx₂⟩
  constructor
  · by_cases ha₁ : -1 ≤ a
    · exact ha.1.trans (logPrimitive_mono_middle ⟨ha₁, hx.1.trans hmid.2⟩ hmid hx.1)
    · have h := hleft ⟨le_of_not_ge ha₁, hmid.1.trans hx.2⟩
      rw [← hfleft] at h
      exact h.1.trans (logPrimitive_mono_middle (by norm_num) hmid hmid.1)
  · by_cases hb₂ : b ≤ 1
    · exact (logPrimitive_mono_middle hmid ⟨hmid.1.trans hx.2, hb₂⟩ hx.2).trans hb.2
    · have h := hright ⟨hx.1.trans hmid.2, le_of_not_ge hb₂⟩
      rw [← hfright] at h
      exact (logPrimitive_mono_middle hmid (by norm_num) hmid.2).trans h.2

namespace RationalInterval

def primitivePoint (q : ℚ) (k : ℤ) (n : ℕ) : RationalInterval :=
  if q = 0 then point 0 else
    (point q).minus ((point q).times ((point |q|).logarithm k k n))

def primitive (i : RationalInterval) (k₁ k₂ : ℤ) (n : ℕ) : RationalInterval :=
  let j := (primitivePoint i.lo k₁ n).hull (primitivePoint i.hi k₂ n)
  let j := if i.lo ≤ -1 ∧ -1 ≤ i.hi then j.hull (point (-1)) else j
  if i.lo ≤ 1 ∧ 1 ≤ i.hi then j.hull (point 1) else j

theorem contains_primitivePoint {q : ℚ} {k : ℤ} {n : ℕ}
    (h : q ≠ 0 → 1 ≤ |q| / (2 : ℚ) ^ k) :
    (primitivePoint q k n).Contains (logPrimitive (q : ℝ)) := by
  by_cases hq : q = 0
  · subst q
    simpa [primitivePoint, logPrimitive] using contains_point 0
  have habs : 0 < |q| := abs_pos.mpr hq
  have hln := contains_logarithm (contains_point |q|) habs (h hq) (h hq) (n := n)
  have h := contains_minus (contains_point q) (contains_times (contains_point q) hln)
  simpa [primitivePoint, hq, logPrimitive, Rat.cast_abs, Real.log_abs] using h

theorem contains_primitive {i : RationalInterval} {k₁ k₂ : ℤ} {n : ℕ} {x : ℝ}
    (hx : i.Contains x) (hl : i.lo ≠ 0 → 1 ≤ |i.lo| / (2 : ℚ) ^ k₁)
    (hr : i.hi ≠ 0 → 1 ≤ |i.hi| / (2 : ℚ) ^ k₂) :
    (i.primitive k₁ k₂ n).Contains (logPrimitive x) := by
  let j := (primitivePoint i.lo k₁ n).hull (primitivePoint i.hi k₂ n)
  let j' := if i.lo ≤ -1 ∧ -1 ≤ i.hi then j.hull (point (-1)) else j
  let j'' := if i.lo ≤ 1 ∧ 1 ≤ i.hi then j'.hull (point 1) else j'
  have hkeep (x : ℝ) (h : j.Contains x) : j'.Contains x := by
    dsimp [j']
    split <;> first | exact contains_hull_left h | exact h
  have hkeep' (x : ℝ) (h : j'.Contains x) : j''.Contains x := by
    dsimp [j'']
    split <;> first | exact contains_hull_left h | exact h
  have h₁ := hkeep' _ (hkeep _ (contains_hull_left (contains_primitivePoint hl)))
  have h₂ := hkeep' _ (hkeep _ (contains_hull_right (contains_primitivePoint hr)))
  change j''.Contains (logPrimitive x)
  apply logPrimitive_bounds hx h₁ h₂
  · intro h
    have hp : i.lo ≤ (-1 : ℚ) ∧ (-1 : ℚ) ≤ i.hi := by
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hpt : j'.Contains (-1) := by
      dsimp [j']
      rw [ite_eq_left hp]
      simpa using contains_hull_right (i := j) (contains_point (-1))
    exact hkeep' _ hpt
  · intro h
    have hp : i.lo ≤ (1 : ℚ) ∧ (1 : ℚ) ≤ i.hi := by
      exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    dsimp [j'']
    rw [ite_eq_left hp]
    have hpt := contains_hull_right (i := j') (contains_point 1)
    simpa only [Contains, Rat.cast_one, mem_Icc] using hpt

end RationalInterval

end PolynomialSublevel
