import FirstEstimateAnalytic

open Set

namespace PolynomialSublevel

open RationalInterval

def RationalInterval.reciprocal (i : RationalInterval) : RationalInterval :=
  ⟨i.hi⁻¹, i.lo⁻¹⟩

theorem contains_reciprocal {i : RationalInterval} {x : ℝ}
    (hx : i.Contains x) (hlo : 0 < i.lo) : i.reciprocal.Contains x⁻¹ := by
  have hp : (0 : ℝ) < (i.lo : ℝ) := by exact_mod_cast hlo
  simpa only [Contains, RationalInterval.reciprocal, Rat.cast_inv] using
    And.intro (inv_anti₀ (hp.trans_le hx.1) hx.2) (inv_anti₀ hp hx.1)

def gapInterval (t : RationalInterval) : RationalInterval :=
  let a := sqrtTwoInterval.minus (point 1)
  let b := sqrtTwoInterval.plus (point 1)
  ((b.plus t).autoLog 10).times ((b.minus t).autoLog 10) |>.minus
    (((a.plus t).autoLog 10).times ((a.minus t).autoLog 10))

def gapTest (t : RationalInterval) : Bool :=
  let a := sqrtTwoInterval.minus (point 1)
  let b := sqrtTwoInterval.plus (point 1)
  decide (0 < (a.plus t).lo ∧ 0 < (a.minus t).lo ∧
    0 < (b.plus t).lo ∧ 0 < (b.minus t).lo ∧ 0 < (gapInterval t).lo)

theorem gapTest_sound (i : RationalInterval) (h : gapTest i = true) (t : ℝ)
    (ht : i.Contains t) : 0 < logProductGap t := by
  simp only [gapTest, decide_eq_true_eq] at h
  have ha := contains_minus contains_sqrtTwo (contains_point 1)
  have hb := contains_plus contains_sqrtTwo (contains_point 1)
  have hA₁ := contains_autoLog (n := 10) (contains_plus ha ht) h.1
  have hA₂ := contains_autoLog (n := 10) (contains_minus ha ht) h.2.1
  have hB₁ := contains_autoLog (n := 10) (contains_plus hb ht) h.2.2.1
  have hB₂ := contains_autoLog (n := 10) (contains_minus hb ht) h.2.2.2.1
  have hbound := contains_minus (contains_times hB₁ hB₂) (contains_times hA₁ hA₂)
  have hlo : (0 : ℝ) < ((gapInterval i).lo : ℝ) := by exact_mod_cast h.2.2.2.2
  have hlow := hlo.trans_le hbound.1
  simpa [logProductGap, logProduct] using hlow

def curvatureInterval (p t : RationalInterval) : RationalInterval :=
  let a := p.plus t
  let b := p.minus t
  let t₁ := (b.autoLog 10).neg.times (a.times a).reciprocal
  let t₂ := (point 2).times (a.times b).reciprocal
  let t₃ := (a.autoLog 10).times (b.times b).reciprocal
  (t₁.minus t₂).minus t₃

private theorem times_lo_pos {u v : RationalInterval} (hu : 0 < u.lo) (hv : 0 < v.lo)
    (hU : u.lo ≤ u.hi) (hV : v.lo ≤ v.hi) : 0 < (u.times v).lo := by
  change (0 : ℚ) < min (min (u.lo * v.lo) (u.lo * v.hi)) (min (u.hi * v.lo) (u.hi * v.hi))
  have hu' := hu.trans_le hU
  have hv' := hv.trans_le hV
  simp only [lt_min_iff]
  exact ⟨⟨mul_pos hu hv, mul_pos hu hv'⟩, mul_pos hu' hv, mul_pos hu' hv'⟩

theorem contains_curvature {p i : RationalInterval} {a x : ℝ}
    (ha : p.Contains a) (hx : i.Contains x)
    (hp : 0 < (p.plus i).lo) (hm : 0 < (p.minus i).lo) :
    (curvatureInterval p i).Contains (logProductCurvature a x) := by
  have hplus := contains_plus ha hx
  have hminus := contains_minus ha hx
  have hpOrder : (p.plus i).lo ≤ (p.plus i).hi := by exact_mod_cast (hplus.1.trans hplus.2)
  have hmOrder : (p.minus i).lo ≤ (p.minus i).hi := by exact_mod_cast (hminus.1.trans hminus.2)
  have hpp := contains_reciprocal (contains_times hplus hplus) (times_lo_pos hp hp hpOrder hpOrder)
  have hpm := contains_reciprocal (contains_times hplus hminus) (times_lo_pos hp hm hpOrder hmOrder)
  have hmm := contains_reciprocal (contains_times hminus hminus) (times_lo_pos hm hm hmOrder hmOrder)
  have ht₁ := contains_times (contains_neg (contains_autoLog (n := 10) hminus hm)) hpp
  have ht₂ := contains_times (contains_point 2) hpm
  have ht₃ := contains_times (contains_autoLog (n := 10) hplus hp) hmm
  simpa only [logProductCurvature, curvatureInterval, div_eq_mul_inv, pow_two, Rat.cast_ofNat] using
    contains_minus (contains_minus ht₁ ht₂) ht₃

def curvatureTest (t : RationalInterval) : Bool :=
  let a := sqrtTwoInterval.minus (point 1)
  let b := sqrtTwoInterval.plus (point 1)
  let gap := (curvatureInterval b t).minus (curvatureInterval a t)
  decide (0 < (a.plus t).lo ∧ 0 < (a.minus t).lo ∧
    0 < (b.plus t).lo ∧ 0 < (b.minus t).lo ∧ 0 < gap.lo)

theorem curvatureTest_sound (i : RationalInterval) (h : curvatureTest i = true) (t : ℝ)
    (ht : i.Contains t) : 0 < logProductGapCurvature t := by
  simp only [curvatureTest, decide_eq_true_eq] at h
  have ha := contains_curvature (contains_minus contains_sqrtTwo (contains_point 1)) ht h.1 h.2.1
  have hb := contains_curvature (contains_plus contains_sqrtTwo (contains_point 1)) ht h.2.2.1 h.2.2.2.1
  have hlow := (contains_minus hb ha).1
  have hp : (0 : ℝ) < (((curvatureInterval (sqrtTwoInterval.plus (point 1)) i).minus
      (curvatureInterval (sqrtTwoInterval.minus (point 1)) i)).lo : ℝ) := by
    exact_mod_cast h.2.2.2.2
  simpa only [logProductGapCurvature, Rat.cast_one] using hp.trans_le hlow

end PolynomialSublevel
