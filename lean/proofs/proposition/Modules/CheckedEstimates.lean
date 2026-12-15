import PrimitiveBounds

open Set

namespace PolynomialSublevel

namespace RationalInterval

def midpoint (i : RationalInterval) : ℚ := (i.lo + i.hi) / 2
def leftHalf (i : RationalInterval) : RationalInterval := ⟨i.lo, i.midpoint⟩
def rightHalf (i : RationalInterval) : RationalInterval := ⟨i.midpoint, i.hi⟩

theorem contains_left_or_right {i : RationalInterval} {t : ℝ} (ht : i.Contains t) :
    i.leftHalf.Contains t ∨ i.rightHalf.Contains t := by
  rcases le_total t (i.midpoint : ℝ) with h | h
  · exact Or.inl ⟨ht.1, h⟩
  · exact Or.inr ⟨h, ht.2⟩

def autoLog (i : RationalInterval) (n : ℕ) : RationalInterval :=
  i.logarithm (Int.log 2 i.lo) (Int.log 2 i.hi) n

private theorem ratio_normalized {q : ℚ} (h : 0 < q) :
    1 ≤ q / 2 ^ Int.log 2 q := by
  apply (le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ Int.log 2 q)).2
  simpa using Int.zpow_log_le_self (by decide : 1 < (2 : ℕ)) h

theorem contains_autoLog {i : RationalInterval} {n : ℕ} {x : ℝ}
    (hx : i.Contains x) (hlo : 0 < i.lo) : (i.autoLog n).Contains (Real.log x) := by
  have hcast : (i.lo : ℝ) ≤ (i.hi : ℝ) := hx.1.trans hx.2
  have hhi : 0 < i.hi := hlo.trans_le (by exact_mod_cast hcast)
  exact contains_logarithm hx hlo (ratio_normalized hlo) (ratio_normalized hhi)

def autoPrimitive (i : RationalInterval) (n : ℕ) : RationalInterval :=
  i.primitive (Int.log 2 |i.lo|) (Int.log 2 |i.hi|) n

theorem contains_autoPrimitive {i : RationalInterval} {n : ℕ} {x : ℝ}
    (hx : i.Contains x) : (i.autoPrimitive n).Contains (logPrimitive x) :=
  contains_primitive hx (fun h => ratio_normalized (abs_pos.mpr h))
    (fun h => ratio_normalized (abs_pos.mpr h))

def checkPositive (test : RationalInterval → Bool) : ℕ → RationalInterval → Bool
  | 0, i => test i
  | n + 1, i => test i || (checkPositive test n i.leftHalf && checkPositive test n i.rightHalf)

theorem checkPositive_sound (test : RationalInterval → Bool) (P : ℝ → Prop)
    (hsound : ∀ i, test i = true → ∀ x, i.Contains x → P x) (depth : ℕ)
    (i : RationalInterval) (h : checkPositive test depth i = true)
    (x : ℝ) (hx : i.Contains x) : P x := by
  induction depth generalizing i with
  | zero => exact hsound i h x hx
  | succ n ih =>
    simp only [checkPositive, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact hsound i h x hx
    rcases contains_left_or_right hx with hxl | hxr
    · exact ih i.leftHalf hl hxl
    · exact ih i.rightHalf hr hxr

end RationalInterval

open RationalInterval

def sqrtTwoInterval : RationalInterval :=
  ⟨1.414213562373095, 1.414213562373096⟩

theorem contains_sqrtTwo : sqrtTwoInterval.Contains (Real.sqrt 2) := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have hp := Real.sqrt_nonneg 2
  constructor
  · change (1.414213562373095 : ℚ) ≤ Real.sqrt 2
    push_cast
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ (1.414213562373095 : ℝ) + Real.sqrt 2 by positivity)]
  · change Real.sqrt 2 ≤ (1.414213562373096 : ℚ)
    push_cast
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ (1.414213562373096 : ℝ) + Real.sqrt 2 by positivity)]

def twiceSqrtTwo : RationalInterval := (point 2).times sqrtTwoInterval

private theorem contains_twiceSqrt : twiceSqrtTwo.Contains (2 * Real.sqrt 2) := by
  simpa only [twiceSqrtTwo, Rat.cast_ofNat] using contains_times (contains_point 2) contains_sqrtTwo

def secondTest (t : RationalInterval) : Bool :=
  let wt := (twiceSqrtTwo.minus t).autoPrimitive 10
  let dt := ((point 2.268742).minus t).autoPrimitive 10
  let bound := (t.autoLog 10).minus ((point 0.7233).times (wt.minus dt))
  decide (0 < t.lo && 0 < bound.lo)

def thirdTest (t : RationalInterval) : Bool :=
  let distance := twiceSqrtTwo.minus t
  let wt := distance.autoPrimitive 10
  let d₁ := ((point 1.63).minus t).autoPrimitive 10
  let d₂ := ((point 1.919).minus t).autoPrimitive 10
  let atom := (point 0.155).times (distance.autoLog 10)
  let bound := ((t.autoLog 10).plus atom).minus
    ((point 0.192829).times (wt.minus d₁)) |>.minus ((point 0.224).times (wt.minus d₂))
  decide (0 < t.lo && 0 < distance.lo && 0 < bound.lo)

theorem secondTest_sound (i : RationalInterval) (h : secondTest i = true) (t : ℝ)
    (ht : i.Contains t) :
    0 < Real.log t - 0.7233 *
      (logPrimitive (2 * Real.sqrt 2 - t) - logPrimitive (2.268742 - t)) := by
  simp only [secondTest, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
  have hw := contains_autoPrimitive (n := 10) (contains_minus contains_twiceSqrt ht)
  have hd := contains_autoPrimitive (n := 10) (contains_minus (contains_point 2.268742) ht)
  have hl := contains_autoLog (n := 10) ht h.1
  have hbound := contains_minus hl (contains_times (contains_point 0.7233) (contains_minus hw hd))
  have hlower := hbound.1
  push_cast at hlower
  exact (by exact_mod_cast h.2 : (0 : ℝ) < _).trans_le hlower

theorem thirdTest_sound (i : RationalInterval) (h : thirdTest i = true) (t : ℝ)
    (ht : i.Contains t) :
    0 < Real.log t + 0.155 * Real.log (2 * Real.sqrt 2 - t) -
      0.192829 * (logPrimitive (2 * Real.sqrt 2 - t) - logPrimitive (1.63 - t)) -
      0.224 * (logPrimitive (2 * Real.sqrt 2 - t) - logPrimitive (1.919 - t)) := by
  simp only [thirdTest, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd := contains_minus contains_twiceSqrt ht
  have hw := contains_autoPrimitive (n := 10) hd
  have h₁ := contains_autoPrimitive (n := 10) (contains_minus (contains_point 1.63) ht)
  have h₂ := contains_autoPrimitive (n := 10) (contains_minus (contains_point 1.919) ht)
  have hl := contains_autoLog (n := 10) ht h.1.1
  have ha := contains_times (contains_point 0.155) (contains_autoLog (n := 10) hd h.1.2)
  have hbound := contains_minus
    (contains_minus (contains_plus hl ha) (contains_times (contains_point 0.192829) (contains_minus hw h₁)))
    (contains_times (contains_point 0.224) (contains_minus hw h₂))
  have hlower := hbound.1
  push_cast at hlower
  exact (by exact_mod_cast h.2 : (0 : ℝ) < _).trans_le hlower

end PolynomialSublevel
