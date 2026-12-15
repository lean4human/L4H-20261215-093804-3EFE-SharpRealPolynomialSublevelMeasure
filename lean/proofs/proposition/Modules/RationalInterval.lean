import LogRationalBounds

namespace PolynomialSublevel

structure RationalInterval where
  lo : ℚ
  hi : ℚ

namespace RationalInterval

def point (q : ℚ) : RationalInterval := ⟨q, q⟩
def Contains (i : RationalInterval) (x : ℝ) : Prop := (i.lo : ℝ) ≤ x ∧ x ≤ (i.hi : ℝ)

def plus (i j : RationalInterval) : RationalInterval := ⟨i.lo + j.lo, i.hi + j.hi⟩
def neg (i : RationalInterval) : RationalInterval := ⟨-i.hi, -i.lo⟩
def minus (i j : RationalInterval) : RationalInterval := i.plus j.neg
def times (i j : RationalInterval) : RationalInterval :=
  ⟨min (min (i.lo * j.lo) (i.lo * j.hi)) (min (i.hi * j.lo) (i.hi * j.hi)),
    max (max (i.lo * j.lo) (i.lo * j.hi)) (max (i.hi * j.lo) (i.hi * j.hi))⟩
def hull (i j : RationalInterval) : RationalInterval := ⟨min i.lo j.lo, max i.hi j.hi⟩

theorem contains_point (q : ℚ) : (point q).Contains (q : ℝ) := ⟨le_rfl, le_rfl⟩

theorem contains_plus {i j : RationalInterval} {x y : ℝ}
    (hx : i.Contains x) (hy : j.Contains y) : (i.plus j).Contains (x + y) := by
  simpa only [Contains, plus, Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem contains_neg {i : RationalInterval} {x : ℝ}
    (hx : i.Contains x) : i.neg.Contains (-x) := by
  simpa only [Contains, neg, Rat.cast_neg] using
    And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem contains_minus {i j : RationalInterval} {x y : ℝ}
    (hx : i.Contains x) (hy : j.Contains y) : (i.minus j).Contains (x - y) := by
  exact contains_plus hx (contains_neg hy)

theorem contains_times {i j : RationalInterval} {x y : ℝ}
    (hx : i.Contains x) (hy : j.Contains y) : (i.times j).Contains (x * y) := by
  have h : ∀ (a b c d : ℝ), a ≤ x → x ≤ b → c ≤ y → y ≤ d →
      min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
        x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
    intro a b c d ha hb hc hd
    constructor
    · rcases le_total 0 y with h0 | h0
      · apply le_trans _ (mul_le_mul_of_nonneg_right ha h0)
        apply (min_le_left _ _).trans
        rcases le_total 0 a with hp | hp
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc hp)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd hp)
      · apply le_trans _ (mul_le_mul_of_nonpos_right hb h0)
        apply (min_le_right _ _).trans
        rcases le_total 0 b with hp | hp
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hc hp)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hd hp)
    · rcases le_total 0 y with h0 | h0
      · apply (mul_le_mul_of_nonneg_right hb h0).trans
        apply le_trans _ (le_max_right _ _)
        rcases le_total 0 b with hp | hp
        · exact (mul_le_mul_of_nonneg_left hd hp).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hc hp).trans (le_max_left _ _)
      · apply (mul_le_mul_of_nonpos_right ha h0).trans
        apply le_trans _ (le_max_left _ _)
        rcases le_total 0 a with hp | hp
        · exact (mul_le_mul_of_nonneg_left hd hp).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hc hp).trans (le_max_left _ _)
  simpa only [Contains, times, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using
    h i.lo i.hi j.lo j.hi hx.1 hx.2 hy.1 hy.2

theorem contains_hull_left {i j : RationalInterval} {x : ℝ} (hx : i.Contains x) :
    (i.hull j).Contains x := by
  simpa only [Contains, hull, Rat.cast_min, Rat.cast_max] using
    And.intro ((min_le_left _ (j.lo : ℝ)).trans hx.1) (hx.2.trans (le_max_left _ (j.hi : ℝ)))

theorem contains_hull_right {i j : RationalInterval} {x : ℝ} (hx : j.Contains x) :
    (i.hull j).Contains x := by
  simpa only [Contains, hull, Rat.cast_min, Rat.cast_max] using
    And.intro ((min_le_right (i.lo : ℝ) _).trans hx.1) (hx.2.trans (le_max_right (i.hi : ℝ) _))

def logarithm (i : RationalInterval) (k₁ k₂ : ℤ) (n : ℕ) : RationalInterval :=
  ⟨logScaledLower i.lo k₁ n, logScaledUpper i.hi k₂ n⟩

theorem contains_logarithm {i : RationalInterval} {k₁ k₂ : ℤ} {n : ℕ} {x : ℝ}
    (hx : i.Contains x) (hlo : 0 < i.lo) (hs₁ : 1 ≤ i.lo / (2 : ℚ) ^ k₁)
    (hs₂ : 1 ≤ i.hi / (2 : ℚ) ^ k₂) : (i.logarithm k₁ k₂ n).Contains (Real.log x) := by
  have hp : (0 : ℝ) < (i.lo : ℝ) := by exact_mod_cast hlo
  exact ⟨(log_scaled_bounds hs₁ n).1.trans (Real.log_le_log hp hx.1),
    (Real.log_le_log (hp.trans_le hx.1) hx.2).trans (log_scaled_bounds hs₂ n).2⟩

end RationalInterval

end PolynomialSublevel
