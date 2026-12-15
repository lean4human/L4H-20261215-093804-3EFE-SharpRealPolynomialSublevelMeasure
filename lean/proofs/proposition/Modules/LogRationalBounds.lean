import Mathlib

open Finset

namespace PolynomialSublevel

def logLower (x : ℚ) (n : ℕ) : ℚ :=
  2 * ∑ i ∈ range n, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1)

def logUpper (x : ℚ) (n : ℕ) : ℚ :=
  logLower x n +
    2 * (((x - 1) / (x + 1)) ^ (2 * n + 1) / (1 - ((x - 1) / (x + 1)) ^ 2))

theorem log_rational_bounds {x : ℚ} (hx : 1 ≤ x) (n : ℕ) :
    ((logLower x n : ℚ) : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ ((logUpper x n : ℚ) : ℝ) := by
  let y : ℝ := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hden : 0 < (x : ℝ) + 1 := by linarith
  have hy₀ : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx') hden.le
  have hy₁ : y < 1 := (div_lt_one hden).2 (by linarith)
  have heq : (1 + y) / (1 - y) = x := by
    have hne : 1 - y ≠ 0 := by linarith
    apply (div_eq_iff hne).2
    dsimp [y]
    field_simp
    ring
  have hl := Real.sum_range_le_log_div hy₀ hy₁ n
  have hu := Real.log_div_le_sum_range_add hy₀ hy₁ n
  rw [heq] at hl hu
  have hlower : ((logLower x n : ℚ) : ℝ) =
      2 * ∑ i ∈ range n, y ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    simp only [logLower, y, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
  have hupper : ((logUpper x n : ℚ) : ℝ) =
      ((logLower x n : ℚ) : ℝ) + 2 * (y ^ (2 * n + 1) / (1 - y ^ 2)) := by
    simp only [logUpper, y, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div,
      Rat.cast_pow, Rat.cast_sub, Rat.cast_one]
  rw [hupper, hlower]
  exact ⟨by linarith, by linarith⟩


def logScaledLower (x : ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  let y := x / (2 : ℚ) ^ k
  logLower y n + (k : ℚ) * (if 0 ≤ k then logLower 2 n else logUpper 2 n)

def logScaledUpper (x : ℚ) (k : ℤ) (n : ℕ) : ℚ :=
  let y := x / (2 : ℚ) ^ k
  logUpper y n + (k : ℚ) * (if 0 ≤ k then logUpper 2 n else logLower 2 n)

theorem log_scaled_bounds {x : ℚ} {k : ℤ} (hx : 1 ≤ x / (2 : ℚ) ^ k) (n : ℕ) :
    (logScaledLower x k n : ℝ) ≤ Real.log (x : ℝ) ∧
      Real.log (x : ℝ) ≤ (logScaledUpper x k n : ℝ) := by
  let y : ℚ := x / (2 : ℚ) ^ k
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hy : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hx
  have hprod : (y : ℝ) * (2 : ℝ) ^ k = (x : ℝ) := by
    rw [show (y : ℝ) = (x : ℝ) / (2 : ℝ) ^ k by dsimp [y]; push_cast; rfl]
    exact div_mul_cancel₀ _ hpow.ne'
  have hlog : Real.log (x : ℝ) = Real.log (y : ℝ) + (k : ℝ) * Real.log 2 := by
    rw [← hprod, Real.log_mul (by linarith : (y : ℝ) ≠ 0) hpow.ne', Real.log_zpow]
  obtain ⟨hyl, hyu⟩ := log_rational_bounds hx n
  obtain ⟨h₂l, h₂u⟩ := log_rational_bounds (show (1 : ℚ) ≤ 2 by norm_num) n
  push_cast at h₂l h₂u
  rw [hlog]
  by_cases hk : 0 ≤ k
  · have hkr : (0 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [logScaledLower, logScaledUpper, ite_eq_left hk, Rat.cast_add, Rat.cast_mul,
      Rat.cast_intCast]
    exact ⟨add_le_add hyl (mul_le_mul_of_nonneg_left h₂l hkr),
      add_le_add hyu (mul_le_mul_of_nonneg_left h₂u hkr)⟩
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    simp only [logScaledLower, logScaledUpper, ite_eq_right hk, Rat.cast_add, Rat.cast_mul,
      Rat.cast_intCast]
    exact ⟨add_le_add hyl (mul_le_mul_of_nonpos_left h₂u hkr),
      add_le_add hyu (mul_le_mul_of_nonpos_left h₂l hkr)⟩

end PolynomialSublevel
