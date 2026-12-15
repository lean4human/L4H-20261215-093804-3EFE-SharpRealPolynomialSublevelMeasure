import Mathlib

namespace PolynomialSublevel

theorem expansive_preimage_distance (φ : ℝ → ℝ) {a t : ℝ} (hat : a ≤ t)
    (hfixed : ∀ s < a, φ s = s) (habove : ∀ s, s ≤ φ s)
    (hexpand : ∀ s s', s ≤ s' → s' - s ≤ φ s' - φ s) :
    ∃ c ∈ Set.Icc a t, ∀ s, |s - c| ≤ |φ s - t| := by
  let lower := {s : ℝ | φ s ≤ t}
  have hn : lower.Nonempty := ⟨a - 1, by
    change φ (a - 1) ≤ t
    rw [hfixed (a - 1) (by linarith)]
    linarith⟩
  have hb : BddAbove lower := ⟨t, fun s hs => (habove s).trans hs⟩
  let c := sSup lower
  have hac : a ≤ c := by
    by_contra! h
    obtain ⟨s, hcs, hsa⟩ := exists_between h
    have hs : s ∈ lower := by
      change φ s ≤ t
      rw [hfixed s hsa]
      exact hsa.le.trans hat
    exact hcs.not_ge (le_csSup hb hs)
  have hct : c ≤ t := csSup_le hn (fun s hs => (habove s).trans hs)
  refine ⟨c, ⟨hac, hct⟩, fun s => ?_⟩
  rcases lt_trichotomy s c with hsc | rfl | hcs
  · obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup hn hsc
    have hst : φ s ≤ t := by
      change φ r ≤ t at hr
      linarith [hexpand s r hsr.le]
    have hbound : c ≤ s + (t - φ s) := by
      apply csSup_le hn
      intro u hu
      change φ u ≤ t at hu
      rcases le_total s u with hsu | hus
      · linarith [hexpand s u hsu]
      · linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hsc.le), abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith
  · simp
  · have hφ (r : ℝ) (hr : c < r) : t < φ r := by
      by_contra! hh
      exact hr.not_ge (le_csSup hb (show r ∈ lower from hh))
    have hbound : s - (φ s - t) ≤ c := by
      by_contra! h
      obtain ⟨r, hr, hmin⟩ := exists_between (lt_min hcs h)
      have hrs : r < s := hmin.trans_le (min_le_left _ _)
      have hrd : r < s - (φ s - t) := hmin.trans_le (min_le_right _ _)
      linarith [hφ r hr, hexpand r s hrs.le]
    rw [abs_of_nonneg (sub_nonneg.mpr hcs.le), abs_of_nonneg (sub_nonneg.mpr (hφ s hcs).le)]
    linarith

end PolynomialSublevel
