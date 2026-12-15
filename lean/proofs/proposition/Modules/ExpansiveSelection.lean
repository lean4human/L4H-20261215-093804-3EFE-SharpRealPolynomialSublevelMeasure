import ExpansiveDistance

open Set

namespace PolynomialSublevel

theorem exists_expansive_selection {E : Set ℝ} {a b m : ℝ} (hab : a < b)
    (ham : a ≤ m) {F : ℝ → ℝ} (hcont : Continuous F) (hFa : F a = a)
    (hFb : b ≤ F m) (hmono : MonotoneOn F (Icc a m))
    (hstep : ∀ ⦃u v⦄, u ∈ Icc a m → v ∈ Icc a m → u ≤ v → F v - F u ≤ v - u)
    (hgap : ∀ x ∈ Ioc a m, x ∉ E →
      ∃ y ∈ Icc a m, y < x ∧ F y = F x) :
    ∃ φ : ℝ → ℝ,
      (∀ s ≤ a, φ s = s) ∧
      (∀ s, s ≤ φ s) ∧
      (∀ u v, u ≤ v → v - u ≤ φ v - φ u) ∧
      (∀ s ∈ Ioc a b, φ s ∈ E ∧ φ s ∈ Ioc a m) := by
  let fiber (s : ℝ) := Icc a m ∩ F ⁻¹' {s}
  let ψ (s : ℝ) := sInf (fiber s)
  have hψ (s : ℝ) (hs : s ∈ Icc a b) : ψ s ∈ fiber s := by
    have hnonempty : (fiber s).Nonempty := by
      have hrange : s ∈ Icc (F a) (F m) := ⟨hFa.le.trans hs.1, hs.2.trans hFb⟩
      obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc ham hcont.continuousOn hrange
      exact ⟨x, hx, hFx⟩
    have hclosed : IsClosed (fiber s) := isClosed_Icc.inter (isClosed_singleton.preimage hcont)
    exact hclosed.csInf_mem hnonempty ⟨a, fun _ h => h.1.1⟩
  have hψF (s : ℝ) (hs : s ∈ Icc a b) : F (ψ s) = s := (hψ s hs).2
  have hψle (s : ℝ) (hs : s ∈ Icc a b) : s ≤ ψ s := by
    have h := hstep (show a ∈ Icc a m from ⟨le_rfl, ham⟩) (hψ s hs).1 (hψ s hs).1.1
    rw [hFa, hψF s hs] at h
    linarith
  have hψmono : MonotoneOn ψ (Icc a b) := by
    intro u hu v hv huv
    rcases huv.eq_or_lt with rfl | huv
    · rfl
    · by_contra! h
      have hF := hmono (hψ v hv).1 (hψ u hu).1 h.le
      rw [hψF u hu, hψF v hv] at hF
      exact huv.not_ge hF
  have hψexpand {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
      v - u ≤ ψ v - ψ u := by
    simpa only [hψF u hu, hψF v hv] using
      hstep (hψ u hu).1 (hψ v hv).1 (hψmono hu hv huv)
  have hψE (s : ℝ) (hs : s ∈ Ioc a b) : ψ s ∈ E ∧ ψ s ∈ Ioc a m := by
    have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    have hmem : ψ s ∈ Ioc a m := ⟨hs.1.trans_le (hψle s hs'), (hψ s hs').1.2⟩
    refine ⟨?_, hmem⟩
    by_contra! hout
    obtain ⟨y, hym, hy, hFy⟩ := hgap (ψ s) hmem hout
    have hmin : ψ s ≤ y := csInf_le ⟨a, fun _ h => h.1.1⟩
      (show y ∈ fiber s from ⟨hym, hFy.trans (hψF s hs')⟩)
    exact hy.not_ge hmin
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  let φ (s : ℝ) := if s ≤ a then s else if s ≤ b then ψ s else ψ b + (s - b)
  have hfixed (s : ℝ) (hs : s ≤ a) : φ s = s := ite_eq_left hs
  have hinside (s : ℝ) (hs : s ∈ Ioc a b) : φ s = ψ s := by simp [φ, hs.1.not_ge, hs.2]
  have habove (s : ℝ) : s ≤ φ s := by
    rcases le_or_gt s a with hsa | has
    · rw [hfixed s hsa]
    rcases le_or_gt s b with hsb | hbs
    · rw [hinside s ⟨has, hsb⟩]
      exact hψle s ⟨has.le, hsb⟩
    · simp only [φ, ite_eq_right has.not_ge, ite_eq_right hbs.not_ge]
      linarith [hψle b hb]
  refine ⟨φ, hfixed, habove, ?_, ?_⟩
  · intro u v huv
    rcases le_or_gt u a with hua | hau
    · rw [hfixed u hua]
      linarith [habove v]
    have hav := hau.trans_le huv
    rcases le_or_gt v b with hvb | hbv
    · have hub := huv.trans hvb
      rw [hinside u ⟨hau, hub⟩, hinside v ⟨hav, hvb⟩]
      exact hψexpand ⟨hau.le, hub⟩ ⟨hav.le, hvb⟩ huv
    rw [show φ v = ψ b + (v - b) by simp [φ, hav.not_ge, hbv.not_ge]]
    rcases le_or_gt u b with hub | hbu
    · rw [hinside u ⟨hau, hub⟩]
      linarith [hψexpand ⟨hau.le, hub⟩ hb hub]
    · simp [φ, hau.not_ge, hbu.not_ge]
  · intro s hs
    rw [hinside s hs]
    exact hψE s hs

end PolynomialSublevel
