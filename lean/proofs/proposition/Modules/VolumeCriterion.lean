import LogDuality
import VolumeSelection
import LogTransport

open Set MeasureTheory Polynomial
open scoped ENNReal

noncomputable section

namespace PolynomialSublevel

theorem contradict_sublevel_volume {f : ℝ[X]} (hm : f.Monic) (hn : f ≠ 1)
    (hc : f.roots.card = f.natDegree) {a b m T p l₁ l₂ w c₁ c₂ : ℝ}
    (hab : a < b) (ham : a ≤ m) (hpa : p < a)
    (hroots : ∀ t ∈ f.roots, t ∈ Icc a T)
    (hp : |f.eval p| ≤ 1)
    (hv : b - a ≤ volume.real ({x : ℝ | |f.eval x| ≤ 1} ∩ Ioc a m))
    (hl₁ : a ≤ l₁) (hr₁ : l₁ ≤ b) (hl₂ : a ≤ l₂) (hr₂ : l₂ ≤ b)
    (hw : 0 ≤ w) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpeak : 0 < w → T < b)
    (hpos : ∀ t ∈ Icc a T, 0 < Real.log (p - t) + w * Real.log (b - t) +
      c₁ * (∫ x in l₁..b, Real.log (x - t)) +
      c₂ * (∫ x in l₂..b, Real.log (x - t))) : False := by
  let E := {x : ℝ | |f.eval x| ≤ 1}
  have hE : IsClosed E := isClosed_le (by fun_prop) continuous_const
  obtain ⟨φ, hfixed, habove, hexpand, hφE⟩ := volume_expansive_selection hab ham hE hv
  have hstrict : StrictMono φ := by
    intro u v huv
    linarith [hexpand u v huv.le]
  have hmeas : Measurable φ := hstrict.monotone.measurable
  have hfinroots : {x : ℝ | x ∈ f.roots}.Finite := by
    convert f.roots.toFinset.finite_toSet using 1
    ext x
    exact Multiset.mem_toFinset.symm
  let ν₀ := Measure.dirac p
  let νb := ENNReal.ofReal w • Measure.dirac b
  let μ₁ := (volume : Measure ℝ).restrict (Ioc l₁ b)
  let μ₂ := (volume : Measure ℝ).restrict (Ioc l₂ b)
  let ν₁ := ENNReal.ofReal c₁ • μ₁
  let ν₂ := ENNReal.ofReal c₂ • μ₂
  let ν := ν₀ + νb + ν₁ + ν₂
  let good (x : ℝ) := x ∉ f.roots ∧ |f.eval x| ≤ 1
  have hg : MeasurableSet {x | good x} := hfinroots.measurableSet.compl.inter hE.measurableSet
  have hcomp : MeasurableSet {x | good (φ x)} := hmeas hg
  have h₀ : ∀ᵐ x ∂ν₀, good (φ x) := by
    refine (ae_dirac_iff hcomp).2 ?_
    rw [hfixed p hpa.le]
    exact ⟨fun ht => hpa.not_ge (hroots p ht).1, hp⟩
  have hb : ∀ᵐ x ∂νb, good (φ x) := by
    rcases hw.eq_or_lt with rfl | hw'
    · simp [νb]
    refine Measure.ae_smul_measure ((ae_dirac_iff hcomp).2 ?_) _
    refine ⟨fun ht => ?_, (hφE b ⟨hab, le_rfl⟩).1⟩
    exact (hpeak hw').not_ge ((habove b).trans (hroots (φ b) ht).2)
  have hAvoid : ∀ᵐ x ∂(volume : Measure ℝ), φ x ∉ f.roots := by
    apply ae_iff.mpr
    simp only [not_not]
    change volume (φ ⁻¹' {x : ℝ | x ∈ f.roots}) = 0
    exact (hfinroots.preimage hstrict.injective.injOn).measure_zero (volume : Measure ℝ)
  have hinterval (l : ℝ) (hal : a ≤ l) :
      ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioc l b), good (φ x) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := l) (b := b)),
      hAvoid.filter_mono (ae_mono Measure.restrict_le_self)] with x hx hno
    exact ⟨hno, (hφE x ⟨hal.trans_lt hx.1, hx.2⟩).1⟩
  have hsupp : ∀ᵐ x ∂ν.map φ, good x := (ae_map_iff hmeas.aemeasurable hg).2 <| by
    simp only [ν, ae_add_measure_iff]
    exact ⟨⟨⟨h₀, hb⟩, Measure.ae_smul_measure (hinterval l₁ hl₁) _⟩,
      Measure.ae_smul_measure (hinterval l₂ hl₂) _⟩
  have hdata (t : ℝ) (ht : t ∈ Icc a T) :
      Integrable (fun x => Real.log (x - t)) (ν.map φ) ∧
        0 < ∫ x, Real.log (x - t) ∂ν.map φ := by
    obtain ⟨s, hs, hdist⟩ := expansive_preimage_distance φ ht.1
      (fun x hx => hfixed x hx.le) habove hexpand
    obtain ⟨hint₁, hbound₁⟩ :=
      log_integral_of_expansion φ hr₁ hstrict.monotone hdist
    obtain ⟨hint₂, hbound₂⟩ :=
      log_integral_of_expansion φ hr₂ hstrict.monotone hdist
    let g (x : ℝ) := Real.log (x - t)
    let q (x : ℝ) := g (φ x)
    have hgmeas : Measurable g := Real.measurable_log.comp (measurable_id.sub_const t)
    have hint₀ : Integrable q ν₀ := integrable_dirac (by simp)
    have hintb : Integrable q νb := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have hintm₁ : Integrable q μ₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁).1 hint₁
    have hintm₂ : Integrable q μ₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₂).1 hint₂
    have hintν₁ : Integrable q ν₁ := hintm₁.smul_measure ENNReal.ofReal_ne_top
    have hintν₂ : Integrable q ν₂ := hintm₂.smul_measure ENNReal.ofReal_ne_top
    have hintν : Integrable q ν := ((hint₀.add_measure hintb).add_measure hintν₁).add_measure hintν₂
    refine ⟨(integrable_map_measure hgmeas.aestronglyMeasurable hmeas.aemeasurable).2 hintν, ?_⟩
    have hleft : Real.log (p - s) ≤ g (φ p) := by
      have hdistp := hdist p
      have hspos : 0 < |p - s| := abs_pos.mpr (sub_ne_zero.mpr (hpa.trans_le hs.1).ne)
      simpa only [g, Real.log_abs] using Real.log_le_log hspos hdistp
    have hright : w * Real.log (b - s) ≤ w * g (φ b) := by
      rcases hw.eq_or_lt with rfl | hw'
      · simp
      have hdpos : 0 < |b - s| := abs_pos.mpr (sub_ne_zero.mpr
        (hs.2.trans_lt (ht.2.trans_lt (hpeak hw'))).ne')
      have hdlog := Real.log_le_log hdpos (hdist b)
      exact mul_le_mul_of_nonneg_left (by simpa only [g, Real.log_abs] using hdlog) hw
    change 0 < ∫ x, g x ∂ν.map φ
    rw [integral_map hmeas.aemeasurable hgmeas.aestronglyMeasurable]
    change 0 < ∫ x, q x ∂ν
    change 0 < ∫ x, q x ∂(ν₀ + νb + ν₁ + ν₂)
    rw [integral_add_measure ((hint₀.add_measure hintb).add_measure hintν₁) hintν₂,
      integral_add_measure (hint₀.add_measure hintb) hintν₁, integral_add_measure hint₀ hintb]
    simp only [ν₀, νb, ν₁, ν₂, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hw,
      ENNReal.toReal_ofReal hc₁, ENNReal.toReal_ofReal hc₂, smul_eq_mul]
    rw [← intervalIntegral.integral_of_le hr₁, ← intervalIntegral.integral_of_le hr₂]
    have hmul₁ := mul_le_mul_of_nonneg_left hbound₁ hc₁
    have hmul₂ := mul_le_mul_of_nonneg_left hbound₂ hc₂
    change 0 < Real.log (φ p - t) + w * Real.log (φ b - t) +
      c₁ * (∫ x in l₁..b, Real.log (φ x - t)) +
      c₂ * (∫ x in l₂..b, Real.log (φ x - t))
    dsimp [g] at hleft hright
    exact (hpos s ⟨hs.1, hs.2.trans ht.2⟩).trans_le (by linarith)
  exact no_positive_log_test_measure (ν.map φ) hm hn hc hsupp
    (fun t ht => (hdata t (hroots t ht)).1) (fun t ht => (hdata t (hroots t ht)).2)

end PolynomialSublevel
