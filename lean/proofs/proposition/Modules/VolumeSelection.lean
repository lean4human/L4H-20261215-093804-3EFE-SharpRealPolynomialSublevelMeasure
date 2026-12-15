import ExpansiveSelection

open Set MeasureTheory

namespace PolynomialSublevel

theorem volume_expansive_selection {E : Set ℝ} {a b m : ℝ} (hab : a < b)
    (ham : a ≤ m) (hclosed : IsClosed E)
    (hvolume : b - a ≤ volume.real (E ∩ Ioc a m)) :
    ∃ φ : ℝ → ℝ,
      (∀ s ≤ a, φ s = s) ∧
      (∀ s, s ≤ φ s) ∧
      (∀ u v, u ≤ v → v - u ≤ φ v - φ u) ∧
      (∀ s ∈ Ioc a b, φ s ∈ E ∧ φ s ∈ Ioc a m) := by
  let F (x : ℝ) := a + volume.real (E ∩ Ioc a x)
  have hfinite (u v : ℝ) : volume (Ioc u v) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hfiniteInter (u v : ℝ) : volume (E ∩ Ioc u v) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt (hfinite u v).lt_top).ne
  have hdiff {u v : ℝ} (huv : u ≤ v) :
      F v - F u = volume.real (E ∩ Ioc (max a u) v) := by
    have hsplit : (E ∩ Ioc a u) ∪ (E ∩ Ioc (max a u) v) = E ∩ Ioc a v := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_Ioc, max_lt_iff]
      constructor
      · rintro (⟨he, ha, hu⟩ | ⟨he, ⟨ha, _⟩, hv⟩)
        · exact ⟨he, ha, hu.trans huv⟩
        · exact ⟨he, ha, hv⟩
      · rintro ⟨he, ha, hv⟩
        obtain hu | hu := le_or_gt x u
        · exact Or.inl ⟨he, ha, hu⟩
        · exact Or.inr ⟨he, ⟨ha, hu⟩, hv⟩
    have hdisj : Disjoint (E ∩ Ioc a u) (E ∩ Ioc (max a u) v) := by
      refine disjoint_left.mpr (fun x hx hy => ?_)
      exact ((le_max_right a u).trans_lt hy.2.1).not_ge hx.2.2
    have hμ := measureReal_union (μ := (volume : Measure ℝ)) hdisj
      (hclosed.measurableSet.inter measurableSet_Ioc)
      (hfiniteInter a u) (hfiniteInter (max a u) v)
    rw [hsplit] at hμ
    dsimp [F]
    linarith
  have hmono : Monotone F := by
    intro u v huv
    have h := hdiff huv
    linarith [measureReal_nonneg (μ := (volume : Measure ℝ)) (s := E ∩ Ioc (max a u) v)]
  have hstep (u v : ℝ) (huv : u ≤ v) : F v - F u ≤ v - u := by
    rw [hdiff huv]
    calc
      _ ≤ volume.real (Ioc u v) := measureReal_mono (fun x hx =>
        ⟨(le_max_right a u).trans_lt hx.2.1, hx.2.2⟩) (hfinite u v)
      _ = _ := Real.volume_real_Ioc_of_le huv
  have hcont : Continuous F := by
    have hlip : LipschitzWith 1 F := by
      apply LipschitzWith.of_dist_le_mul
      intro u v
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rcases le_total u v with huv | hvu
      · rw [abs_of_nonpos (sub_nonpos.mpr (hmono huv)), abs_of_nonpos (sub_nonpos.mpr huv)]
        linarith [hstep u v huv]
      · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hvu)), abs_of_nonneg (sub_nonneg.mpr hvu)]
        exact hstep v u hvu
    exact hlip.continuous
  refine exists_expansive_selection hab ham hcont (by simp [F]) (by dsimp [F]; linarith)
    (hmono.monotoneOn _) (fun {_ _} _ _ h => hstep _ _ h) ?_
  intro x hx hout
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl x hout
  let y := max a (x - ε / 2)
  have hyx : y < x := max_lt_iff.mpr ⟨hx.1, by linarith⟩
  have hay : a ≤ y := le_max_left _ _
  have hgap : E ∩ Ioc (max a y) x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzy : x - ε / 2 < z :=
      (le_max_right a (x - ε / 2)).trans_lt ((le_max_right a y).trans_lt hz.2.1)
    have hzx : z ≤ x := hz.2.2
    have hzr : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hzx)]
      linarith
    exact (hball hzr) hz.1
  have hsame := hdiff hyx.le
  rw [hgap, measureReal_empty, sub_eq_zero] at hsame
  exact ⟨y, ⟨hay, hyx.le.trans hx.2⟩, hyx, hsame.symm⟩

end PolynomialSublevel
