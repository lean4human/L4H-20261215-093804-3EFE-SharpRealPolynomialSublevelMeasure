import VolumeCriterion
import QuadraticLower

open Set MeasureTheory Polynomial
open scoped ENNReal

noncomputable section

namespace PolynomialSublevel

private theorem closedSublevel_subset {f : ℝ[X]} (hm : f.Monic) (hn : f ≠ 1)
    (hc : f.roots.card = f.natDegree)
    (hroots : ∀ t ∈ f.roots, t ∈ Icc (-1 : ℝ) 1) :
    {x : ℝ | |f.eval x| ≤ 1} ⊆ Icc (-2 : ℝ) 2 := by
  have hnotempty : f.roots ≠ 0 := by
    intro hz
    apply hn
    simpa [hz] using (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc).symm
  intro x hx
  change |f.eval x| ≤ 1 at hx
  by_contra! hout
  have hdist (t : ℝ) (ht : t ∈ f.roots) : 1 < |x - t| := by
    rcases lt_or_ge x (-2) with hleft | hleft
    · have ht₁ := (hroots t ht).1
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hright : 2 < x := lt_of_not_ge (fun hx₂ => hout ⟨hleft, hx₂⟩)
      have ht₁ := (hroots t ht).2
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hprod (roots : Multiset ℝ) (h : ∀ t ∈ roots, 1 < |x - t|) :
      1 ≤ |(roots.map fun t => x - t).prod| ∧
        (roots ≠ 0 → 1 < |(roots.map fun t => x - t).prod|) := by
    induction roots using Multiset.induction with
    | empty => simp
    | cons a roots ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, abs_mul]
      have ha := h a (by simp)
      have htail := (ih (fun t ht => h t (Multiset.mem_cons_of_mem ht))).1
      have hm := one_lt_mul_of_lt_of_le ha htail
      exact ⟨hm.le, fun _ => hm⟩
  rw [evaluation_product hm hc] at hx
  exact hx.not_gt ((hprod f.roots hdist).2 hnotempty)

private theorem abs_product_negated (roots : Multiset ℝ) (x : ℝ) :
    |(roots.map fun t => x - -t).prod| = |(roots.map fun t => -x - t).prod| := by
  induction roots using Multiset.induction with
  | empty => simp
  | cons t roots ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, abs_mul, ih]
    rw [show x - -t = -(-x - t) by ring, abs_neg]

private theorem reflection {f : ℝ[X]} (hm : f.Monic) (hn : f ≠ 1)
    (hc : f.roots.card = f.natDegree)
    (hroots : ∀ t ∈ f.roots, t ∈ Icc (-1 : ℝ) 1) :
    ∃ g : ℝ[X], g.Monic ∧ g ≠ 1 ∧ g.roots.card = g.natDegree ∧
      (∀ t ∈ g.roots, t ∈ Icc (-1 : ℝ) 1) ∧ ∀ x, |g.eval x| = |f.eval (-x)| := by
  let roots := f.roots.map Neg.neg
  let g : ℝ[X] := (roots.map fun t => X - C t).prod
  have hroot : g.roots = roots := roots_multiset_prod_X_sub_C _
  have hg : g.Monic := monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hgc : g.roots.card = g.natDegree := by
    rw [hroot]
    exact (natDegree_multiset_prod_X_sub_C_eq_card _).symm
  have hgn : g ≠ 1 := by
    intro h1
    have hz : roots.card = 0 := by
      have hz : roots.card = g.natDegree := hroot ▸ hgc
      simpa only [h1, natDegree_one] using hz
    have hzero : f.roots = 0 := by
      apply Multiset.card_eq_zero.mp
      simpa [roots] using hz
    apply hn
    simpa [hzero] using (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc).symm
  refine ⟨g, hg, hgn, hgc, ?_, ?_⟩
  · intro t ht
    rw [hroot] at ht
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp ht
    have h := hroots u hu
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · intro x
    rw [evaluation_product hg hgc, hroot, evaluation_product hm hc]
    simpa [roots, Multiset.map_map, Function.comp_def] using abs_product_negated f.roots x

def SharpCertificate (p : ℝ) : Prop :=
  ∃ l₁ l₂ w c₁ c₂ : ℝ,
    -1 ≤ l₁ ∧ l₁ ≤ p + 2 * Real.sqrt 2 ∧ -1 ≤ l₂ ∧ l₂ ≤ p + 2 * Real.sqrt 2 ∧
      0 ≤ w ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ (0 < w → 1 < p + 2 * Real.sqrt 2) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, 0 < Real.log (p - t) +
          w * Real.log (p + 2 * Real.sqrt 2 - t) +
          c₁ * (∫ x in l₁..(p + 2 * Real.sqrt 2), Real.log (x - t)) +
          c₂ * (∫ x in l₂..(p + 2 * Real.sqrt 2), Real.log (x - t))

private theorem no_left_exterior {f : ℝ[X]} (hm : f.Monic) (hn : f ≠ 1)
    (hc : f.roots.card = f.natDegree)
    (hroots : ∀ t ∈ f.roots, t ∈ Icc (-1 : ℝ) 1)
    (hcert : ∀ p ∈ Ico (-2 : ℝ) (-Real.sqrt 2), SharpCertificate p)
    (hv : 2 * Real.sqrt 2 < volume.real {x : ℝ | |f.eval x| ≤ 1}) :
    ∀ x : ℝ, |f.eval x| ≤ 1 → -Real.sqrt 2 ≤ x := by
  let E := {x : ℝ | |f.eval x| ≤ 1}
  have hsub : E ⊆ Icc (-2 : ℝ) 2 := closedSublevel_subset hm hn hc hroots
  have hE : IsClosed E := isClosed_le (by fun_prop) continuous_const
  intro x hx
  by_contra! hx'
  have hbelow : BddBelow E := ⟨-2, fun _ ht => (hsub ht).1⟩
  let p := sInf E
  have hpE : p ∈ E := hE.csInf_mem ⟨x, hx⟩ hbelow
  have hp : p ∈ Ico (-2 : ℝ) (-Real.sqrt 2) := ⟨(hsub hpE).1, (csInf_le hbelow hx).trans_lt hx'⟩
  have hs : 1 < Real.sqrt 2 := by
    have hsq := Real.sq_sqrt (show (2 : ℝ) ≥ 0 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hpa : p < -1 := by linarith [hp.2]
  have hab : -1 < p + 2 * Real.sqrt 2 := by linarith [hp.1]
  have hsplit : E ⊆ Icc p (-1) ∪ (E ∩ Ioc (-1) 2) := by
    intro y hy
    rcases le_or_gt y (-1) with hy₁ | hy₁
    · exact Or.inl ⟨csInf_le hbelow hy, hy₁⟩
    · exact Or.inr ⟨hy, hy₁, (hsub hy).2⟩
  have hbound₁ : volume (Icc p (-1)) ≠ ⊤ := by simp [Real.volume_Icc]
  have hbound₂ : volume (E ∩ Ioc (-1) 2) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (by simp [Real.volume_Ioc])).ne
  have hle : volume.real E ≤ volume.real (Icc p (-1)) + volume.real (E ∩ Ioc (-1) 2) :=
    (measureReal_mono hsplit (measure_union_lt_top hbound₁.lt_top hbound₂.lt_top).ne).trans
      (measureReal_union_le _ _)
  rw [Real.volume_real_Icc_of_le hpa.le] at hle
  have hv' : p + 2 * Real.sqrt 2 - -1 ≤ volume.real (E ∩ Ioc (-1 : ℝ) 2) := by
    change 2 * Real.sqrt 2 < volume.real E at hv
    linarith
  obtain ⟨l₁, l₂, w, c₁, c₂, hl₁, hr₁, hl₂, hr₂, hw, hc₁, hc₂, hpeak, hpos⟩ := hcert p hp
  exact contradict_sublevel_volume hm hn hc hab (by norm_num) hpa hroots hpE hv'
    hl₁ hr₁ hl₂ hr₂ hw hc₁ hc₂ hpeak hpos

theorem sharp_bound_of_certificate
    (hcert : ∀ p ∈ Ico (-2 : ℝ) (-Real.sqrt 2), SharpCertificate p) :

    ((⨆ f : {f : Polynomial ℝ // f.Monic ∧ f ≠ 1 ∧
    (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree},
    volume {x : ℝ | |f.1.eval x| < 1}) = ENNReal.ofReal (2 * Real.sqrt 2)) := by
  refine le_antisymm (iSup_le fun f => ?_) polynomialSublevel_lower
  obtain ⟨f, hm, hn, hf⟩ := f
  change volume {x : ℝ | |f.eval x| < 1} ≤ ENNReal.ofReal (2 * Real.sqrt 2)
  obtain ⟨hc, hroots⟩ := admissible_roots f hf
  let E := {x : ℝ | |f.eval x| ≤ 1}
  have hsub : E ⊆ Icc (-2 : ℝ) 2 := closedSublevel_subset hm hn hc hroots
  have hfinite : volume E ≠ ⊤ := ((measure_mono hsub).trans_lt (by simp [Real.volume_Icc])).ne
  have hE : IsClosed E := isClosed_le (by fun_prop) continuous_const
  have hvol : volume E ≤ ENNReal.ofReal (2 * Real.sqrt 2) := by
    by_contra! hv
    have hv' : 2 * Real.sqrt 2 < volume.real E := by
      have h := ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfinite |>.2 hv
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.sqrt 2), Measure.real] using h
    have hleft := no_left_exterior hm hn hc hroots hcert hv'
    obtain ⟨g, hgm, hgn, hgc, hgr, hreflect⟩ := reflection hm hn hc hroots
    have hE' : {x : ℝ | |g.eval x| ≤ 1} = (fun x : ℝ => -x) ⁻¹' E := by
      ext x
      change (|g.eval x| ≤ 1) ↔ (|f.eval (-x)| ≤ 1)
      rw [hreflect]
    have hvg : 2 * Real.sqrt 2 < volume.real {x : ℝ | |g.eval x| ≤ 1} := by
      rw [hE', Measure.real, (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
        hE.measurableSet.nullMeasurableSet]
      exact hv'
    have hright := no_left_exterior hgm hgn hgc hgr hcert hvg
    have hEsub : E ⊆ Icc (-Real.sqrt 2) (Real.sqrt 2) := by
      intro x hx
      refine ⟨hleft x hx, ?_⟩
      have hx' : |g.eval (-x)| ≤ 1 := by rw [hreflect, neg_neg]; exact hx
      linarith [hright (-x) hx']
    have hlim := measure_mono (μ := (volume : Measure ℝ)) hEsub
    rw [Real.volume_Icc, show Real.sqrt 2 - -Real.sqrt 2 = 2 * Real.sqrt 2 by ring] at hlim
    exact hv.not_ge hlim
  have hstrict : {x : ℝ | |f.eval x| < 1} ⊆ E := by
    intro x hx
    change |f.eval x| ≤ 1
    exact le_of_lt (show |f.eval x| < 1 from hx)
  exact (measure_mono hstrict).trans hvol

end PolynomialSublevel
