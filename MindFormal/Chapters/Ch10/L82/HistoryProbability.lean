import MindFormal.Chapters.Ch10.L82.HistoryMargin

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The quantitative probability and majority consequences of LM1.6.
These support results retain the source's explicit complete enclosure and
never turn a positive failure bound into an exceptionless rule. -/
namespace MindFormal.Logic.L82
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration

theorem margin_exponent {nu G : ℝ} (hnu : 0 < nu) (hG : G ≠ 0)
    {t : ℝ≥0} (ht : 0 < t) (c : ℝ) :
    -(Real.exp (nu*t)*c/2)^2/(2*activityEnergy nu G t) =
      -nu*c^2/(4*G^2*(1-Real.exp (-2*nu*t))) := by
  have hE : 0 < Real.exp (2*nu*t) := Real.exp_pos _
  have hEm : Real.exp (2*nu*t)-1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have hpow : Real.exp (nu*t)^2=Real.exp (2*nu*t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hinv : Real.exp (-2*nu*t)=(Real.exp (2*nu*t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  unfold activityEnergy
  rw [div_pow,mul_pow,hpow,hinv]
  field_simp [hnu.ne',hG,hE.ne',hEm]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- This lower bound requires no independence and no measurable-set
shortcut: even the outer measures of complementary events cover one. -/
theorem probability_lower_of_complement [IsProbabilityMeasure μ]
    {A : Set Ω} {ε : ℝ} (h : μ.real Aᶜ ≤ ε) : 1-ε ≤ μ.real A := by
  have hu := measureReal_union_le (μ := μ) A Aᶜ
  simp only [union_compl_self,measureReal_def,measure_univ,ENNReal.toReal_one] at hu
  change (μ Aᶜ).toReal ≤ ε at h
  change 1-ε ≤ (μ A).toReal
  linarith

theorem probability_majority_of_disagreement [IsProbabilityMeasure μ]
    (a : Ω → ℝ) (reference bar : ℝ) {ε : ℝ}
    (h : μ.real {ω | ¬ (bar ≤ a ω ↔ bar ≤ reference)} ≤ ε) (hε : ε < 1/2) :
    (1/2 < μ.real {ω | bar ≤ a ω} ↔ bar ≤ reference) ∧
      1/2-ε ≤ |μ.real {ω | bar ≤ a ω}-1/2| := by
  by_cases hr : bar ≤ reference
  · have hc : {ω | ¬ (bar ≤ a ω ↔ bar ≤ reference)} = {ω | bar ≤ a ω}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq,mem_compl_iff,iff_true,hr]
    rw [hc] at h
    have hl := probability_lower_of_complement h
    have hm : 1/2 < μ.real {ω | bar ≤ a ω} := by linarith
    constructor
    · exact ⟨fun _ ↦ hr,fun _ ↦ hm⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hm.le)]
      linarith
  · have hc : {ω | ¬ (bar ≤ a ω ↔ bar ≤ reference)} = {ω | bar ≤ a ω} := by
      ext ω
      simp only [mem_ofPred_eq,hr,iff_false,not_not]
    rw [hc] at h
    have hm : μ.real {ω | bar ≤ a ω} < 1/2 := h.trans_lt hε
    constructor
    · exact ⟨fun h' ↦ (not_lt_of_ge hm.le h').elim,fun h' ↦ (hr h').elim⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hm.le)]
      linarith

/-- Exact equality at the probability bar is off. This is distinct from
D7's equality-on activity event. -/
theorem majority_tie_off (p : ℝ) (hp : p=1/2) : ¬ (1/2<p) := by
  rw [hp]
  exact lt_irrefl _

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- The source exponent, with adapted loading and the complete native
enclosure, at a positive read and nonzero activity-loading allowance. -/
theorem own_source_probability_bound
    (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (referenceTarget : ℝ → ℝ)
    (hreference : IntervalIntegrable referenceTarget volume 0 (E.horizon:ℝ))
    (referenceStart : ℝ) (hstartRef : 0 ≤ referenceStart)
    (htargetRef : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),0 ≤ referenceTarget s)
    (d : ℝ → ℝ) (hd : IntervalIntegrable d volume 0 (E.horizon:ℝ))
    (hn : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),0 ≤ d s)
    (t : HorizonTime (E.horizon:ℝ)) (ht : 0 < (t:ℝ))
    {d0 bar G εenv : ℝ} (hd0 : 0 ≤ d0) (hne : G ≠ 0)
    (hG : ∀ z ∈ instanceArgumentDomain,
      ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ G^2)
    (A : Set Ω) (hmass : E.ground.μ.real Aᶜ ≤ εenv)
    (henv : ∀ᵐ ω ∂E.ground.μ,ω ∈ A →
      |mindActivity (E.start.state ω).val i-referenceStart| ≤ d0 ∧
      ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),
        |ownCompleteTarget E i ω s-referenceTarget s| ≤ d s)
    (hgap : historyBudget E.mind.activity.ν d0 d t <
      |referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
        referenceTarget hreference t-bar|) :
    let r := referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
      referenceTarget hreference t
    E.ground.μ.real (readDisagreement E i t bar r) ≤ min 1 (εenv+
      2*Real.exp (-E.mind.activity.ν*(|r-bar|-historyBudget E.mind.activity.ν d0 d t)^2/
        (4*G^2*(1-Real.exp (-2*E.mind.activity.ν*t))))) := by
  have := E.ground.probability
  have htt : 0 < (t:ℝ).toNNReal := Real.toNNReal_pos.mpr ht
  have hV := activityEnergy_positive E.mind.activity.ν_pos hne htt
  have hb := own_disagreement_bound E i referenceTarget hreference referenceStart
    hstartRef htargetRef d hd hn t hd0 hG hV A hmass henv hgap
  dsimp only at hb ⊢
  have he := margin_exponent E.mind.activity.ν_pos hne htt
    (|referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
      referenceTarget hreference t-bar|-historyBudget E.mind.activity.ν d0 d t)
  simp only [Real.coe_toNNReal _ t.property.1] at he
  rw [he] at hb
  exact le_min measureReal_le_one hb

/-- With a zero activity-loading allowance the only failure price is the
complete enclosure event. The native histories and adapted other writers
are retained; no zero denominator is evaluated. -/
theorem own_zero_loading_probability_bound
    (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (referenceTarget : ℝ → ℝ)
    (hreference : IntervalIntegrable referenceTarget volume 0 (E.horizon:ℝ))
    (referenceStart : ℝ) (hstartRef : 0 ≤ referenceStart)
    (htargetRef : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),0 ≤ referenceTarget s)
    (d : ℝ → ℝ) (hd : IntervalIntegrable d volume 0 (E.horizon:ℝ))
    (hn : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),0 ≤ d s)
    (t : HorizonTime (E.horizon:ℝ)) {d0 bar εenv : ℝ} (hd0 : 0 ≤ d0)
    (hG : ∀ z ∈ instanceArgumentDomain,
      ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ (0:ℝ)^2)
    (A : Set Ω) (hmass : E.ground.μ.real Aᶜ ≤ εenv)
    (henv : ∀ᵐ ω ∂E.ground.μ,ω ∈ A →
      |mindActivity (E.start.state ω).val i-referenceStart| ≤ d0 ∧
      ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),
        |ownCompleteTarget E i ω s-referenceTarget s| ≤ d s)
    (hgap : historyBudget E.mind.activity.ν d0 d t <
      |referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
        referenceTarget hreference t-bar|) :
    E.ground.μ.real (readDisagreement E i t bar
      (referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
        referenceTarget hreference t)) ≤ min 1 εenv := by
  have := E.ground.probability
  apply le_min measureReal_le_one
  apply le_trans _ hmass
  apply ENNReal.toReal_mono (measure_ne_top E.ground.μ Aᶜ)
  apply measure_mono_ae
  have htH : (t:ℝ).toNNReal ≤ E.horizon := Real.toNNReal_le_iff_le_coe.mpr t.property.2
  filter_upwards [henv,own_weighted_zero E i hG _ htH,
    own_disagreement_implies_excursion E i referenceTarget hreference referenceStart
      hstartRef htargetRef d hd hn t hd0] with ω he hz hi hw hA
  obtain ⟨s,hs,hb⟩ := hi (he hA).1 (he hA).2 hw
  rw [hz s hs,abs_zero] at hb
  have hpos : 0 < Real.exp (E.mind.activity.ν*t)*
      (|referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
        referenceTarget hreference t-bar|-historyBudget E.mind.activity.ν d0 d t)/2 :=
    div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hgap)) (by norm_num)
  exact (not_le_of_gt hpos) hb

end
end MindFormal.Logic.L82
