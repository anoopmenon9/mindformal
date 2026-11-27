import MindFormal.Run.A881RecallReports.LearnedDetail

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A881RecallReports
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds GivenCompleteHistory
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

structure DetailData (a : A) (e d c : Fin (N a)) (H : ℝ≥0) where
  k : ℕ
  s : ℝ≥0
  h : ℝ
  eb : ℝ
  dT : ℝ
  b : ℝ
  J₀ : ℝ
  Xc : ℝ
  Jcmp : Ω → Fin (N a) → ℝ
  helo : (E.normal.range a).lower (.inr (.inl e)) = some 0
  heup : (E.normal.range a).upper (.inr (.inl e)) = none
  hdlo : (E.normal.range a).lower (.inr (.inl d)) = some 0
  hdup : (E.normal.range a).upper (.inr (.inl d)) = none
  hh : 0 < h
  hH : (s : ℝ) + h ≤ H
  hb : 0 ≤ b

def DetailData.signal (a : A) (e d c : Fin (N a)) (H : ℝ≥0)
    (D : DetailData E a e d c H) (ω : Ω) : ℝ :=
  detailGain E a D.h D.Xc (pool (E.observed.member a).activity.σ (D.Jcmp ω)) *
    (mindRelation (E.observed.path a D.s ω) e c - mindRelation (E.observed.path a D.s ω) d c)

structure DetailLearningData (a : A) (e d c : Fin (N a)) (H : ℝ≥0)
    extends DetailData E a e d c H where
  kw : ℕ
  episodes : Set ℝ
  measurable_episodes : MeasurableSet episodes
  aLo : ℝ
  pLo : ℝ
  pHi : ℝ
  wHi : ℝ
  error : ℝ
  prediction : ℝ
  inactive : ℝ
  mLo : ℝ
  gaps : ℝ
  be : ℝ
  bd : ℝ

def DetailLearningData.lower (a : A) (e d c : Fin (N a)) (H : ℝ≥0)
    (D : DetailLearningData E a e d c H) (ω : Ω) : ℝ :=
  mindRelation (E.observed.path a 0 ω) e c - mindRelation (E.observed.path a 0 ω) d c +
    (D.mLo * (bindingMargin (E.observed.member a).β D.aLo D.pLo D.pHi D.wHi D.error +
      omissionMargin (E.observed.member a).β D.pLo D.pHi D.prediction D.inactive) *
      (∫ u in (0 : ℝ)..D.s, D.episodes.indicator (fun _ ↦ (1 : ℝ)) u) - D.be - D.bd - D.gaps)

structure LearnedDetailPremises (a : A) (e d c : Fin (N a)) (H : ℝ≥0)
    (D : DetailLearningData E a e d c H) (ω : Ω) : Prop where
  window : D.s ≤ (E.equations.window D.kw).time ω
  binding : ∀ u ∈ Icc (0 : ℝ) D.s, u ∈ D.episodes →
    BindingEnclosure E a ω e c u.toNNReal u.toNNReal D.aLo D.pLo D.pHi D.wHi D.error D.mLo
  omission : ∀ u ∈ Icc (0 : ℝ) D.s, u ∈ D.episodes →
    OmissionEnclosure E a ω d c u.toNNReal u.toNNReal D.pLo D.pHi D.prediction D.inactive D.mLo
  internal : ∀ u ∈ Icc (0 : ℝ) D.s, u ∈ D.episodes → E.observed.input u.toNNReal ω a e = 0
  gaps : -D.gaps ≤ (∫ u in (0 : ℝ)..D.s, D.episodesᶜ.indicator (fun v ↦
    writer E a ω v.toNNReal (.inl (e, c)) - writer E a ω v.toNNReal (.inl (d, c))) u)
  noise_e : |innovation E D.kw a (.inl (e, c)) ω D.s - innovation E D.kw a (.inl (e, c)) ω 0| ≤ D.be
  noise_d : |innovation E D.kw a (.inl (d, c)) ω D.s - innovation E D.kw a (.inl (d, c)) ω 0| ≤ D.bd
  probe : DetailProbePremises E a e d c H D.k D.s D.h D.eb D.dT D.b D.J₀ D.Xc (D.Jcmp ω) ω
  gain_nonnegative : 0 ≤ detailGain E a D.h D.Xc (pool (E.observed.member a).activity.σ (D.Jcmp ω))
  separated : detailError E a D.h D.eb D.dT D.b <
    detailGain E a D.h D.Xc (pool (E.observed.member a).activity.σ (D.Jcmp ω)) * D.lower E a e d c H ω

theorem native_learned_wrong_from_data (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (e d c : Fin (N a)) (H : ℝ≥0) (D : DetailLearningData E a e d c H) :
    ∀ᵐ ω ∂μ, LearnedDetailPremises E a e d c H D ω →
      ((nativeClock E a H ω false).search D.k).event = some ((D.s : ℝ) + D.h, e) := by
  filter_upwards [native_learned_wrong_detail E floor a e d c H D.helo D.heup D.hdlo D.hdup]
    with ω hω p
  exact (hω D.kw D.k D.s D.episodes p.window D.measurable_episodes
    D.aLo D.pLo D.pHi D.wHi D.error D.prediction D.inactive D.mLo D.gaps D.be D.bd
    p.binding p.omission p.internal p.gaps p.noise_e p.noise_d
    D.h D.eb D.dT D.b D.J₀ D.Xc (D.Jcmp ω) D.hh.le D.hH D.hb p.probe
    p.gain_nonnegative p.separated).1

def DetailData.approximation (a : A) (e d c : Fin (N a)) (H : ℝ≥0)
    (D : DetailData E a e d c H) (ω : Ω) : Prop :=
  |(nativeOutput E a ω e ((D.s : ℝ) + D.h).toNNReal -
      nativeOutput E a ω d ((D.s : ℝ) + D.h).toNNReal) - D.signal E a e d c H ω| ≤
    detailError E a D.h D.eb D.dT D.b

theorem native_detail_approximation (a : A) (e d c : Fin (N a)) (H : ℝ≥0)
    (D : DetailData E a e d c H) :
    ∀ᵐ ω ∂μ, DetailProbePremises E a e d c H D.k D.s D.h D.eb D.dT D.b D.J₀ D.Xc (D.Jcmp ω) ω →
      D.approximation E a e d c H ω := by
  filter_upwards [native_detail_probe E a e d c H D.helo D.heup D.hdlo D.hdup] with ω hp p
  simpa only [DetailData.approximation, DetailData.signal, Real.toNNReal_coe] using
    (hp D.k D.s D.h D.eb D.dT D.b D.J₀ D.Xc (D.Jcmp ω) D.s.coe_nonneg D.hh.le D.hH D.hb p).1

theorem native_learned_internal (a : A) (e d c : Fin (N a)) (H : ℝ≥0)
    (D : DetailLearningData E a e d c H) (ω : Ω)
    (p : LearnedDetailPremises E a e d c H D ω) :
    ∀ u ∈ Icc (0 : ℝ) D.s, u ∈ D.episodes →
      E.observed.input u.toNNReal ω a e = 0 ∧ 0 < activityPath E a e ω u := by
  intro u hu hs
  have en := p.binding u hu hs
  have htime : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
  have hx := (en.bounds u (by simp only [htime, mem_Icc, le_refl, and_self])).2.2.1
  exact ⟨p.internal u hu hs, en.activity_positive.trans_le hx⟩

def nativeDetailCorrect (a : A) (d : Fin (N a)) (H : ℝ≥0) (k : ℕ) : Set Ω :=
  {ω | (((E.observed.records H ω a false).val.val k).2) = Sum.inl d}

theorem nativeDetailCorrect_measurable (a : A) (d : Fin (N a)) (H : ℝ≥0) (k : ℕ) :
    MeasurableSet (nativeDetailCorrect E a d H k) := by
  have hm : MeasurableSet {p : Fin (N a) ⊕ Unit | p = Sum.inl d} := by
    rw [measurableSet_sum_iff]
    constructor <;> simp
  exact hm.preimage (measurable_snd.comp ((measurable_pi_apply k).comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp ((measurable_pi_apply false).comp
      ((measurable_pi_apply a).comp ((E.observed.measurable_records H).mono (ℱ.le H) le_rfl)))))))

theorem native_detail_accuracy (floor : A674GeneralNoise.FloorOnly E)
    (aH aL : A) (eH dH cH : Fin (N aH)) (eL dL cL : Fin (N aL)) (H : ℝ≥0)
    (DH : DetailLearningData E aH eH dH cH H) (DL : DetailData E aL eL dL cL H)
    (G : Set Ω) (hG : MeasurableSet G) (ε : ℝ) (hprob : 1 - ε ≤ μ.real G)
    (hH : ∀ ω ∈ G, LearnedDetailPremises E aH eH dH cH H DH ω)
    (hL : ∀ ω ∈ G,
      DetailProbePremises E aL eL dL cL H DL.k DL.s DL.h DL.eb DL.dT DL.b DL.J₀ DL.Xc (DL.Jcmp ω) ω ∧
      DL.signal E aL eL dL cL H ω < -detailError E aL DL.h DL.eb DL.dT DL.b) :
    (∀ᵐ ω ∂μ, ω ∈ G →
      ((nativeClock E aH H ω false).search DH.k).event = some ((DH.s : ℝ) + DH.h, eH) ∧
      ((nativeClock E aL H ω false).search DL.k).event = some ((DL.s : ℝ) + DL.h, dL)) ∧
    μ.real (nativeDetailCorrect E aH dH H DH.k) ≤ ε ∧
      1 - ε ≤ μ.real (nativeDetailCorrect E aL dL H DL.k) := by
  have hpath : ∀ᵐ ω ∂μ, ω ∈ G →
      ((nativeClock E aH H ω false).search DH.k).event = some ((DH.s : ℝ) + DH.h, eH) ∧
      ((nativeClock E aL H ω false).search DL.k).event = some ((DL.s : ℝ) + DL.h, dL) := by
    filter_upwards [native_learned_wrong_from_data E floor aH eH dH cH H DH,
      native_detail_probe E aL eL dL cL H DL.helo DL.heup DL.hdlo DL.hdup] with ω hw hc hω
    obtain ⟨pl, hsep⟩ := hL ω hω
    exact ⟨hw (hH ω hω), (hc DL.k DL.s DL.h DL.eb DL.dT DL.b DL.J₀ DL.Xc
      (DL.Jcmp ω) DL.s.coe_nonneg DL.hh.le DL.hH DL.hb pl).2.2 (by simpa [DetailData.signal] using hsep)⟩
  have hsubH : nativeDetailCorrect E aH dH H DH.k ≤ᵐ[μ] Gᶜ := by
    filter_upwards [hpath] with ω hw hcorrect
    change ω ∉ G
    intro hmem
    have hp := hw hmem
    have heq : Sum.inl eH = (Sum.inl dH : Fin (N aH) ⊕ Unit) := by
      simpa only [nativeDetailCorrect, mem_ofPred_eq, native_clock_record, hp.1] using hcorrect
    exact (hH ω hmem).probe.different (Sum.inl.inj heq)
  have hsubL : G ≤ᵐ[μ] nativeDetailCorrect E aL dL H DL.k := by
    filter_upwards [hpath] with ω hw hmem
    simp only [nativeDetailCorrect, mem_ofPred_eq, native_clock_record, (hw hmem).2]
  have hmH : μ.real (nativeDetailCorrect E aH dH H DH.k) ≤ μ.real Gᶜ :=
    ENNReal.toReal_mono (measure_ne_top μ Gᶜ) (measure_mono_ae hsubH)
  have hmL : μ.real G ≤ μ.real (nativeDetailCorrect E aL dL H DL.k) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsubL)
  rw [measureReal_compl hG] at hmH
  simp only [probReal_univ] at hmH
  exact ⟨hpath, by linarith, hprob.trans hmL⟩

end
end MindFormal.A881RecallReports
