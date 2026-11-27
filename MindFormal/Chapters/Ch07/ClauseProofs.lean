import MindFormal.Chapters.Ch06.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
The definitions, lemmas and general forms (`…_general`, for any case of noise) that chapter 7's
clause theorems in `Chapters/Ch07` use. Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-! ### Equation II along one link: integrability and the integrating factor -/

/-- RC3, RC5: for μ interval integrable on [0,t], t ≥ 0, with V(s)=∫_0^s μ,
∫_0^t e^{V(s)}μ(s) ds = e^{V(t)}-1. -/
theorem exp_primitive_integral {t : ℝ} (ht : 0 ≤ t) (μ : ℝ → ℝ)
    (hμ : IntervalIntegrable μ volume 0 t) :
    ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * μ s =
      Real.exp (∫ u in (0:ℝ)..t, μ u) - 1 := by
  have h := linear_variation (W0 := 1) ht (fun _ ↦ (1:ℝ)) (fun _ ↦ 0) μ μ hμ hμ continuous_const
    continuous_const (fun s _ ↦ by simp)
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero] at h
  have hinv : Real.exp (∫ u in (0:ℝ)..t, μ u) * Real.exp (-∫ u in (0:ℝ)..t, μ u) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (-Real.exp (∫ u in (0:ℝ)..t, μ u)) * h -
    (1 + ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * μ s) * hinv

variable {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

/-- RC1, RC3, RC5: along a verified continuing reference of a regular drift, the write gain
times any continuous function of time is interval integrable on [0,t], t ≤ H. -/
theorem reference_gain_integrable (hd : PhysicalCoefficientRegularity d)
    (R : LearningReference d H) (g : ℝ → ℝ) (hg : Continuous g) {t : ℝ} (ht0 : 0 ≤ t)
    (htH : t ≤ H) :
    IntervalIntegrable (fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s)
      (R.path.IccExtend H.coe_nonneg s) a b|) * g s) volume 0 t :=
  gain_path_integrable d hd ht0 R.input R.input_measurable
    (fun s hs ↦ R.input_nonnegative s ⟨hs.1, hs.2.trans htH⟩) _
    (R.path.IccExtend H.coe_nonneg).continuous (fun _ _ k ↦ (R.physical _).2 k) g hg

/-- RC1, RC3, RC5: every complete drift coordinate along a verified continuing reference is
interval integrable on [0,t], t ≤ H. -/
theorem reference_drift_integrable (R : LearningReference d H)
    (k : CoordinateIndex (Fin N) n T Λ) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    IntervalIntegrable (fun s ↦ assembledDrift d (R.input s) (R.mode s)
      (R.path.IccExtend H.coe_nonneg s) k) volume 0 t := by
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have h1 : IntervalIntegrable (fun s ↦ proj (learningForcing d H.coe_nonneg R.input R.mode
      R.path s)) volume 0 H := ⟨proj.integrable_comp R.integrable.1,
        proj.integrable_comp R.integrable.2⟩
  exact h1.mono_set (by
    rw [uIcc_of_le ht0, uIcc_of_le H.coe_nonneg]
    exact Icc_subset_Icc le_rfl htH)

/-- RC1, RC3, RC5: along a verified continuing reference, any integrable loss rate μ with μW
integrable splits the relation's complete II drift as F-μW, F=drift+μW integrable, and the
relation is e^{-V(t)}[W(0)+∫_0^te^{V}F] with V=∫μ: the reference's variation of constants. -/
theorem reference_link_variation (R : LearningReference d H) (i j : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) (μ : ℝ → ℝ) (hμ : IntervalIntegrable μ volume 0 t)
    (hμW : IntervalIntegrable (fun s ↦ μ s * mindRelation (R.path.IccExtend H.coe_nonneg s) i j)
      volume 0 t) :
    IntervalIntegrable (fun s ↦ assembledDrift d (R.input s) (R.mode s)
      (R.path.IccExtend H.coe_nonneg s) (.inl (i, j)) +
        μ s * mindRelation (R.path.IccExtend H.coe_nonneg s) i j) volume 0 t ∧
    mindRelation (R.path.IccExtend H.coe_nonneg t) i j =
      Real.exp (-∫ u in (0:ℝ)..t, μ u) * (mindRelation (R.path.IccExtend H.coe_nonneg 0) i j +
        ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) *
          (assembledDrift d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) (.inl (i, j)) +
            μ s * mindRelation (R.path.IccExtend H.coe_nonneg s) i j)) := by
  set x := fun s ↦ R.path.IccExtend H.coe_nonneg s with hx
  set F := fun s ↦ assembledDrift d (R.input s) (R.mode s) (x s) (.inl (i, j)) +
    μ s * mindRelation (x s) i j with hF
  have hD := reference_drift_integrable R (.inl (i, j)) ht0 htH
  have hFi : IntervalIntegrable F volume 0 t := hD.add hμW
  have hWc : Continuous (fun s ↦ mindRelation (x s) i j) :=
    (continuous_apply _).comp (R.path.IccExtend H.coe_nonneg).continuous
  have hw : ∀ s ∈ Icc 0 t, mindRelation (x s) i j = mindRelation (x 0) i j +
      (∫ u in (0:ℝ)..s, (F u - μ u * mindRelation (x u) i j)) + (fun _ ↦ (0 : ℝ)) s := by
    intro s hs
    have := learningReference_relation R i j hs.1 (hs.2.trans htH)
    change mindRelation (x s) i j = mindRelation (x 0) i j + _ at this
    rw [this, add_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    simp only [hF]
    ring
  have hlv := linear_variation ht0 (fun s ↦ mindRelation (x s) i j) (fun _ ↦ 0) μ F hμ hFi hWc
    continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero] at hlv
  exact ⟨hFi, hlv⟩

/-- RC3: on the actual run of draw z, the write gain times any continuous function of time is
interval integrable on [0,t], t ≥ 0. -/
theorem actual_gain_integrable (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (g : ℝ → ℝ) (hg : Continuous g) {t : ℝ} (ht0 : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ actualGain (experiment.data.toPhysicalNoiseData.globalData z) s *
      g s) volume 0 t := by
  set G := experiment.data.toPhysicalNoiseData.globalData z with hGdef
  have hreg : PhysicalCoefficientRegularity G.data := experiment.data.toPhysicalNoiseData.regular
  have hxc : Continuous G.state := G.state.continuous
  have hfields := physicalGlobal_coordinate_fields G
  let Ht : ℝ≥0 := ⟨t, ht0⟩
  let D := G.toFinite Ht
  set u : ℝ → Fin N → ℝ := D.world.input (D.coupledHistory false).val with hu
  have humeas : Measurable u := D.world.measurable _ (D.coupledHistory false).property
  have hueq (s : ℝ) (hs : s ∈ Icc 0 t) : G.input s = u s := physicalGlobal_input_eq G Ht s hs
  have hun : ∀ s ∈ Icc 0 t, 0 ≤ u s := by
    intro s hs
    have := D.world.nonnegative _ (D.coupledHistory false).property s hs
    simpa [hu, PhysicalWorld.input, max_eq_left hs.1] using this
  set y : ℝ → MindState (Fin N) n T Λ := fun s ↦ G.state (max s 0) with hy
  have hyc : Continuous y := hxc.comp (continuous_id.max continuous_const)
  have hyr (s : ℝ) (k : Fin N) : 0 ≤ mindTrace (y s) k :=
    fun l ↦ (hfields.2 (max s 0) (le_max_right _ _)).2 k l
  have hyeq (s : ℝ) (hs : 0 ≤ s) : y s = G.state s := by simp [hy, max_eq_left hs]
  have hbase := gain_path_integrable G.data hreg ht0 u humeas hun y hyc (fun s _ ↦ hyr s) g hg
  refine hbase.congr (fun s hs ↦ ?_)
  rw [uIoc_of_le ht0] at hs
  have hs0 : 0 ≤ s := hs.1.le
  simp only [actualGain, hyeq s hs0, hueq s ⟨hs0, hs.2⟩]

/-- RC3: on the actual run of draw z, any integrable loss rate μ with μW integrable gives the
relation's exact pathwise variation of constants with its own innovation ξ (ξ(0)=0):
W(t)=e^{-V(t)}[W(0)+∫_0^te^{V}F+(e^{V(t)}ξ(t)-∫_0^te^{V}μξ)], F=drift+μW, V=∫μ; the last
bracket is the integration-by-parts value of ∫_0^te^{V}dξ. -/
theorem actual_link_variation (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (i j : Fin N) {t : ℝ} (ht0 : 0 ≤ t) (μ : ℝ → ℝ) (hμ : IntervalIntegrable μ volume 0 t)
    (hμW : IntervalIntegrable (fun s ↦ μ s *
      mindRelation ((experiment.data.toPhysicalNoiseData.globalData z).state s) i j) volume 0 t) :
    let G := experiment.data.toPhysicalNoiseData.globalData z
    let F := fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) +
      μ s * mindRelation (G.state s) i j
    let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inl (i, j))
    mindRelation (G.state t) i j = Real.exp (-∫ u in (0:ℝ)..t, μ u) *
      (mindRelation (G.state 0) i j + (∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * F s) +
        (Real.exp (∫ u in (0:ℝ)..t, μ u) * ξ t -
          ∫ s in (0:ℝ)..t, Real.exp (∫ u in (0:ℝ)..s, μ u) * μ s * ξ s)) := by
  intro G F ξ
  have hD := physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) le_rfl ht0
  have hFi : IntervalIntegrable F volume 0 t := hD.add hμW
  have hWc : Continuous (fun s ↦ mindRelation (G.state s) i j) :=
    (continuous_apply _).comp G.state.continuous
  have hξc : Continuous ξ :=
    (continuous_apply _).comp (G.driver.continuous.comp continuous_real_toNNReal)
  have hw : ∀ s ∈ Icc 0 t, mindRelation (G.state s) i j = mindRelation (G.state 0) i j +
      (∫ u in (0:ℝ)..s, (F u - μ u * mindRelation (G.state u) i j)) + ξ s := by
    intro s hs
    have e := physicalGlobal_coordinate_equation G s hs.1 (.inl (i, j))
    dsimp only at e
    change G.state s (.inl (i, j)) = G.state 0 (.inl (i, j)) + _ + ξ s
    rw [e, add_zero]
    congr 2
    apply intervalIntegral.integral_congr
    intro v _
    simp only [F]
    ring
  exact linear_variation ht0 (fun s ↦ mindRelation (G.state s) i j) ξ μ F hμ hFi hWc hξc hw

/-! ### RC5: the link's loss, forcing and integrated loss along a reference -/

/-- RC5 (RC5.1): the loss rate l_ij=M[(1-β)c_jx_j+βx_i] of relation (i,j) along a verified
continuing reference, with the reference's own gain, presence and activities. -/
def LearningReference.linkLoss (R : LearningReference d H) (i j : Fin N) (s : ℝ) : ℝ :=
  writerLoss d.β (d.gain (fun a b ↦ |assembledResidual d (R.input s)
      (R.path.IccExtend H.coe_nonneg s) a b|))
    (d.presence (mindTrace (R.path.IccExtend H.coe_nonneg s) j))
    (mindActivity (R.path.IccExtend H.coe_nonneg s) j)
    (mindActivity (R.path.IccExtend H.coe_nonneg s) i)

/-- RC5 (RC5.1): the forcing H_ij=Mc_j[(1-β)(e_i-𝔟_i^{¬j})+βx_i] of relation (i,j) along a
verified continuing reference, 𝔟_i^{¬j} the receiver's prediction from every other sender and
e_i its drive at the reference's own input and native mode. -/
def LearningReference.linkForcing (R : LearningReference d H) (i j : Fin N) (s : ℝ) : ℝ :=
  writerForcing d.β (d.gain (fun a b ↦ |assembledResidual d (R.input s)
      (R.path.IccExtend H.coe_nonneg s) a b|))
    (d.presence (mindTrace (R.path.IccExtend H.coe_nonneg s) j))
    (d.drive (R.input s i) (R.mode s i) (mindValue (R.path.IccExtend H.coe_nonneg s) i))
    (∑ k ∈ Finset.univ.erase j, mindRelation (R.path.IccExtend H.coe_nonneg s) i k *
      mindActivity (R.path.IccExtend H.coe_nonneg s) k)
    (mindActivity (R.path.IccExtend H.coe_nonneg s) i)

/-- RC5 (RC5.1): the integrated loss 𝒬_ij(s)=∫_0^s l_ij of relation (i,j). -/
def LearningReference.linkDose (R : LearningReference d H) (i j : Fin N) (s : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..s, R.linkLoss i j u

/-- RC5: on [0,t], t ≤ H, the loss rate, the loss rate times the relation and the forcing are
interval integrable, and the complete II drift is forcing minus loss times the relation. -/
theorem LearningReference.link_integrable (hd : PhysicalCoefficientRegularity d)
    (R : LearningReference d H) (i j : Fin N) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    IntervalIntegrable (R.linkLoss i j) volume 0 t ∧
    IntervalIntegrable (fun s ↦ R.linkLoss i j s *
      mindRelation (R.path.IccExtend H.coe_nonneg s) i j) volume 0 t ∧
    IntervalIntegrable (R.linkForcing i j) volume 0 t ∧
    ∀ s, assembledDrift d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) (.inl (i, j)) =
      R.linkForcing i j s -
        R.linkLoss i j s * mindRelation (R.path.IccExtend H.coe_nonneg s) i j := by
  set x := fun s ↦ R.path.IccExtend H.coe_nonneg s with hx
  have hxc : Continuous x := (R.path.IccExtend H.coe_nonneg).continuous
  have hxr (s : ℝ) (k : Fin N) : 0 ≤ mindTrace (x s) k := (R.physical _).2 k
  have hcj := presence_path_continuous d hd x hxc hxr j
  have hact (k : Fin N) : Continuous (fun s ↦ mindActivity (x s) k) :=
    (continuous_apply _).comp hxc
  have hWc : Continuous (fun s ↦ mindRelation (x s) i j) := (continuous_apply _).comp hxc
  have hg : Continuous (fun s ↦ (1 - d.β) * d.presence (mindTrace (x s) j) *
      mindActivity (x s) j + d.β * mindActivity (x s) i) :=
    ((continuous_const.mul hcj).mul (hact j)).add (continuous_const.mul (hact i))
  have hl : IntervalIntegrable (R.linkLoss i j) volume 0 t :=
    reference_gain_integrable hd R _ hg ht0 htH
  have hlW : IntervalIntegrable (fun s ↦ R.linkLoss i j s * mindRelation (x s) i j) volume 0 t := by
    refine (reference_gain_integrable hd R _ (hg.mul hWc) ht0 htH).congr (fun s _ ↦ ?_)
    simp only [LearningReference.linkLoss, writerLoss, Pi.mul_apply]
    ring
  have hDF (s : ℝ) : assembledDrift d (R.input s) (R.mode s) (x s) (.inl (i, j)) =
      R.linkForcing i j s - R.linkLoss i j s * mindRelation (x s) i j :=
    assembled_writer_forcing_loss d (R.input s) (R.mode s) (x s) i j
  have hF := (reference_link_variation R i j ht0 htH _ hl hlW).1
  refine ⟨hl, hlW, hF.congr (fun s _ ↦ ?_), hDF⟩
  change assembledDrift d (R.input s) (R.mode s) (x s) (.inl (i, j)) +
    R.linkLoss i j s * mindRelation (x s) i j = R.linkForcing i j s
  rw [hDF]
  ring

/-- RC5 (RC5.1 first line): the reference relation is e^{-𝒬(t)}[W(0)+∫_0^te^{𝒬}H]. -/
theorem LearningReference.link_formula (hd : PhysicalCoefficientRegularity d)
    (R : LearningReference d H) (i j : Fin N) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    mindRelation (R.path.IccExtend H.coe_nonneg t) i j =
      Real.exp (-R.linkDose i j t) * (mindRelation (R.path.IccExtend H.coe_nonneg 0) i j +
        ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkForcing i j s) := by
  obtain ⟨hl, hlW, -, hDF⟩ := R.link_integrable hd i j ht0 htH
  have h := (reference_link_variation R i j ht0 htH _ hl hlW).2
  rw [h]
  unfold LearningReference.linkDose
  congr 2
  apply intervalIntegral.integral_congr
  intro s _
  simp only [hDF]
  ring

/-- RC5 (RC5.1 second line): with net=∫_0^te^{𝒬}(H-lW(0)), W(t)-W(0)=e^{-𝒬(t)}net. -/
theorem LearningReference.link_net (hd : PhysicalCoefficientRegularity d)
    (R : LearningReference d H) (i j : Fin N) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    mindRelation (R.path.IccExtend H.coe_nonneg t) i j -
        mindRelation (R.path.IccExtend H.coe_nonneg 0) i j =
      Real.exp (-R.linkDose i j t) * ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) *
        (R.linkForcing i j s -
          R.linkLoss i j s * mindRelation (R.path.IccExtend H.coe_nonneg 0) i j) := by
  obtain ⟨hl, -, hF, -⟩ := R.link_integrable hd i j ht0 htH
  set W0 := mindRelation (R.path.IccExtend H.coe_nonneg 0) i j
  have hQc : ContinuousOn (R.linkDose i j) (uIcc 0 t) :=
    (hl.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hE : ContinuousOn (fun s ↦ Real.exp (R.linkDose i j s)) (uIcc 0 t) :=
    Real.continuous_exp.comp_continuousOn hQc
  have h1 : IntervalIntegrable (fun s ↦ Real.exp (R.linkDose i j s) * R.linkForcing i j s)
      volume 0 t := hF.continuousOn_mul hE
  have h2 : IntervalIntegrable (fun s ↦ Real.exp (R.linkDose i j s) * R.linkLoss i j s)
      volume 0 t := hl.continuousOn_mul hE
  have hexp := exp_primitive_integral ht0 _ hl
  have hsplit : (∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) *
      (R.linkForcing i j s - R.linkLoss i j s * W0)) =
      (∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkForcing i j s) -
        W0 * ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkLoss i j s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 (h2.const_mul W0)]
    congr 1
    funext s
    ring
  rw [hsplit, R.link_formula hd i j ht0 htH]
  unfold LearningReference.linkDose at hexp ⊢
  rw [hexp]
  have hinv : Real.exp (-∫ u in (0:ℝ)..t, R.linkLoss i j u) *
      Real.exp (∫ u in (0:ℝ)..t, R.linkLoss i j u) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination W0 * hinv

/-- For any case of noise. At the constant case this theorem is `result_RC5_clause_1`. -/
theorem result_RC5_clause_1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let net := ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) *
      (R.linkForcing i j s - R.linkLoss i j s * W 0)
    W t = Real.exp (-R.linkDose i j t) * (W 0 +
        ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkForcing i j s) ∧
    W t - W 0 = Real.exp (-R.linkDose i j t) * net ∧
    (W t < W 0 ↔ net < 0) ∧ (W t = W 0 ↔ net = 0) ∧ (W 0 < W t ↔ 0 < net) := by
  intro W net
  have hd : PhysicalCoefficientRegularity experiment.data.toPhysicalNoiseData.data :=
    experiment.data.toPhysicalNoiseData.regular
  have hf := R.link_formula hd i j ht0 htH
  have hn : W t - W 0 = Real.exp (-R.linkDose i j t) * net := R.link_net hd i j ht0 htH
  have hE := Real.exp_pos (-R.linkDose i j t)
  refine ⟨hf, hn, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have : Real.exp (-R.linkDose i j t) * net < 0 := by linarith
      by_contra hc
      have := mul_nonneg hE.le (not_lt.mp hc)
      linarith
    · intro h
      have : Real.exp (-R.linkDose i j t) * net < 0 := mul_neg_of_pos_of_neg hE h
      linarith
  · constructor
    · intro h
      have : Real.exp (-R.linkDose i j t) * net = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hE.ne'
    · intro h
      rw [h, mul_zero] at hn
      linarith
  · constructor
    · intro h
      have : 0 < Real.exp (-R.linkDose i j t) * net := by linarith
      exact (mul_pos_iff_of_pos_left hE).mp this
    · intro h
      have : 0 < Real.exp (-R.linkDose i j t) * net := mul_pos hE h
      linarith

/-- RC5 (RC5.2): the complete II brace 𝔡_ij=(1-β)c_jℰ_i+βx_i(c_j-W_ij) at a state. -/
def linkBrace (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (i j : Fin N) : ℝ :=
  writerFactor d.β (d.presence (mindTrace s j)) (mindActivity s i)
    (d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l)
    (mindRelation s i j)

omit [Fintype T] in
theorem assembledDrift_relation_brace (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    assembledDrift d u q s (.inl (i, j)) =
      d.gain (fun a b ↦ |assembledResidual d u s a b|) * linkBrace d u q s i j := by
  simp only [assembledDrift, Sum.elim_inl, linkBrace, writerFactor]
  ring

/-- RC5 (RC5.2): an interior point of [a,b] is an accumulation point of [a,b]. -/
theorem accPt_Icc_of_mem_Ioo {a b s : ℝ} (h : s ∈ Ioo a b) : AccPt s (𝓟 (Icc a b)) := by
  unfold AccPt
  rw [inf_eq_left.mpr (le_principal_iff.mpr (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h.1 h.2)))]
  infer_instance

/-- For any case of noise. At the constant case this theorem is `result_RC5_clause_2`. -/
theorem result_RC5_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    let d := experiment.data.toPhysicalNoiseData.data
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s)
      (R.path.IccExtend H.coe_nonneg s) a b|)
    let 𝔡 := fun s ↦ linkBrace d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) i j
    (∀ᵐ s, s ∈ Ioo a b → HasDerivAt W (m s * 𝔡 s) s ∧ 0 < m s ∧
      (0 < m s * 𝔡 s ↔ 0 < 𝔡 s) ∧ (m s * 𝔡 s = 0 ↔ 𝔡 s = 0) ∧ (m s * 𝔡 s < 0 ↔ 𝔡 s < 0)) ∧
    (MonotoneOn W (Icc a b) ↔ 0 ≤ᵐ[volume.restrict (Icc a b)] 𝔡) ∧
    (AntitoneOn W (Icc a b) ↔ 𝔡 ≤ᵐ[volume.restrict (Icc a b)] 0) ∧
    ((∀ s ∈ Icc a b, W s = W a) ↔ 𝔡 =ᵐ[volume.restrict (Icc a b)] 0) := by
  intro d W m 𝔡
  have hH := H.coe_nonneg
  have hm (s : ℝ) : 0 < m s := experiment.admission.gain_positive _ (fun _ _ ↦ abs_nonneg _)
  have hdrift (s : ℝ) : assembledDrift d (R.input s) (R.mode s)
      (R.path.IccExtend H.coe_nonneg s) (.inl (i, j)) = m s * 𝔡 s :=
    assembledDrift_relation_brace d _ _ _ i j
  have hD := reference_drift_integrable R (.inl (i, j)) hH le_rfl
  -- W is its start plus the integral of m·𝔡 on [0,H]
  have hW (r : ℝ) (hr : r ∈ Icc 0 (H : ℝ)) : W r = W 0 + ∫ s in (0:ℝ)..r, m s * 𝔡 s := by
    have := learningReference_relation R i j hr.1 hr.2
    change W r = W 0 + _ at this
    rw [this]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    exact hdrift s
  have hDm : IntervalIntegrable (fun s ↦ m s * 𝔡 s) volume 0 H := hD.congr (fun s _ ↦ hdrift s)
  -- the a.e. derivative in the interior
  have hderiv : ∀ᵐ s, s ∈ Ioo a b → HasDerivAt W (m s * 𝔡 s) s := by
    filter_upwards [hDm.ae_hasDerivAt_integral] with s hs hsab
    have hsH : s ∈ Ioo (0:ℝ) H := ⟨ha.trans_lt hsab.1, hsab.2.trans_le hb⟩
    have h1 := hs (by rw [uIcc_of_le hH]; exact Ioo_subset_Icc_self hsH) 0
      (by rw [uIcc_of_le hH]; exact left_mem_Icc.mpr hH)
    refine (h1.const_add (W 0)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hsH.1 hsH.2] with r hr
    exact hW r (Ioo_subset_Icc_self hr)
  have hsign (s : ℝ) : (0 < m s * 𝔡 s ↔ 0 < 𝔡 s) ∧ (m s * 𝔡 s = 0 ↔ 𝔡 s = 0) ∧
      (m s * 𝔡 s < 0 ↔ 𝔡 s < 0) := by
    have := writer_gain_sign (factor := 𝔡 s) (hm s)
    exact ⟨this.1, this.2.2, this.2.1⟩
  have hIooIcc : volume.restrict (Ioo a b) = volume.restrict (Icc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  -- an integral over a subinterval of [a,b]
  have hsub (s1 s2 : ℝ) (h1 : a ≤ s1) (h12 : s1 ≤ s2) (h2 : s2 ≤ b) :
      W s2 - W s1 = ∫ s in s1..s2, m s * 𝔡 s := by
    have hi1 : IntervalIntegrable (fun s ↦ m s * 𝔡 s) volume 0 s1 :=
      hDm.mono_set (by rw [uIcc_of_le (ha.trans h1), uIcc_of_le hH]
                       exact Icc_subset_Icc le_rfl (h12.trans (h2.trans hb)))
    have hi2 : IntervalIntegrable (fun s ↦ m s * 𝔡 s) volume s1 s2 :=
      hDm.mono_set (by rw [uIcc_of_le h12, uIcc_of_le hH]
                       exact Icc_subset_Icc (ha.trans h1) (h2.trans hb))
    rw [hW s2 ⟨ha.trans (h1.trans h12), h2.trans hb⟩, hW s1 ⟨ha.trans h1, (h12.trans h2).trans hb⟩,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    ring
  have hmono : ∀ {f : ℝ → ℝ}, (∀ s, 0 < m s → (0 ≤ m s * 𝔡 s ↔ 0 ≤ f s)) →
      (MonotoneOn W (Icc a b) ↔ 0 ≤ᵐ[volume.restrict (Icc a b)] f) := by
    intro f hf
    constructor
    · intro hmon
      rw [← hIooIcc]
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hderiv] with s hs hsab
      have hd := (hs hsab).hasDerivWithinAt (s := Icc a b)
      have hacc := accPt_Icc_of_mem_Ioo hsab
      exact (hf s (hm s)).mp (hd.nonneg_of_monotoneOn hacc hmon)
    · intro hae s1 hs1 s2 hs2 h12
      have := hsub s1 s2 hs1.1 h12 hs2.2
      have hpos : 0 ≤ ∫ s in s1..s2, m s * 𝔡 s := by
        apply intervalIntegral.integral_nonneg_of_ae_restrict h12
        have hae' : 0 ≤ᵐ[volume.restrict (Icc s1 s2)] f :=
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs1.1 hs2.2) hae
        filter_upwards [hae'] with s hs
        exact (hf s (hm s)).mpr hs
      change W s1 ≤ W s2
      linarith
  have hmon := hmono (f := 𝔡) (fun s hms ↦ by
    constructor
    · intro h; by_contra hc
      have := mul_neg_of_pos_of_neg hms (not_le.mp hc); linarith
    · intro h; exact mul_nonneg hms.le h)
  have hanti : AntitoneOn W (Icc a b) ↔ 𝔡 ≤ᵐ[volume.restrict (Icc a b)] 0 := by
    have hneg : AntitoneOn W (Icc a b) ↔ MonotoneOn (fun s ↦ -W s) (Icc a b) := by
      constructor
      · intro h x hx y hy hxy; exact neg_le_neg (h hx hy hxy)
      · intro h x hx y hy hxy; exact neg_le_neg_iff.mp (h hx hy hxy)
    -- apply the monotone criterion to the reference of -W, i.e. to the brace -𝔡
    have key : MonotoneOn (fun s ↦ -W s) (Icc a b) ↔
        0 ≤ᵐ[volume.restrict (Icc a b)] (fun s ↦ -𝔡 s) := by
      constructor
      · intro hmon'
        rw [← hIooIcc, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hderiv] with s hs hsab
        have hd := ((hs hsab).neg).hasDerivWithinAt (s := Icc a b)
        have hacc := accPt_Icc_of_mem_Ioo hsab
        have := hd.nonneg_of_monotoneOn hacc hmon'
        have h2 : 0 ≤ -(m s * 𝔡 s) := this
        have : m s * 𝔡 s ≤ 0 := by linarith
        change 0 ≤ -𝔡 s
        by_contra hc
        have := mul_pos (hm s) (by linarith [not_le.mp hc] : 0 < 𝔡 s); linarith
      · intro hae s1 hs1 s2 hs2 h12
        have := hsub s1 s2 hs1.1 h12 hs2.2
        have hneg' : ∫ s in s1..s2, m s * 𝔡 s ≤ 0 := by
          have : 0 ≤ ∫ s in s1..s2, -(m s * 𝔡 s) := by
            apply intervalIntegral.integral_nonneg_of_ae_restrict h12
            have hae' : 0 ≤ᵐ[volume.restrict (Icc s1 s2)] (fun s ↦ -𝔡 s) :=
              ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs1.1 hs2.2) hae
            filter_upwards [hae'] with s hs
            have : 0 ≤ -𝔡 s := hs
            change (0:ℝ) ≤ -(m s * 𝔡 s)
            nlinarith [hm s]
          rw [intervalIntegral.integral_neg] at this
          linarith
        change -W s1 ≤ -W s2
        linarith
    rw [hneg, key]
    constructor <;> intro h <;> filter_upwards [h] with s hs
    · change 𝔡 s ≤ 0; have : 0 ≤ -𝔡 s := hs; linarith
    · change 0 ≤ -𝔡 s; have : 𝔡 s ≤ 0 := hs; linarith
  refine ⟨?_, hmon, hanti, ?_⟩
  · filter_upwards [hderiv] with s hs hsab
    exact ⟨hs hsab, hm s, hsign s⟩
  · constructor
    · intro hc
      have h1 : MonotoneOn W (Icc a b) := fun x hx y hy _ ↦ by rw [hc x hx, hc y hy]
      have h2 : AntitoneOn W (Icc a b) := fun x hx y hy _ ↦ by rw [hc x hx, hc y hy]
      filter_upwards [hmon.mp h1, hanti.mp h2] with s h1 h2
      exact le_antisymm h2 h1
    · intro hz s hs
      have h1 := hmon.mpr (hz.mono fun s hs ↦ le_of_eq hs.symm)
      have h2 := hanti.mpr (hz.mono fun s hs ↦ le_of_eq hs)
      exact le_antisymm (h2 (left_mem_Icc.mpr hab) hs hs.1) (h1 (left_mem_Icc.mpr hab) hs hs.1)


/-- For any case of noise. At the constant case this theorem is `result_RC5_clause_3`. -/
theorem result_RC5_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s) (i j : Fin N) :
    let d := experiment.data.toPhysicalNoiseData.data
    let m := d.gain (fun a b ↦ |assembledResidual d u s a b|)
    let C := d.presence (mindTrace s j)
    let x := mindActivity s i
    let E := d.drive (u i) (q i) (mindValue s i) - ∑ l, mindRelation s i l * mindActivity s l
    let W := mindRelation s i j
    let βc := C * (-E) / (C * (-E) + x * (C - W))
    let D := assembledDrift d u q s (.inl (i, j))
    D = m * ((1 - d.β) * C * E + d.β * x * (C - W)) ∧ 0 < m ∧
    (0 < C → 0 < x → E < 0 → 0 < W → W < C →
      0 < βc ∧ βc < 1 ∧ (0 < D ↔ βc < d.β) ∧ (D = 0 ↔ d.β = βc) ∧ (D < 0 ↔ d.β < βc)) ∧
    (C ≤ W → E ≤ 0 → D ≤ 0 ∧ ((0 < C ∧ E < 0) ∨ (0 < x ∧ C < W) → D < 0)) ∧
    (C = 0 → D = -(d.β * m * x * W)) ∧
    (x = 0 → D = m * ((1 - d.β) * C * E)) := by
  intro d m C x E W βc D
  have hm : 0 < m := experiment.admission.gain_positive _ (fun _ _ ↦ abs_nonneg _)
  have hβ0 : 0 < d.β := experiment.admission.binding_positive
  have hβ1 : d.β < 1 := experiment.admission.binding_lt_one
  have hC0 : 0 ≤ C := experiment.admission.presence_nonnegative _ (hs.2 j)
  have hx0 : 0 ≤ x := hs.1 i
  have hD : D = m * ((1 - d.β) * C * E + d.β * x * (C - W)) := by
    simp only [D, assembledDrift, Sum.elim_inl, E, m, C, x, W]
    ring
  refine ⟨hD, hm, ?_, ?_, ?_, ?_⟩
  · intro hC hx hE hW0 hWC
    have hA : 0 < C * (-E) := mul_pos hC (by linarith)
    have hB : 0 < x * (C - W) := mul_pos hx (by linarith)
    have hS : 0 < C * (-E) + x * (C - W) := by linarith
    have hSne := hS.ne'
    have hSβc : (C * (-E) + x * (C - W)) * βc = C * (-E) := by
      simp only [βc]
      rw [mul_comm]
      exact div_mul_cancel₀ _ hSne
    have hfac : (1 - d.β) * C * E + d.β * x * (C - W) =
        (C * (-E) + x * (C - W)) * (d.β - βc) := by
      linear_combination hSβc
    have hβc0 : 0 < βc := div_pos hA hS
    have hβc1 : βc < 1 := (div_lt_one hS).mpr (by linarith)
    refine ⟨hβc0, hβc1, ?_, ?_, ?_⟩
    · rw [hD, hfac]
      constructor
      · intro h
        have := (mul_pos_iff_of_pos_left hm).mp h
        have := (mul_pos_iff_of_pos_left hS).mp this
        linarith
      · intro h
        exact mul_pos hm (mul_pos hS (by linarith))
    · rw [hD, hfac]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hm.ne'
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hS.ne'
        · linarith
      · intro h
        rw [h, sub_self, mul_zero, mul_zero]
    · rw [hD, hfac]
      constructor
      · intro h
        by_contra hc
        have := mul_nonneg hm.le (mul_nonneg hS.le (by linarith [not_lt.mp hc] : (0:ℝ) ≤ d.β - βc))
        linarith
      · intro h
        exact mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg hS (by linarith))
  · intro hCW hE
    have h1 : (1 - d.β) * C * E ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hC0) hE
    have h2 : d.β * x * (C - W) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ0.le hx0) (by linarith)
    refine ⟨by rw [hD]; exact mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith), ?_⟩
    rintro (⟨hC, hE'⟩ | ⟨hx, hCW'⟩)
    · have h1' : (1 - d.β) * C * E < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (by linarith) hC) hE'
      rw [hD]; exact mul_neg_of_pos_of_neg hm (by linarith)
    · have h2' : d.β * x * (C - W) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hβ0 hx) (by linarith)
      rw [hD]; exact mul_neg_of_pos_of_neg hm (by linarith)
  · intro hC
    rw [hD, hC]
    ring
  · intro hx
    rw [hD, hx]
    ring

/-- For any case of noise. At the constant case this theorem is `result_RC5_clause_6`. -/
theorem result_RC5_clause_6_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i l : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    let d := experiment.data.toPhysicalNoiseData.data
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i l
    let num := W 0 + ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i l s) * R.linkForcing i l s
    (W t < 0 ↔ num < 0) ∧
    (0 ≤ W 0 → W t < 0 → ¬ (0 ≤ᵐ[volume.restrict (Icc 0 t)] R.linkForcing i l)) ∧
    ((∀ s ∈ Icc 0 t, ∑ k ∈ Finset.univ.erase l, mindRelation (R.path.IccExtend H.coe_nonneg s) i k *
        mindActivity (R.path.IccExtend H.coe_nonneg s) k ≤ 0) → 0 ≤ W 0 → 0 ≤ W t) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ), PhysicalMindState s →
      mindRelation s i l = 0 → 0 < d.presence (mindTrace s l) →
      let 𝔟 := ∑ k ∈ Finset.univ.erase l, mindRelation s i k * mindActivity s k
      let e := d.drive (u i) (q i) (mindValue s i)
      assembledDrift d u q s (.inl (i, l)) =
          writerForcing d.β (d.gain (fun a b ↦ |assembledResidual d u s a b|))
            (d.presence (mindTrace s l)) e 𝔟 (mindActivity s i) ∧
        (assembledDrift d u q s (.inl (i, l)) < 0 ↔
          e + d.β * mindActivity s i / (1 - d.β) < 𝔟)) := by
  intro d W num
  have hd : PhysicalCoefficientRegularity d := experiment.data.toPhysicalNoiseData.regular
  have hβ0 : 0 < d.β := experiment.admission.binding_positive
  have hβ1 : d.β < 1 := experiment.admission.binding_lt_one
  obtain ⟨hl, -, hF, -⟩ := R.link_integrable hd i l ht0 htH
  have hf : W t = Real.exp (-R.linkDose i l t) * num := R.link_formula hd i l ht0 htH
  have hE := Real.exp_pos (-R.linkDose i l t)
  have hQc : ContinuousOn (R.linkDose i l) (uIcc 0 t) :=
    (hl.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hint : IntervalIntegrable (fun s ↦ Real.exp (R.linkDose i l s) * R.linkForcing i l s)
      volume 0 t := hF.continuousOn_mul (Real.continuous_exp.comp_continuousOn hQc)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc 0 t)] R.linkForcing i l →
      0 ≤ ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i l s) * R.linkForcing i l s := by
    intro hae
    apply intervalIntegral.integral_nonneg_of_ae_restrict ht0
    filter_upwards [hae] with s hs
    exact mul_nonneg (Real.exp_pos _).le hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf]
    constructor
    · intro h
      by_contra hc
      have := mul_nonneg hE.le (not_lt.mp hc)
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hE h
  · intro h0 ht hae
    have := mul_nonneg hE.le (add_nonneg h0 (hnonneg hae))
    rw [hf] at ht
    linarith
  · intro hb h0
    have hae : 0 ≤ᵐ[volume.restrict (Icc 0 t)] R.linkForcing i l := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall (fun s hs ↦ ?_)
      have hst : s ∈ Icc 0 (H : ℝ) := ⟨hs.1, hs.2.trans htH⟩
      have hm : 0 < d.gain (fun a b ↦ |assembledResidual d (R.input s)
          (R.path.IccExtend H.coe_nonneg s) a b|) :=
        experiment.admission.gain_positive _ (fun _ _ ↦ abs_nonneg _)
      have hc : 0 ≤ d.presence (mindTrace (R.path.IccExtend H.coe_nonneg s) l) :=
        experiment.admission.presence_nonnegative _ ((R.physical _).2 l)
      have he : 0 ≤ d.drive (R.input s i) (R.mode s i)
          (mindValue (R.path.IccExtend H.coe_nonneg s) i) :=
        experiment.admission.drive_nonnegative _ (R.input_nonnegative s hst i) _
          (R.mode_binary s hst i) _
      have hx : 0 ≤ mindActivity (R.path.IccExtend H.coe_nonneg s) i := (R.physical _).1 i
      have hbs := hb s hs
      change (0 : ℝ) ≤ writerForcing _ _ _ _ _ _
      unfold writerForcing
      apply mul_nonneg (mul_nonneg hm.le hc)
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - d.β) (by linarith : (0:ℝ) ≤
        d.drive (R.input s i) (R.mode s i) (mindValue (R.path.IccExtend H.coe_nonneg s) i) -
          ∑ k ∈ Finset.univ.erase l, mindRelation (R.path.IccExtend H.coe_nonneg s) i k *
            mindActivity (R.path.IccExtend H.coe_nonneg s) k), mul_nonneg hβ0.le hx]
    have := mul_nonneg hE.le (add_nonneg h0 (hnonneg hae))
    rw [hf]
    exact this
  · intro u q s hs hW0 hC 𝔟 e
    have hm : 0 < d.gain (fun a b ↦ |assembledResidual d u s a b|) :=
      experiment.admission.gain_positive _ (fun _ _ ↦ abs_nonneg _)
    have heq := assembled_writer_forcing_loss d u q s i l
    rw [hW0, mul_zero, sub_zero] at heq
    refine ⟨heq, ?_⟩
    rw [heq]
    unfold writerForcing
    have h1 : 0 < 1 - d.β := by linarith
    have hpos : 0 < d.gain (fun a b ↦ |assembledResidual d u s a b|) *
        d.presence (mindTrace s l) := mul_pos hm hC
    have hrw : e + d.β * mindActivity s i / (1 - d.β) =
        ((1 - d.β) * e + d.β * mindActivity s i) / (1 - d.β) := by
      field_simp
    rw [hrw, div_lt_iff₀ h1]
    constructor
    · intro h
      have key : (1 - d.β) * (e - 𝔟) + d.β * mindActivity s i < 0 := by
        by_contra hc
        have := mul_nonneg hpos.le (not_lt.mp hc)
        linarith
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hpos (by linarith)

/-- For any case of noise. At the constant case this theorem is `result_RC5_clause_8`. -/
theorem result_RC5_clause_8_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) (Wacq : ℝ) :
    let W := fun s ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i j
    let net := ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) *
      (R.linkForcing i j s - R.linkLoss i j s * W 0)
    (Wacq ≤ W t ↔ Wacq ≤ Real.exp (-R.linkDose i j t) *
      (W 0 + ∫ s in (0:ℝ)..t, Real.exp (R.linkDose i j s) * R.linkForcing i j s)) ∧
    (net ≤ 0 → W 0 < Wacq → W t < Wacq) ∧
    ((fun s ↦ R.linkForcing i j s - R.linkLoss i j s * W 0) =ᵐ[volume.restrict (Icc 0 t)] 0 →
      W t = W 0) := by
  intro W net
  have hd : PhysicalCoefficientRegularity experiment.data.toPhysicalNoiseData.data :=
    experiment.data.toPhysicalNoiseData.regular
  have hf := R.link_formula hd i j ht0 htH
  have hn : W t - W 0 = Real.exp (-R.linkDose i j t) * net := R.link_net hd i j ht0 htH
  have hE := Real.exp_pos (-R.linkDose i j t)
  refine ⟨by rw [show W t = _ from hf], ?_, ?_⟩
  · intro hnet h0
    have := mul_nonpos_of_nonneg_of_nonpos hE.le hnet
    linarith
  · intro hz
    have hnet : net = 0 := by
      have : net = ∫ s in (0:ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        rw [uIoc_of_le ht0]
        have hz' := (ae_restrict_iff' measurableSet_Icc).mp hz
        filter_upwards [hz'] with s hs hs'
        have h2 : R.linkForcing i j s - R.linkLoss i j s * W 0 = 0 := hs ⟨hs'.1.le, hs'.2⟩
        rw [h2, mul_zero]
      rw [this, intervalIntegral.integral_zero]
    rw [hnet, mul_zero] at hn
    linarith

/-- For any case of noise. At the constant case this theorem is `result_RC5_clause_9`. -/
theorem result_RC5_clause_9_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    (reads : PhysicalNativeReads N n T) :
    let d := experiment.data.toPhysicalNoiseData.data
    ({ experiment.mind with reads := reads } : EquationInstance N n T Λ J).drift = d ∧
    (∀ (u q q' : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N),
      d.drive (u i) (q i) (mindValue s i) = d.drive (u i) (q' i) (mindValue s i) →
      assembledDrift d u q s (.inl (i, j)) = assembledDrift d u q' s (.inl (i, j))) ∧
    (∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i j : Fin N), u i = 0 → q i = 0 →
      assembledDrift d u q s (.inl (i, j)) = d.gain (fun a b ↦ |assembledResidual d u s a b|) *
        ((1 - d.β) * d.presence (mindTrace s j) * (-∑ l, mindRelation s i l * mindActivity s l) +
          d.β * mindActivity s i * (d.presence (mindTrace s j) - mindRelation s i j))) := by
  intro d
  refine ⟨rfl, ?_, ?_⟩
  · intro u q q' s i j h
    simp only [assembledDrift, Sum.elim_inl]
    rw [h]
  · intro u q s i j hu hq
    have h0 : d.drive (u i) (q i) (mindValue s i) = 0 := by
      rw [hu, hq]; exact experiment.admission.drive_zero _
    simp only [assembledDrift, Sum.elim_inl]
    rw [h0]
    ring


/-! ### RC3: the matched-exposure frontier -/

/-- RC3 (RC3.3): the receiver exposure ℓ_dose(s)=∫_0^s Mx_i along a verified reference. -/
def LearningReference.exposure (R : LearningReference d H) (i : Fin N) (s : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..s, d.gain (fun a b ↦ |assembledResidual d (R.input u)
    (R.path.IccExtend H.coe_nonneg u) a b|) * mindActivity (R.path.IccExtend H.coe_nonneg u) i

/-- RC3 (RC3.3): the remainder's integrand M{(1-β)c_jℰ_i+βx_i(c_j-𝒞_*)} along a reference. -/
def LearningReference.departure (R : LearningReference d H) (i j : Fin N) (Cs s : ℝ) : ℝ :=
  d.gain (fun a b ↦ |assembledResidual d (R.input s) (R.path.IccExtend H.coe_nonneg s) a b|) *
    ((1 - d.β) * d.presence (mindTrace (R.path.IccExtend H.coe_nonneg s) j) *
      (d.drive (R.input s i) (R.mode s i) (mindValue (R.path.IccExtend H.coe_nonneg s) i) -
        ∑ l, mindRelation (R.path.IccExtend H.coe_nonneg s) i l *
          mindActivity (R.path.IccExtend H.coe_nonneg s) l) +
      d.β * mindActivity (R.path.IccExtend H.coe_nonneg s) i *
        (d.presence (mindTrace (R.path.IccExtend H.coe_nonneg s) j) - Cs))

/-- RC3 (RC3.3), reference: for any constant 𝒞_*, the relation (i,j) of a verified reference is
e^{-βℓ}W(0)+𝒞_*(1-e^{-βℓ})+e^{-βℓ}∫_0^te^{βℓ(z)}M{(1-β)c_jℰ_i+βx_i(c_j-𝒞_*)}dz, ℓ=ℓ_dose. -/
theorem LearningReference.frontier_identity (hd : PhysicalCoefficientRegularity d)
    (R : LearningReference d H) (i j : Fin N) (Cs : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    mindRelation (R.path.IccExtend H.coe_nonneg t) i j =
      Real.exp (-(d.β * R.exposure i t)) * mindRelation (R.path.IccExtend H.coe_nonneg 0) i j +
      Cs * (1 - Real.exp (-(d.β * R.exposure i t))) +
      Real.exp (-(d.β * R.exposure i t)) * ∫ s in (0:ℝ)..t,
        Real.exp (d.β * R.exposure i s) * R.departure i j Cs s := by
  set x := fun s ↦ R.path.IccExtend H.coe_nonneg s with hx
  set m := fun s ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s) (x s) a b|) with hm
  have hxc : Continuous x := (R.path.IccExtend H.coe_nonneg).continuous
  have hact : Continuous (fun s ↦ mindActivity (x s) i) := (continuous_apply _).comp hxc
  have hWc : Continuous (fun s ↦ mindRelation (x s) i j) := (continuous_apply _).comp hxc
  set μ := fun s ↦ m s * (d.β * mindActivity (x s) i) with hμ
  have hμi : IntervalIntegrable μ volume 0 t :=
    reference_gain_integrable hd R _ (continuous_const.mul hact) ht0 htH
  have hμW : IntervalIntegrable (fun s ↦ μ s * mindRelation (x s) i j) volume 0 t := by
    refine (reference_gain_integrable hd R (fun s ↦ d.β * mindActivity (x s) i *
      mindRelation (x s) i j) ((continuous_const.mul hact).mul hWc) ht0 htH).congr (fun s _ ↦ ?_)
    simp only [μ]
    ring
  have hV (s : ℝ) : ∫ u in (0:ℝ)..s, μ u = d.β * R.exposure i s := by
    unfold LearningReference.exposure
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [μ, m, x]
    ring
  obtain ⟨hF, hlv⟩ := reference_link_variation R i j ht0 htH μ hμi hμW
  rw [hlv]
  simp only [hV]
  -- the forcing is the departure plus 𝒞_* times the loss rate
  have hFd (s : ℝ) : assembledDrift d (R.input s) (R.mode s) (x s) (.inl (i, j)) +
      μ s * mindRelation (x s) i j = R.departure i j Cs s + Cs * μ s := by
    simp only [assembledDrift, Sum.elim_inl, LearningReference.departure, μ, m, x]
    ring
  have hQc : ContinuousOn (fun s ↦ ∫ u in (0:ℝ)..s, μ u) (uIcc 0 t) :=
    (hμi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hEc : ContinuousOn (fun s ↦ Real.exp (∫ u in (0:ℝ)..s, μ u)) (uIcc 0 t) :=
    Real.continuous_exp.comp_continuousOn hQc
  have hdep : IntervalIntegrable (fun s ↦ R.departure i j Cs s) volume 0 t :=
    (hF.sub (hμi.const_mul Cs)).congr (fun s _ ↦ by simp only [x] at hFd ⊢; rw [hFd]; ring)
  have hexp := exp_primitive_integral ht0 μ hμi
  simp only [hV] at hexp
  have hsplit : (∫ s in (0:ℝ)..t, Real.exp (d.β * R.exposure i s) *
      (assembledDrift d (R.input s) (R.mode s) (x s) (.inl (i, j)) +
        μ s * mindRelation (x s) i j)) =
      (∫ s in (0:ℝ)..t, Real.exp (d.β * R.exposure i s) * R.departure i j Cs s) +
        Cs * ∫ s in (0:ℝ)..t, Real.exp (d.β * R.exposure i s) * μ s := by
    have h1 : IntervalIntegrable (fun s ↦ Real.exp (d.β * R.exposure i s) * R.departure i j Cs s)
        volume 0 t := by
      have := hdep.continuousOn_mul hEc
      simpa only [hV] using this
    have h2 : IntervalIntegrable (fun s ↦ Real.exp (d.β * R.exposure i s) * μ s) volume 0 t := by
      have := hμi.continuousOn_mul hEc
      simpa only [hV] using this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 (h2.const_mul Cs)]
    congr 1
    funext s
    rw [hFd]
    ring
  rw [hsplit, hexp]
  have hinv : Real.exp (-(d.β * R.exposure i t)) * Real.exp (d.β * R.exposure i t) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination Cs * hinv

/-- RC3 (RC3.3), actual run of draw z: the same identity with the relation's innovation ξ
(ξ(0)=0) in its integration-by-parts form, all writes kept. -/
theorem actual_frontier_identity (experiment : NoiseExperiment Ω N n T Λ J 𝒩) (z : Ω)
    (i j : Fin N) (Cs : ℝ) {t : ℝ} (ht0 : 0 ≤ t) :
    let G := experiment.data.toPhysicalNoiseData.globalData z
    let β := G.data.β
    let ℓ := fun s ↦ ∫ u in (0:ℝ)..s, actualGain G u * mindActivity (G.state u) i
    let dep := fun s ↦ actualGain G s * ((1 - β) * actualPresence G j s * actualError G i s +
      β * mindActivity (G.state s) i * (actualPresence G j s - Cs))
    let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inl (i, j))
    mindRelation (G.state t) i j =
      Real.exp (-(β * ℓ t)) * mindRelation (G.state 0) i j + Cs * (1 - Real.exp (-(β * ℓ t))) +
      Real.exp (-(β * ℓ t)) * (∫ s in (0:ℝ)..t, Real.exp (β * ℓ s) * dep s) +
      Real.exp (-(β * ℓ t)) * (Real.exp (β * ℓ t) * ξ t -
        ∫ s in (0:ℝ)..t, Real.exp (β * ℓ s) *
          (β * (actualGain G s * mindActivity (G.state s) i)) * ξ s) := by
  intro G β ℓ dep ξ
  have hact : Continuous (fun s ↦ mindActivity (G.state s) i) :=
    (continuous_apply _).comp G.state.continuous
  have hWc : Continuous (fun s ↦ mindRelation (G.state s) i j) :=
    (continuous_apply _).comp G.state.continuous
  set μ := fun s ↦ actualGain G s * (β * mindActivity (G.state s) i) with hμ
  have hμi : IntervalIntegrable μ volume 0 t :=
    actual_gain_integrable experiment z _ (continuous_const.mul hact) ht0
  have hμW : IntervalIntegrable (fun s ↦ μ s * mindRelation (G.state s) i j) volume 0 t := by
    refine (actual_gain_integrable experiment z (fun s ↦ β * mindActivity (G.state s) i *
      mindRelation (G.state s) i j) ((continuous_const.mul hact).mul hWc) ht0).congr (fun s _ ↦ ?_)
    simp only [μ]
    ring
  have hV (s : ℝ) : ∫ u in (0:ℝ)..s, μ u = β * ℓ s := by
    simp only [ℓ]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [μ]
    ring
  have hlv := actual_link_variation experiment z i j ht0 μ hμi hμW
  simp only [] at hlv
  rw [hlv]
  simp only [hV]
  have hFd (s : ℝ) : assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) +
      μ s * mindRelation (G.state s) i j = dep s + Cs * μ s := by
    simp only [assembledDrift, Sum.elim_inl, dep, μ, actualGain, actualPresence, actualError]
    ring
  have hD := physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) le_rfl ht0
  have hF : IntervalIntegrable (fun s ↦ assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
      (.inl (i, j)) + μ s * mindRelation (G.state s) i j) volume 0 t := hD.add hμW
  have hQc : ContinuousOn (fun s ↦ ∫ u in (0:ℝ)..s, μ u) (uIcc 0 t) :=
    (hμi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  have hEc : ContinuousOn (fun s ↦ Real.exp (∫ u in (0:ℝ)..s, μ u)) (uIcc 0 t) :=
    Real.continuous_exp.comp_continuousOn hQc
  have hdep : IntervalIntegrable dep volume 0 t :=
    (hF.sub (hμi.const_mul Cs)).congr (fun s _ ↦ by simp only [hFd]; ring)
  have hexp := exp_primitive_integral ht0 μ hμi
  simp only [hV] at hexp
  have hsplit : (∫ s in (0:ℝ)..t, Real.exp (β * ℓ s) *
      (assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inl (i, j)) +
        μ s * mindRelation (G.state s) i j)) =
      (∫ s in (0:ℝ)..t, Real.exp (β * ℓ s) * dep s) +
        Cs * ∫ s in (0:ℝ)..t, Real.exp (β * ℓ s) * μ s := by
    have h1 : IntervalIntegrable (fun s ↦ Real.exp (β * ℓ s) * dep s) volume 0 t := by
      have := hdep.continuousOn_mul hEc
      simpa only [hV] using this
    have h2 : IntervalIntegrable (fun s ↦ Real.exp (β * ℓ s) * μ s) volume 0 t := by
      have := hμi.continuousOn_mul hEc
      simpa only [hV] using this
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 (h2.const_mul Cs)]
    congr 1
    funext s
    rw [hFd]
    ring
  rw [hsplit, hexp]
  have hinv : Real.exp (-(β * ℓ t)) * Real.exp (β * ℓ t) = 1 := by
    rw [← Real.exp_add]; simp
  have hμ' : ∀ s, μ s = β * (actualGain G s * mindActivity (G.state s) i) := fun s ↦ by
    simp only [μ]; ring
  simp only [hμ']
  linear_combination Cs * hinv

/-- For any case of noise. At the constant case this theorem is `result_RC3_clause_3`. -/
theorem result_RC3_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i j : Fin N) (Cs : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) (z : Ω) :
    let d := experiment.data.toPhysicalNoiseData.data
    (mindRelation (R.path.IccExtend H.coe_nonneg t) i j =
      Real.exp (-(d.β * R.exposure i t)) * mindRelation (R.path.IccExtend H.coe_nonneg 0) i j +
      Cs * (1 - Real.exp (-(d.β * R.exposure i t))) +
      Real.exp (-(d.β * R.exposure i t)) * ∫ s in (0:ℝ)..t,
        Real.exp (d.β * R.exposure i s) * R.departure i j Cs s) ∧
    (let G := experiment.data.toPhysicalNoiseData.globalData z
     let β := G.data.β
     let ℓ := fun s ↦ ∫ u in (0:ℝ)..s, actualGain G u * mindActivity (G.state u) i
     let dep := fun s ↦ actualGain G s * ((1 - β) * actualPresence G j s * actualError G i s +
       β * mindActivity (G.state s) i * (actualPresence G j s - Cs))
     let ξ := fun s : ℝ ↦ G.driver s.toNNReal (.inl (i, j))
     mindRelation (G.state t) i j =
      Real.exp (-(β * ℓ t)) * mindRelation (G.state 0) i j + Cs * (1 - Real.exp (-(β * ℓ t))) +
      Real.exp (-(β * ℓ t)) * (∫ s in (0:ℝ)..t, Real.exp (β * ℓ s) * dep s) +
      Real.exp (-(β * ℓ t)) * (Real.exp (β * ℓ t) * ξ t -
        ∫ s in (0:ℝ)..t, Real.exp (β * ℓ s) * (β * (actualGain G s * mindActivity (G.state s) i)) *
          ξ s)) :=
  ⟨R.frontier_identity experiment.data.toPhysicalNoiseData.regular i j Cs ht0 htH,
    actual_frontier_identity experiment z i j Cs ht0⟩

/-- RC3 (RC3.1): on [0,t] with constant sender presence 𝒞_* and zero receiver error the
departure vanishes, so a relation starting at zero is 𝒞_*(1-e^{-βℓ_dose}). -/
theorem LearningReference.frontier_matched (hd : PhysicalCoefficientRegularity d)
    (R : LearningReference d H) (i j : Fin N) (Cs : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H)
    (hstart : mindRelation (R.path.IccExtend H.coe_nonneg 0) i j = 0)
    (hpres : ∀ s ∈ Icc 0 t, d.presence (mindTrace (R.path.IccExtend H.coe_nonneg s) j) = Cs)
    (herr : ∀ s ∈ Icc 0 t, d.drive (R.input s i) (R.mode s i)
      (mindValue (R.path.IccExtend H.coe_nonneg s) i) -
        ∑ l, mindRelation (R.path.IccExtend H.coe_nonneg s) i l *
          mindActivity (R.path.IccExtend H.coe_nonneg s) l = 0) :
    mindRelation (R.path.IccExtend H.coe_nonneg t) i j =
      Cs * (1 - Real.exp (-(d.β * R.exposure i t))) := by
  rw [R.frontier_identity hd i j Cs ht0 htH, hstart]
  have hz : (∫ s in (0:ℝ)..t, Real.exp (d.β * R.exposure i s) * R.departure i j Cs s) = 0 := by
    have : (∫ s in (0:ℝ)..t, Real.exp (d.β * R.exposure i s) * R.departure i j Cs s) =
        ∫ s in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht0] at hs
      simp only [LearningReference.departure, herr s hs, hpres s hs]
      ring
    rw [this, intervalIntegral.integral_zero]
  rw [hz]
  ring

/-- For any case of noise. At the constant case this theorem is `result_RC3_clause_1`. -/
theorem result_RC3_clause_1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R1 R2 : LearningReference experiment.data.toPhysicalNoiseData.data H)
    (i j i' j' : Fin N) (Cs : ℝ) {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht1H : t1 ≤ H) (ht2 : 0 ≤ t2)
    (ht2H : t2 ≤ H)
    (start1 : mindRelation (R1.path.IccExtend H.coe_nonneg 0) i j = 0)
    (start2 : mindRelation (R2.path.IccExtend H.coe_nonneg 0) i' j' = 0)
    (pres1 : ∀ s ∈ Icc 0 t1, experiment.data.toPhysicalNoiseData.data.presence
      (mindTrace (R1.path.IccExtend H.coe_nonneg s) j) = Cs)
    (pres2 : ∀ s ∈ Icc 0 t2, experiment.data.toPhysicalNoiseData.data.presence
      (mindTrace (R2.path.IccExtend H.coe_nonneg s) j') = Cs)
    (err1 : ∀ s ∈ Icc 0 t1, experiment.data.toPhysicalNoiseData.data.drive (R1.input s i)
      (R1.mode s i) (mindValue (R1.path.IccExtend H.coe_nonneg s) i) -
        ∑ l, mindRelation (R1.path.IccExtend H.coe_nonneg s) i l *
          mindActivity (R1.path.IccExtend H.coe_nonneg s) l = 0)
    (err2 : ∀ s ∈ Icc 0 t2, experiment.data.toPhysicalNoiseData.data.drive (R2.input s i')
      (R2.mode s i') (mindValue (R2.path.IccExtend H.coe_nonneg s) i') -
        ∑ l, mindRelation (R2.path.IccExtend H.coe_nonneg s) i' l *
          mindActivity (R2.path.IccExtend H.coe_nonneg s) l = 0)
    (dose : R1.exposure i t1 = R2.exposure i' t2) (hCs : 0 < Cs) :
    let β := experiment.data.toPhysicalNoiseData.data.β
    let Wret := mindRelation (R1.path.IccExtend H.coe_nonneg t1) i j
    let Wpred := mindRelation (R2.path.IccExtend H.coe_nonneg t2) i' j'
    let ℓ := R1.exposure i t1
    Wret = Wpred ∧ Wret = Cs * (1 - Real.exp (-(β * ℓ))) ∧
    Wret / Cs = 1 - Real.exp (-(β * ℓ)) ∧ 1 - Wpred / Cs = Real.exp (-(β * ℓ)) ∧
    Wret / Cs + (1 - Wpred / Cs) = 1 ∧
    (∀ w, 0 ≤ w → w < Cs → (w ≤ Wret ↔ -Real.log (1 - w / Cs) ≤ β * ℓ)) ∧
    (∀ w, 0 ≤ w → w < Cs → (Wpred ≤ w ↔ β * ℓ ≤ -Real.log (1 - w / Cs))) ∧
    (∀ ws ds, 0 ≤ ds → ds < ws → ws < Cs → ¬ (ws ≤ Wret ∧ Wpred ≤ ds)) := by
  intro β Wret Wpred ℓ
  have hd := experiment.data.toPhysicalNoiseData.regular
  have h1 : Wret = Cs * (1 - Real.exp (-(β * ℓ))) :=
    R1.frontier_matched hd i j Cs ht1 ht1H start1 pres1 err1
  have h2 : Wpred = Cs * (1 - Real.exp (-(β * ℓ))) := by
    have := R2.frontier_matched hd i' j' Cs ht2 ht2H start2 pres2 err2
    rw [show Wpred = _ from this]
    simp only [ℓ, dose, β]
  have hCne := hCs.ne'
  have hret : Wret / Cs = 1 - Real.exp (-(β * ℓ)) := by rw [h1]; field_simp
  have hpred : 1 - Wpred / Cs = Real.exp (-(β * ℓ)) := by rw [h2]; field_simp; ring
  -- the threshold equivalences
  have hle (w : ℝ) (hw0 : 0 ≤ w) (hwC : w < Cs) :
      (w ≤ Cs * (1 - Real.exp (-(β * ℓ))) ↔ -Real.log (1 - w / Cs) ≤ β * ℓ) := by
    have hpos : 0 < 1 - w / Cs := by rw [sub_pos, div_lt_one hCs]; exact hwC
    rw [neg_le, Real.le_log_iff_exp_le hpos]
    constructor
    · intro h
      have : w / Cs ≤ 1 - Real.exp (-(β * ℓ)) := by rw [div_le_iff₀ hCs]; linarith
      linarith
    · intro h
      have : w / Cs ≤ 1 - Real.exp (-(β * ℓ)) := by linarith
      rw [div_le_iff₀ hCs] at this
      linarith
  have hge (w : ℝ) (hw0 : 0 ≤ w) (hwC : w < Cs) :
      (Cs * (1 - Real.exp (-(β * ℓ))) ≤ w ↔ β * ℓ ≤ -Real.log (1 - w / Cs)) := by
    have hpos : 0 < 1 - w / Cs := by rw [sub_pos, div_lt_one hCs]; exact hwC
    rw [le_neg, Real.log_le_iff_le_exp hpos]
    constructor
    · intro h
      have : 1 - Real.exp (-(β * ℓ)) ≤ w / Cs := by rw [le_div_iff₀ hCs]; linarith
      linarith
    · intro h
      have : 1 - Real.exp (-(β * ℓ)) ≤ w / Cs := by linarith
      rw [le_div_iff₀ hCs] at this
      linarith
  refine ⟨by rw [h1, h2], h1, hret, hpred, by rw [hret, hpred]; ring, ?_, ?_, ?_⟩
  · intro w hw0 hwC; rw [h1]; exact hle w hw0 hwC
  · intro w hw0 hwC; rw [h2]; exact hge w hw0 hwC
  · rintro ws ds hds hdw hwC ⟨hr, hp⟩
    rw [h1] at hr
    rw [h2] at hp
    linarith

/-- RC3 (RC3.2): the action of the row loss matrix 𝖫_i=M{(1-β)𝒞x^T+βx_i Id} on a column v. -/
def rowLoss (M β xi : ℝ) (Cv x v : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ M * ((1 - β) * Cv j * ∑ l, x l * v l + β * xi * v j)

/-- RC3 (RC3.2): the loss operator's transverse and longitudinal rates, the dose and rate forms
and the bijection between binding fractions and written fractions, and the classical endpoints. -/
theorem rc3_rates {M β xi ℓ : ℝ} (Cv x : Fin N → ℝ) (hM : 0 < M) (hx : 0 < xi) (hℓ : 0 < ℓ)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    let Js := ∑ l, Cv l * x l
    let L := 1 - Real.exp (-(β * (M * xi * ℓ)))
    (∀ v, ∑ l, x l * v l = 0 → rowLoss M β xi Cv x v = (M * β * xi) • v) ∧
    rowLoss M β xi Cv x Cv = (M * ((1 - β) * Js + β * xi)) • Cv ∧
    M * ((1 - β) * Js + β * xi) - M * β * xi = (1 - β) * M * Js ∧
    0 < L ∧ L < 1 - Real.exp (-(M * xi * ℓ)) ∧
    β = -Real.log (1 - L) / (M * xi * ℓ) ∧
    (Js ≠ 0 → ((M * ((1 - β) * Js + β * xi) - M * β * xi) / (M * Js) =
      1 + Real.log (1 - L) / (M * xi * ℓ))) ∧
    (∀ L', 0 < L' → L' < 1 - Real.exp (-(M * xi * ℓ)) →
      ∃! β' : ℝ, 0 < β' ∧ β' < 1 ∧ L' = 1 - Real.exp (-(β' * (M * xi * ℓ)))) ∧
    (∀ (C' x' W' : ℝ), writerFactor 0 C' x' 0 W' = 0) ∧
    (∀ (C' x' W' E E' : ℝ), writerFactor 1 C' x' E W' = writerFactor 1 C' x' E' W') ∧
    0 < Real.exp (-(M * xi * ℓ)) := by
  intro Js L
  have hD : 0 < M * xi * ℓ := by positivity
  have hDne := hD.ne'
  have hL1 : 1 - L = Real.exp (-(β * (M * xi * ℓ))) := by simp only [L]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Real.exp_pos _⟩
  · intro v hv
    funext j
    simp only [rowLoss, hv, Pi.smul_apply, smul_eq_mul]
    ring
  · funext j
    simp only [rowLoss, Pi.smul_apply, smul_eq_mul, Js]
    have : ∑ l, x l * Cv l = ∑ l, Cv l * x l := Finset.sum_congr rfl (fun l _ ↦ mul_comm _ _)
    rw [this]
    ring
  · ring
  · simp only [L]
    have : Real.exp (-(β * (M * xi * ℓ))) < 1 := by
      have h := Real.exp_lt_exp.mpr (show -(β * (M * xi * ℓ)) < 0 by nlinarith)
      rwa [Real.exp_zero] at h
    linarith
  · simp only [L]
    have : Real.exp (-(M * xi * ℓ)) < Real.exp (-(β * (M * xi * ℓ))) := by
      rw [Real.exp_lt_exp]; nlinarith
    linarith
  · rw [hL1, Real.log_exp]
    field_simp
  · intro hJ
    rw [hL1, Real.log_exp]
    field_simp
    ring
  · intro L' hL'0 hL'1
    have hpos : 0 < 1 - L' := by
      have := Real.exp_pos (-(M * xi * ℓ)); linarith
    refine ⟨-Real.log (1 - L') / (M * xi * ℓ), ⟨?_, ?_, ?_⟩, ?_⟩
    · apply div_pos _ hD
      rw [neg_pos]
      exact Real.log_neg hpos (by linarith)
    · rw [div_lt_one hD, neg_lt]
      rw [Real.lt_log_iff_exp_lt hpos]
      linarith
    · rw [div_mul_cancel₀ _ hDne, neg_neg, Real.exp_log hpos]
      ring
    · rintro β' ⟨-, -, hβ'⟩
      have : Real.exp (-(β' * (M * xi * ℓ))) = 1 - L' := by linarith
      have hlog := congrArg Real.log this
      rw [Real.log_exp] at hlog
      field_simp
      linarith
  · intro C' x' W'
    simp [writerFactor]
  · intro C' x' W' E E'
    simp [writerFactor]

/-- For any case of noise. At the constant case this theorem is `result_RC3_clause_2`. -/
theorem result_RC3_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {M xi ℓ : ℝ}
    (Cv x : Fin N → ℝ) (hM : 0 < M) (hx : 0 < xi) (hℓ : 0 < ℓ) :
    let β := experiment.data.toPhysicalNoiseData.data.β
    let Js := ∑ l, Cv l * x l
    let L := 1 - Real.exp (-(β * (M * xi * ℓ)))
    (∀ v, ∑ l, x l * v l = 0 → rowLoss M β xi Cv x v = (M * β * xi) • v) ∧
    rowLoss M β xi Cv x Cv = (M * ((1 - β) * Js + β * xi)) • Cv ∧
    M * ((1 - β) * Js + β * xi) - M * β * xi = (1 - β) * M * Js ∧
    0 < L ∧ L < 1 - Real.exp (-(M * xi * ℓ)) ∧
    β = -Real.log (1 - L) / (M * xi * ℓ) ∧
    (Js ≠ 0 → ((M * ((1 - β) * Js + β * xi) - M * β * xi) / (M * Js) =
      1 + Real.log (1 - L) / (M * xi * ℓ))) ∧
    (∀ L', 0 < L' → L' < 1 - Real.exp (-(M * xi * ℓ)) →
      ∃! β' : ℝ, 0 < β' ∧ β' < 1 ∧ L' = 1 - Real.exp (-(β' * (M * xi * ℓ)))) ∧
    (∀ (C' x' W' : ℝ), writerFactor 0 C' x' 0 W' = 0) ∧
    (∀ (C' x' W' E E' : ℝ), writerFactor 1 C' x' E W' = writerFactor 1 C' x' E' W') ∧
    0 < Real.exp (-(M * xi * ℓ)) :=
  rc3_rates Cv x hM hx hℓ experiment.admission.binding_positive experiment.admission.binding_lt_one

/-- For any case of noise. At the constant case this theorem is `result_RC3_clause_4`. -/
theorem result_RC3_clause_4_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i j i' j' : Fin N)
    {t : ℝ} (ht : t ∈ Icc 0 (C.horizon : ℝ)) {ws ds : ℝ}
    (matched : ∀ z ∈ C.run.good, C.run.refCoordinate z (.inl (i, j)) t =
      C.run.refCoordinate z (.inl (i', j')) t)
    (gap : 2 * C.control.error < ws - ds) :
    (∀ z ∈ C.run.good, ¬ (ws ≤ C.run.coordinate z (.inl (i, j)) t ∧
      C.run.coordinate z (.inl (i', j')) t ≤ ds)) ∧
    C.experiment.data.μ.real {z | ws ≤ C.run.coordinate z (.inl (i, j)) t ∧
      C.run.coordinate z (.inl (i', j')) t ≤ ds} ≤ C.control.failure := by
  have hgood : ∀ z ∈ C.run.good, ¬ (ws ≤ C.run.coordinate z (.inl (i, j)) t ∧
      C.run.coordinate z (.inl (i', j')) t ≤ ds) := by
    rintro z hz ⟨h1, h2⟩
    have e1 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (i, j)) t ht)
    have e2 := abs_le.mp (learningRun_coordinate_distance C.run z hz (.inl (i', j')) t ht)
    have hm := matched z hz
    have hE : C.run.control.error = C.control.error := rfl
    linarith [e1.1, e2.2]
  refine ⟨hgood, ?_⟩
  have hsub : {z | ws ≤ C.run.coordinate z (.inl (i, j)) t ∧
      C.run.coordinate z (.inl (i', j')) t ≤ ds} ⊆ C.run.goodᶜ :=
    fun z hz hzg ↦ hgood z hzg hz
  have hspec := learningRun_good_spec C.run
  exact (measureReal_mono hsub).trans hspec.2.2


/-! ### RC2: losing a route against losing its share -/

/-- RC2 (RC2.1): the exact difference of two shares X/(X+G), positive loads, nonnegative
supports. -/
theorem share_difference {X1 X2 G1 G2 : ℝ} (hX1 : 0 ≤ X1) (hX2 : 0 ≤ X2) (hG1 : 0 < G1)
    (hG2 : 0 < G2) :
    X2 / (X2 + G2) - X1 / (X1 + G1) =
      (G1 * (X2 - X1) - X1 * (G2 - G1)) / ((X1 + G1) * (X2 + G2)) := by
  have h1 : X1 + G1 ≠ 0 := by linarith
  have h2 : X2 + G2 ≠ 0 := by linarith
  field_simp
  ring

/-- For any case of noise. At the constant case this theorem is `result_RC2_clause_2`. -/
theorem result_RC2_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R1 R2 : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    (t1 t2 : ℝ) :
    let g := experiment.data.toPhysicalNoiseData.data.activity.g
    let X1 := R1.useful i t1
    let X2 := R2.useful i t2
    let G1 := R1.rest i t1
    let G2 := R2.rest i t2
    let Δ := X2 / (X2 + G2) - X1 / (X1 + G1)
    let num := G1 * (X2 - X1) - X1 * (G2 - G1)
    Δ = num / ((X1 + G1) * (X2 + G2)) ∧ (0 < Δ ↔ 0 < num) ∧ (Δ = 0 ↔ num = 0) ∧
    (Δ < 0 ↔ num < 0) ∧
    (X1 / (X1 + G1) ≤ X2 / (X2 + G2) → R1.target i t1 ≤ R2.target i t2) ∧
    (X1 / (X1 + G1) ≤ g → X2 / (X2 + G2) ≤ g → R1.target i t1 = 0 ∧ R2.target i t2 = 0) := by
  intro g X1 X2 G1 G2 Δ num
  have hX1 : 0 ≤ X1 := R1.useful_nonneg i t1
  have hX2 : 0 ≤ X2 := R2.useful_nonneg i t2
  have hG1 : 0 < G1 := R1.rest_pos i t1
  have hG2 : 0 < G2 := R2.rest_pos i t2
  have hD : 0 < (X1 + G1) * (X2 + G2) := mul_pos (by linarith) (by linarith)
  have hΔ : Δ = num / ((X1 + G1) * (X2 + G2)) := share_difference hX1 hX2 hG1 hG2
  refine ⟨hΔ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΔ, lt_div_iff₀ hD, zero_mul]
  · rw [hΔ, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hD.ne', fun h ↦ Or.inl h⟩
  · rw [hΔ, div_lt_iff₀ hD, zero_mul]
  · intro h
    rw [R1.target_share i t1, R2.target_share i t2]
    exact max_le_max (by linarith) le_rfl
  · intro h1 h2
    rw [R1.target_share i t1, R2.target_share i t2]
    exact ⟨max_eq_right (by linarith), max_eq_right (by linarith)⟩

/-- RC2 (RC2.4, RC2.2): from a probe onset p, the reference activity after τ is
e^{-ντ}x(p)+ν∫_0^τe^{-ν(τ-u)}[X/(X+G)-g]_+(p+u)du. -/
theorem LearningReference.activity_from (R : LearningReference d H) (i : Fin N) {p τ : ℝ}
    (hp : 0 ≤ p) (hτ : 0 ≤ τ) (hH : p + τ ≤ H) :
    mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
      Real.exp (-d.activity.ν * τ) * mindActivity (R.path.IccExtend H.coe_nonneg p) i +
      d.activity.ν * ∫ u in (0:ℝ)..τ, Real.exp (-d.activity.ν * (τ - u)) *
        max (R.useful i (p + u) / (R.useful i (p + u) + R.rest i (p + u)) - d.activity.g) 0 := by
  have h := learningReference_activity_shift R i hp (le_add_of_nonneg_right hτ) hH
  change mindActivity _ i = _ at h
  unfold mindActivity at h ⊢
  rw [h]
  congr 2
  · ring_nf
  · have hc := intervalIntegral.integral_comp_add_left
      (fun s ↦ Real.exp (-d.activity.ν * (p + τ - s)) * R.target i s) p (a := 0) (b := τ)
    simp only [add_zero] at hc
    rw [← hc]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [R.target_share i (p + u)]
    congr 2
    ring

/-- RC2 (RC2.4): the reference probe margin: the largest reference activity of content i over
the probe [p,p+ℓ] less the awareness level α. -/
def LearningReference.probeMargin (R : LearningReference d H) (i : Fin N) (α p ℓ : ℝ) : ℝ :=
  sSup ((fun τ ↦ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) '' Icc 0 ℓ) - α

theorem LearningReference.probeMargin_spec (R : LearningReference d H) (i : Fin N)
    (α p ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔
      0 ≤ R.probeMargin i α p ℓ) ∧
    (∀ τ ∈ Icc 0 ℓ, mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i ≤
      R.probeMargin i α p ℓ + α) ∧
    ∃ τ ∈ Icc 0 ℓ, mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
      R.probeMargin i α p ℓ + α := by
  set f := fun τ ↦ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i with hf
  have hfc : Continuous f :=
    ((continuous_apply _).comp (R.path.IccExtend H.coe_nonneg).continuous).comp
      (continuous_const.add continuous_id)
  have hK : IsCompact (f '' Icc 0 ℓ) := isCompact_Icc.image hfc
  have hne : (f '' Icc 0 ℓ).Nonempty := ⟨f 0, 0, left_mem_Icc.mpr hℓ, rfl⟩
  have hbdd := hK.bddAbove
  have hmem := hK.sSup_mem hne
  have hle : ∀ τ ∈ Icc 0 ℓ, f τ ≤ sSup (f '' Icc 0 ℓ) := fun τ hτ ↦ le_csSup hbdd ⟨τ, hτ, rfl⟩
  obtain ⟨τm, hτm, hτeq⟩ := hmem
  unfold LearningReference.probeMargin
  refine ⟨⟨fun ⟨τ, hτ, h⟩ ↦ by linarith [hle τ hτ], fun h ↦ ⟨τm, hτm, by
    change α ≤ f τm; rw [hτeq]; linarith⟩⟩, fun τ hτ ↦ by linarith [hle τ hτ], τm, hτm, ?_⟩
  change f τm = _
  rw [hτeq]; ring

/-- For any case of noise. At the constant case this theorem is `result_RC2_clause_5`. -/
theorem result_RC2_clause_5_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N) {α p ℓ : ℝ}
    (hp : 0 ≤ p) (hℓ : 0 ≤ ℓ) (hpℓ : p + ℓ ≤ H) :
    let ν := experiment.data.toPhysicalNoiseData.data.activity.ν
    let g := experiment.data.toPhysicalNoiseData.data.activity.g
    (∀ τ ∈ Icc 0 ℓ, mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
      Real.exp (-ν * τ) * mindActivity (R.path.IccExtend H.coe_nonneg p) i +
      ν * ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) *
        max (R.useful i (p + u) / (R.useful i (p + u) + R.rest i (p + u)) - g) 0) ∧
    ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔
      0 ≤ R.probeMargin i α p ℓ) :=
  ⟨fun τ hτ ↦ R.activity_from i hp hτ.1 (by linarith [hτ.2]),
    (R.probeMargin_spec i α p ℓ hℓ).1⟩

/-- For any case of noise. At the constant case this theorem is `result_RC2_clause_5_live`. -/
theorem result_RC2_clause_5_live_general (C : NoiseLearning Ω N n T Λ J 𝒩) (i : Fin N)
    {α p ℓ : ℝ} (hp : 0 ≤ p) (hℓ : 0 ≤ ℓ) (hpℓ : p + ℓ ≤ C.horizon) :
    let hit := {z | ∃ τ ∈ Icc 0 ℓ, α ≤ C.run.coordinate z (.inr (.inl i)) (p + τ)}
    ((∀ z ∈ C.run.good, C.control.error < (C.reference z).probeMargin i α p ℓ) →
      (C.run.good ⊆ hit ∧ 1 - C.control.failure ≤ C.experiment.data.μ.real hit)) ∧
    ((∀ z ∈ C.run.good, (C.reference z).probeMargin i α p ℓ < -C.control.error) →
      (hit ⊆ C.run.goodᶜ ∧ C.experiment.data.μ.real hit ≤ C.control.failure)) := by
  intro hit
  have hspec := learningRun_good_spec C.run
  have hpℓ' : p + ℓ ≤ (C.run.horizon : ℝ) := hpℓ
  have hdist (z : Ω) (hz : z ∈ C.run.good) (τ : ℝ) (hτ : τ ∈ Icc 0 ℓ) :=
    abs_le.mp (learningRun_coordinate_distance C.run z hz (.inr (.inl i)) (p + τ)
      ⟨by linarith [hτ.1], by linarith [hτ.2, hpℓ']⟩)
  constructor
  · intro hm
    have hsub : C.run.good ⊆ hit := by
      intro z hz
      obtain ⟨-, -, τ, hτ, heq⟩ := (C.reference z).probeMargin_spec i α p ℓ hℓ
      refine ⟨τ, hτ, ?_⟩
      have h1 := (hdist z hz τ hτ).1
      have hE : C.run.control.error = C.control.error := rfl
      have := hm z hz
      change α ≤ C.run.coordinate z (.inr (.inl i)) (p + τ)
      have href : C.run.refCoordinate z (.inr (.inl i)) (p + τ) =
          (C.reference z).probeMargin i α p ℓ + α := heq
      linarith
    exact ⟨hsub, hspec.2.1.trans (measureReal_mono hsub)⟩
  · intro hm
    have hsub : hit ⊆ C.run.goodᶜ := by
      intro z ⟨τ, hτ, hα⟩ hz
      obtain ⟨-, hle, -⟩ := (C.reference z).probeMargin_spec i α p ℓ hℓ
      have h2 := (hdist z hz τ hτ).2
      have hE : C.run.control.error = C.control.error := rfl
      have := hm z hz
      have href : C.run.refCoordinate z (.inr (.inl i)) (p + τ) ≤
          (C.reference z).probeMargin i α p ℓ + α := hle τ hτ
      linarith
    exact ⟨hsub, (measureReal_mono hsub).trans hspec.2.2⟩

/-- RC2 (RC2.5): a load G(d)=G_∞+G_0e^{-λd} falls to a threshold G_* at the logarithmic delay,
is there from the start, or never reaches it. -/
theorem recovery_delay {Ginf G0 Gs lam : ℝ} (hG0 : 0 < G0) (hlam : 0 < lam) :
    (Ginf < Gs → Gs < Ginf + G0 → ∀ dl : ℝ,
      (Ginf + G0 * Real.exp (-lam * dl) ≤ Gs ↔ lam⁻¹ * Real.log (G0 / (Gs - Ginf)) ≤ dl)) ∧
    (Ginf + G0 ≤ Gs → ∀ dl : ℝ, 0 ≤ dl → Ginf + G0 * Real.exp (-lam * dl) ≤ Gs) ∧
    (Gs ≤ Ginf → ∀ dl : ℝ, Gs < Ginf + G0 * Real.exp (-lam * dl)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 _ dl
    have hpos : 0 < Gs - Ginf := by linarith
    have hq : 0 < (Gs - Ginf) / G0 := div_pos hpos hG0
    have hlog : Real.log (G0 / (Gs - Ginf)) = -Real.log ((Gs - Ginf) / G0) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog, inv_mul_le_iff₀ hlam]
    constructor
    · intro h
      have : Real.exp (-lam * dl) ≤ (Gs - Ginf) / G0 := by rw [le_div_iff₀ hG0]; linarith
      have := (Real.le_log_iff_exp_le hq).mpr this
      linarith
    · intro h
      have h' : -lam * dl ≤ Real.log ((Gs - Ginf) / G0) := by linarith
      have := (Real.le_log_iff_exp_le hq).mp h'
      rw [le_div_iff₀ hG0] at this
      linarith
  · intro h dl hdl
    have : Real.exp (-lam * dl) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    nlinarith
  · intro h dl
    have := mul_pos hG0 (Real.exp_pos (-lam * dl))
    linarith

/-- For any case of noise. At the constant case this theorem is `result_RC2_clause_7`. -/
theorem result_RC2_clause_7_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N)
    {p ℓ Xs Gc α : ℝ} (hp : 0 ≤ p) (hℓ : 0 < ℓ) (hpℓ : p + ℓ ≤ H) (hXs : 0 < Xs)
    (hconst : ∀ s ∈ Ioc p (p + ℓ), R.useful i s = Xs ∧ R.rest i s = Gc)
    (hentry : mindActivity (R.path.IccExtend H.coe_nonneg p) i < α) :
    let ν := experiment.data.toPhysicalNoiseData.data.activity.ν
    let g := experiment.data.toPhysicalNoiseData.data.activity.g
    let xs := mindActivity (R.path.IccExtend H.coe_nonneg p) i
    let need := (α - Real.exp (-ν * ℓ) * xs) / (1 - Real.exp (-ν * ℓ))
    let Gs := Xs * (1 - g - need) / (g + need)
    0 < need ∧
    (g + need < 1 →
      ((∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔ Gc ≤ Gs)) := by
  intro ν g xs need Gs
  have hν : 0 < ν := experiment.data.toPhysicalNoiseData.data.activity.ν_pos
  have hg : 0 < g := experiment.data.toPhysicalNoiseData.data.activity.g_pos
  have hxs : 0 ≤ xs := (R.physical _).1 i
  have he1 : Real.exp (-ν * ℓ) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -ν * ℓ < 0 by nlinarith)
    rwa [Real.exp_zero] at h
  have he0 := Real.exp_pos (-ν * ℓ)
  have hden : 0 < 1 - Real.exp (-ν * ℓ) := by linarith
  have hnum : 0 < α - Real.exp (-ν * ℓ) * xs := by nlinarith
  have hneed : 0 < need := div_pos hnum hden
  refine ⟨hneed, fun hq ↦ ?_⟩
  have hGc : 0 < Gc := by
    have := (hconst (p + ℓ) ⟨by linarith, le_rfl⟩).2
    rw [← this]; exact R.rest_pos i _
  set Tc := max (Xs / (Xs + Gc) - g) 0 with hTc
  have htarget : ∀ s ∈ Ioc p (p + ℓ), R.target i s = Tc := by
    intro s hs
    rw [R.target_share i s, (hconst s hs).1, (hconst s hs).2]
  have hval (τ : ℝ) (hτ : τ ∈ Icc 0 ℓ) :
      mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
        Tc + (xs - Tc) * Real.exp (-ν * τ) := by
    have h := learningReference_activity_const R i (c := Tc) hp (le_add_of_nonneg_right hτ.1)
      (by linarith [hτ.2]) (fun s hs ↦ htarget s ⟨hs.1, hs.2.trans (by linarith [hτ.2])⟩)
    change R.path.IccExtend H.coe_nonneg (p + τ) (.inr (.inl i)) = _
    rw [h, add_sub_cancel_left]
    rfl
  -- recall exactly when the held target reaches need
  have hrecall : (∃ τ ∈ Icc 0 ℓ, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i) ↔
      need ≤ Tc := by
    have hα : α = need * (1 - Real.exp (-ν * ℓ)) + xs * Real.exp (-ν * ℓ) := by
      have : need * (1 - Real.exp (-ν * ℓ)) = α - Real.exp (-ν * ℓ) * xs :=
        div_mul_cancel₀ _ hden.ne'
      linarith
    constructor
    · rintro ⟨τ, hτ, h⟩
      rw [hval τ hτ] at h
      by_contra hlt
      push Not at hlt
      have heτ : Real.exp (-ν * ℓ) ≤ Real.exp (-ν * τ) := Real.exp_le_exp.mpr (by nlinarith [hτ.2])
      have heτ1 : Real.exp (-ν * τ) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hτ.1]
      rcases le_or_gt Tc xs with hx | hx
      · nlinarith
      · nlinarith
    · intro h
      refine ⟨ℓ, ⟨hℓ.le, le_rfl⟩, ?_⟩
      rw [hval ℓ ⟨hℓ.le, le_rfl⟩]
      nlinarith
  rw [hrecall]
  have hgn : 0 < g + need := by linarith
  have hpool : 0 < Xs + Gc := by linarith
  constructor
  · intro h
    have h1 : need ≤ Xs / (Xs + Gc) - g := by
      rcases le_max_iff.mp h with h | h
      · exact h
      · linarith
    have h2 : (g + need) * (Xs + Gc) ≤ Xs := by
      have := (le_div_iff₀ hpool).mp (by linarith : g + need ≤ Xs / (Xs + Gc))
      linarith
    rw [le_div_iff₀ hgn]
    nlinarith
  · intro h
    rw [le_div_iff₀ hgn] at h
    have h2 : g + need ≤ Xs / (Xs + Gc) := by
      rw [le_div_iff₀ hpool]; nlinarith
    exact le_max_of_le_left (by linarith)

/-- RC2 (RC2.3): the symmetric two-part allocation of four matched probabilities, the
interaction, and the two orderings that put it wholly on one part. -/
theorem allocation_identities (p11 p12 p21 p22 : ℝ) :
    let Δs := ((p21 - p11) + (p22 - p12)) / 2
    let Δl := ((p12 - p11) + (p22 - p21)) / 2
    let I := p22 - p21 - p12 + p11
    p22 - p11 = Δs + Δl ∧ Δs = (p21 - p11) + I / 2 ∧ Δl = (p12 - p11) + I / 2 ∧
    p22 - p21 = (p12 - p11) + I ∧ p22 - p12 = (p21 - p11) + I ∧
    p22 - p11 = (p21 - p11) + (p22 - p21) ∧ p22 - p11 = (p12 - p11) + (p22 - p12) := by
  intro Δs Δl I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Δs, Δl, I]) <;> ring

/-- RC2 (RC2.2): the raw input's change between two states, split into the tested link, the
cue's activity, drive, residue and every other sender. -/
theorem raw_input_change (e1 e2 r1 r2 : Fin N → ℝ) (W1 W2 : Fin N → Fin N → ℝ)
    (x1 x2 : Fin N → ℝ) (i c : Fin N) :
    rawInput e2 r2 W2 x2 i - rawInput e1 r1 W1 x1 i =
      x1 c * (W2 i c - W1 i c) + W2 i c * (x2 c - x1 c) + (e2 i - e1 i) + (r2 i - r1 i) +
      ∑ j ∈ Finset.univ.erase c, (x1 j * (W2 i j - W1 i j) + W2 i j * (x2 j - x1 j)) := by
  unfold rawInput
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  rw [show ∑ j ∈ Finset.univ.erase c, (x1 j * (W2 i j - W1 i j) + W2 i j * (x2 j - x1 j)) =
      ∑ j ∈ Finset.univ.erase c, W2 i j * x2 j - ∑ j ∈ Finset.univ.erase c, W1 i j * x1 j by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ ↦ by ring)]
  ring

/-- RC2 (RC2.2): a transform nondecreasing on ℝ (zero below zero, increasing above) changes by a
nonnegative divided difference times the raw-input change, and not at all when they coincide. -/
theorem transform_divided_difference (ψ : InputTransform) (I1 I2 : ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ ψ.ψ I2 - ψ.ψ I1 = q * (I2 - I1) := by
  have hmono : Monotone ψ.ψ := by
    intro a b hab
    rcases le_or_gt a 0 with ha | ha
    · rw [ψ.zero_of_nonpos a ha]; exact ψ.nonneg b
    · exact ψ.increasing.monotoneOn ha (ha.trans_le hab) hab
  rcases eq_or_ne I1 I2 with h | h
  · exact ⟨0, le_rfl, by rw [h]; ring⟩
  · refine ⟨(ψ.ψ I2 - ψ.ψ I1) / (I2 - I1), ?_, ?_⟩
    · rcases lt_or_gt_of_ne h with h | h
      · exact div_nonneg (by linarith [hmono h.le]) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith [hmono h.le]) (by linarith)
    · field_simp [sub_ne_zero.mpr h.symm]

/-- For any case of noise. At the constant case this theorem is `result_RC2_clause_3`. -/
theorem result_RC2_clause_3_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R1 R2 : LearningReference experiment.data.toPhysicalNoiseData.data H) (i c : Fin N)
    {p1 p2 τ : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hτ : 0 ≤ τ) (h1 : p1 + τ ≤ H)
    (h2 : p2 + τ ≤ H) :
    let d := experiment.data.toPhysicalNoiseData.data
    let s1 := R1.path.IccExtend H.coe_nonneg (p1 + τ)
    let s2 := R2.path.IccExtend H.coe_nonneg (p2 + τ)
    let e1 := fun j ↦ d.drive (R1.input (p1 + τ) j) (R1.mode (p1 + τ) j) (mindValue s1 j)
    let e2 := fun j ↦ d.drive (R2.input (p2 + τ) j) (R2.mode (p2 + τ) j) (mindValue s2 j)
    let r1 := fun j ↦ d.residue (mindTrace s1 j)
    let r2 := fun j ↦ d.residue (mindTrace s2 j)
    let I1 := rawInput e1 r1 (mindRelation s1) (mindActivity s1) i
    let I2 := rawInput e2 r2 (mindRelation s2) (mindActivity s2) i
    let link := mindActivity s1 c * (mindRelation s2 i c - mindRelation s1 i c)
    let rest := mindRelation s2 i c * (mindActivity s2 c - mindActivity s1 c) + (e2 i - e1 i) +
      (r2 i - r1 i) + ∑ j ∈ Finset.univ.erase c, (mindActivity s1 j *
        (mindRelation s2 i j - mindRelation s1 i j) + mindRelation s2 i j *
          (mindActivity s2 j - mindActivity s1 j))
    let ν := d.activity.ν
    let a1 := fun u ↦ mindActivity (R1.path.IccExtend H.coe_nonneg (p1 + u)) i
    let a2 := fun u ↦ mindActivity (R2.path.IccExtend H.coe_nonneg (p2 + u)) i
    I2 - I1 = link + rest ∧
    R1.useful i (p1 + τ) = d.transform.ψ I1 ∧ R2.useful i (p2 + τ) = d.transform.ψ I2 ∧
    (∃ q : ℝ, 0 ≤ q ∧ R2.useful i (p2 + τ) - R1.useful i (p1 + τ) = q * link + q * rest ∧
      (I1 = I2 → R2.useful i (p2 + τ) - R1.useful i (p1 + τ) = 0)) ∧
    a2 τ - a1 τ = Real.exp (-ν * τ) * (a2 0 - a1 0) +
      ν * ((∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) * R2.target i (p2 + u)) -
        ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) * R1.target i (p1 + u)) := by
  intro d s1 s2 e1 e2 r1 r2 I1 I2 link rest ν a1 a2
  have hI : I2 - I1 = link + rest := by
    have := raw_input_change e1 e2 r1 r2 (mindRelation s1) (mindRelation s2) (mindActivity s1)
      (mindActivity s2) i c
    simp only [I1, I2, link, rest]
    rw [this]
    ring
  have hU1 : R1.useful i (p1 + τ) = d.transform.ψ I1 := rfl
  have hU2 : R2.useful i (p2 + τ) = d.transform.ψ I2 := rfl
  obtain ⟨q, hq, hqe⟩ := transform_divided_difference d.transform I1 I2
  refine ⟨hI, hU1, hU2, ⟨q, hq, by rw [hU1, hU2, hqe, hI]; ring, fun h ↦ by rw [hU1, hU2, h]; ring⟩,
    ?_⟩
  have hshift (R : LearningReference d H) (p : ℝ) (hp : 0 ≤ p) (hpH : p + τ ≤ H) :
      mindActivity (R.path.IccExtend H.coe_nonneg (p + τ)) i =
        Real.exp (-ν * τ) * mindActivity (R.path.IccExtend H.coe_nonneg (p + 0)) i +
        ν * ∫ u in (0:ℝ)..τ, Real.exp (-ν * (τ - u)) * R.target i (p + u) := by
    have h := learningReference_activity_shift R i hp (le_add_of_nonneg_right hτ) hpH
    change mindActivity _ i = _ at h
    unfold mindActivity at h ⊢
    rw [h, add_zero]
    congr 2
    · simp only [ν]; ring_nf
    · have hc := intervalIntegral.integral_comp_add_left
        (fun s ↦ Real.exp (-d.activity.ν * (p + τ - s)) * R.target i s) p (a := 0) (b := τ)
      simp only [add_zero] at hc
      rw [← hc]
      apply intervalIntegral.integral_congr
      intro u _
      simp only [ν]
      congr 2
      ring
  simp only [a1, a2]
  rw [hshift R1 p1 hp1 h1, hshift R2 p2 hp2 h2]
  ring


/-! ### RC1: counts and delays of first success and first failure -/

/-- RC1 (RC1.3, RC1.6): the probability that content i reaches the awareness level during the
window [a,b] of the run (a hit at its onset included). -/
def recallProbability (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (i : Fin N) (a b : ℝ) : ℝ :=
  S.μ.real {z | ∃ s ∈ Icc a b, S.reads.awarenessBar ≤ mindActivity ((S.globalData z).state s) i}

/-- RC1 (RC1.6): the first count k satisfying P, infinite when none does. -/
def firstCount (P : ℕ → Prop) : ℕ∞ := ⨅ (k : ℕ) (_ : P k), (k : ℕ∞)

/-- RC1 (RC1.6): the first delay at or after d0 satisfying P (an infimum), infinite when none
does. -/
def firstDelay (d0 : ℝ) (P : ℝ → Prop) : EReal := ⨅ (dl : ℝ) (_ : d0 ≤ dl ∧ P dl), (dl : EReal)

theorem firstCount_anti {P Q : ℕ → Prop} (h : ∀ k, P k → Q k) : firstCount Q ≤ firstCount P :=
  iInf₂_mono' fun k hk ↦ ⟨k, h k hk, le_rfl⟩

theorem firstDelay_anti (d0 : ℝ) {P Q : ℝ → Prop} (h : ∀ dl, P dl → Q dl) :
    firstDelay d0 Q ≤ firstDelay d0 P :=
  iInf₂_mono' fun dl hd ↦ ⟨dl, ⟨hd.1, h dl hd.2⟩, le_rfl⟩

/-- RC1 (RC1.6): for any sequences with L ≤ p ≤ U, the set inclusions give the count and delay
bounds; no monotonicity of p is used. -/
theorem first_bounds (p L U : ℕ → ℝ) (pd Ld Ud : ℝ → ℝ) (π d0 : ℝ)
    (hb : ∀ k, L k ≤ p k ∧ p k ≤ U k) (hbd : ∀ dl, Ld dl ≤ pd dl ∧ pd dl ≤ Ud dl) :
    firstCount (fun k ↦ π ≤ U k) ≤ firstCount (fun k ↦ π ≤ p k) ∧
    firstCount (fun k ↦ π ≤ p k) ≤ firstCount (fun k ↦ π ≤ L k) ∧
    firstDelay d0 (fun dl ↦ Ld dl < π) ≤ firstDelay d0 (fun dl ↦ pd dl < π) ∧
    firstDelay d0 (fun dl ↦ pd dl < π) ≤ firstDelay d0 (fun dl ↦ Ud dl < π) :=
  ⟨firstCount_anti fun k h ↦ h.trans (hb k).2, firstCount_anti fun k h ↦ h.trans (hb k).1,
    firstDelay_anti d0 fun dl h ↦ (hbd dl).1.trans_lt h,
    firstDelay_anti d0 fun dl h ↦ (hbd dl).2.trans_lt h⟩

/-! ### RC4: one scalar affine comparison -/

/-- RC4 (paragraph 3): a lesson relaxing a weight toward its rest w at rate γ for duration ℓ. -/
def relaxLesson (γ w ℓ W : ℝ) : ℝ := w + (W - w) * Real.exp (-γ * ℓ)

/-- RC4 (paragraph 3): each lesson is the descent of γ(W-w)²/2, and the order contrast of two
lessons is (1-e^{-γ₁ℓ₁})(1-e^{-γ₂ℓ₂})(w₂-w₁). -/
theorem relax_order (γ1 γ2 ℓ1 ℓ2 w1 w2 W0 : ℝ) :
    (∀ γ w W t, HasDerivAt (fun s ↦ relaxLesson γ w s W) (-γ * (relaxLesson γ w t W - w)) t) ∧
    (∀ γ w W : ℝ, HasDerivAt (fun V : ℝ ↦ γ * (V - w) ^ 2 / 2) (γ * (W - w)) W) ∧
    relaxLesson γ2 w2 ℓ2 (relaxLesson γ1 w1 ℓ1 W0) -
        relaxLesson γ1 w1 ℓ1 (relaxLesson γ2 w2 ℓ2 W0) =
      (1 - Real.exp (-γ1 * ℓ1)) * (1 - Real.exp (-γ2 * ℓ2)) * (w2 - w1) ∧
    (0 < γ1 * ℓ1 → 0 < γ2 * ℓ2 → w1 ≠ w2 →
      relaxLesson γ2 w2 ℓ2 (relaxLesson γ1 w1 ℓ1 W0) ≠
        relaxLesson γ1 w1 ℓ1 (relaxLesson γ2 w2 ℓ2 W0)) := by
  have hcontrast : relaxLesson γ2 w2 ℓ2 (relaxLesson γ1 w1 ℓ1 W0) -
      relaxLesson γ1 w1 ℓ1 (relaxLesson γ2 w2 ℓ2 W0) =
      (1 - Real.exp (-γ1 * ℓ1)) * (1 - Real.exp (-γ2 * ℓ2)) * (w2 - w1) := by
    unfold relaxLesson; ring
  refine ⟨?_, ?_, hcontrast, ?_⟩
  · intro γ w W t
    have h1 : HasDerivAt (fun s ↦ -γ * s) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    have h2 := (h1.exp.const_mul (W - w)).const_add w
    have hf : (fun s ↦ relaxLesson γ w s W) = fun s ↦ w + (W - w) * Real.exp (-γ * s) := rfl
    rw [hf]
    convert h2 using 1
    unfold relaxLesson
    ring
  · intro γ w W
    have h1 := ((hasDerivAt_id' W).sub_const w).mul ((hasDerivAt_id' W).sub_const w)
    have h2 := (h1.const_mul γ).div_const 2
    convert h2 using 1
    · funext V
      change γ * (V - w) ^ 2 / 2 = γ * ((V - w) * (V - w)) / 2
      ring
    · ring
  · intro h1 h2 hw heq
    have hz := hcontrast
    rw [heq, sub_self] at hz
    have e1 : Real.exp (-γ1 * ℓ1) < 1 := by
      have := Real.exp_lt_exp.mpr (show -γ1 * ℓ1 < 0 by linarith)
      rwa [Real.exp_zero] at this
    have e2 : Real.exp (-γ2 * ℓ2) < 1 := by
      have := Real.exp_lt_exp.mpr (show -γ2 * ℓ2 < 0 by linarith)
      rwa [Real.exp_zero] at this
    have : (1 - Real.exp (-γ1 * ℓ1)) * (1 - Real.exp (-γ2 * ℓ2)) * (w2 - w1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (sub_ne_zero.mpr (Ne.symm hw))
    exact this hz.symm


/-! ### RC4: the affine evaluation of lesson order (RC4.4) -/

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- RC4 (RC4.4): the augmented generator 𝖩 of the affine lesson Ż=𝖧Z+𝐝 on E×ℝ,
𝖩(Z,c)=(𝖧Z+c𝐝,0). -/
def augmented (Hm : E →L[ℝ] E) (dv : E) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.inl ℝ E ℝ).comp (Hm.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight dv)

/-- RC4 (RC4.4): the endpoint of the affine lesson after duration ℓ from Z0:
pr e^{ℓ𝖩}(Z0,1). -/
def affineLesson (Hm : E →L[ℝ] E) (dv : E) (ℓ : ℝ) (Z0 : E) : E :=
  (NormedSpace.exp (ℓ • augmented Hm dv) (Z0, 1)).1

/-- RC4 (RC4.4): the derivative in time of e^{t𝖩}v is 𝖩e^{t𝖩}v. -/
theorem exp_apply_hasDerivAt (A : (E × ℝ) →L[ℝ] (E × ℝ)) (v : E × ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) v) (A (NormedSpace.exp (t • A) v)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t v)
  convert h using 1
  rw [map_zero, add_zero]
  rfl

/-- RC4 (RC4.4): the augmented flow keeps its last coordinate. -/
theorem augmented_exp_snd (Hm : E →L[ℝ] E) (dv : E) (t : ℝ) (v : E × ℝ) :
    (NormedSpace.exp (t • augmented Hm dv) v).2 = v.2 := by
  set f := fun u : ℝ ↦ (NormedSpace.exp (u • augmented Hm dv) v).2 with hf
  have hd (u : ℝ) : HasDerivAt f 0 u := by
    have h := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt u
      (exp_apply_hasDerivAt (augmented Hm dv) v u)
    have h2 : HasDerivAt f ((ContinuousLinearMap.snd ℝ E ℝ)
        (augmented Hm dv (NormedSpace.exp (u • augmented Hm dv) v))) u := h
    have happ (w : E × ℝ) : augmented Hm dv w = (Hm w.1 + w.2 • dv, 0) := rfl
    simpa [happ] using h2
  have hc := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
    (fun u ↦ (hd u).deriv) t 0
  change f t = v.2
  rw [hc]
  simp [f, NormedSpace.exp_zero]

/-- RC4 (RC4.4): the augmented flow solves the affine lesson Ż=𝖧Z+𝐝 from Z0. -/
theorem affineLesson_hasDerivAt (Hm : E →L[ℝ] E) (dv : E) (Z0 : E) (t : ℝ) :
    HasDerivAt (fun u ↦ affineLesson Hm dv u Z0) (Hm (affineLesson Hm dv t Z0) + dv) t ∧
    affineLesson Hm dv 0 Z0 = Z0 := by
  constructor
  · have h := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t
      (exp_apply_hasDerivAt (augmented Hm dv) (Z0, 1) t)
    have hs := augmented_exp_snd Hm dv t (Z0, 1)
    have happ (w : E × ℝ) : augmented Hm dv w = (Hm w.1 + w.2 • dv, 0) := rfl
    simp only [Function.comp_def, ContinuousLinearMap.coe_fst', happ, hs,
      one_smul] at h
    exact h
  · simp [affineLesson, NormedSpace.exp_zero]

/-- RC4 (RC4.4): the augmented flow is the only solution of the affine lesson Ż=𝖧Z+𝐝 with
Z(0)=Z0: any differentiable path solving it from Z0 is t ↦ pr e^{t𝖩}(Z0,1). -/
theorem affineLesson_unique (Hm : E →L[ℝ] E) (dv Z0 : E) (Z : ℝ → E)
    (hZ : ∀ t, HasDerivAt Z (Hm (Z t) + dv) t) (h0 : Z 0 = Z0) :
    Z = fun t ↦ affineLesson Hm dv t Z0 := by
  have hlip : ∀ t : ℝ, LipschitzOnWith ‖Hm‖₊ (fun z : E ↦ Hm z + dv) univ := by
    intro t
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub, coe_nnnorm]
    exact Hm.le_opNorm (x - y)
  exact ODE_solution_unique_univ (v := fun _ z ↦ Hm z + dv) (s := fun _ ↦ univ) (t₀ := 0) hlip
    (fun t ↦ ⟨hZ t, mem_univ _⟩)
    (fun t ↦ ⟨(affineLesson_hasDerivAt Hm dv Z0 t).1, mem_univ _⟩)
    (by rw [h0, (affineLesson_hasDerivAt Hm dv Z0 0).2])

/-- RC4 (RC4.4): one lesson after another is the product of the two augmented exponentials. -/
theorem affineLesson_comp (H1 H2 : E →L[ℝ] E) (d1 d2 : E) (ℓ1 ℓ2 : ℝ) (Z0 : E) :
    affineLesson H2 d2 ℓ2 (affineLesson H1 d1 ℓ1 Z0) =
      ((NormedSpace.exp (ℓ2 • augmented H2 d2) * NormedSpace.exp (ℓ1 • augmented H1 d1))
        (Z0, 1)).1 := by
  have h1 : NormedSpace.exp (ℓ1 • augmented H1 d1) (Z0, 1) = (affineLesson H1 d1 ℓ1 Z0, 1) := by
    ext
    · rfl
    · exact augmented_exp_snd H1 d1 ℓ1 (Z0, 1)
  change _ = (NormedSpace.exp (ℓ2 • augmented H2 d2)
    (NormedSpace.exp (ℓ1 • augmented H1 d1) (Z0, 1))).1
  rw [h1]
  rfl

/-- RC4 (RC4.4): the order contrast, its vanishing at every start exactly when the two
augmented exponentials commute, and at every pair of positive durations exactly when the
augmented generators commute. -/
theorem affine_order_contrast (H1 H2 : E →L[ℝ] E) (d1 d2 : E) :
    let J1 := augmented H1 d1
    let J2 := augmented H2 d2
    (∀ ℓ1 ℓ2 Z0, affineLesson H2 d2 ℓ2 (affineLesson H1 d1 ℓ1 Z0) -
        affineLesson H1 d1 ℓ1 (affineLesson H2 d2 ℓ2 Z0) =
      ((NormedSpace.exp (ℓ2 • J2) * NormedSpace.exp (ℓ1 • J1) -
        NormedSpace.exp (ℓ1 • J1) * NormedSpace.exp (ℓ2 • J2)) (Z0, 1)).1) ∧
    (∀ ℓ1 ℓ2, (∀ Z0, affineLesson H2 d2 ℓ2 (affineLesson H1 d1 ℓ1 Z0) =
        affineLesson H1 d1 ℓ1 (affineLesson H2 d2 ℓ2 Z0)) ↔
      NormedSpace.exp (ℓ2 • J2) * NormedSpace.exp (ℓ1 • J1) =
        NormedSpace.exp (ℓ1 • J1) * NormedSpace.exp (ℓ2 • J2)) ∧
    ((∀ ℓ1 ℓ2 : ℝ, 0 < ℓ1 → 0 < ℓ2 →
      NormedSpace.exp (ℓ2 • J2) * NormedSpace.exp (ℓ1 • J1) =
        NormedSpace.exp (ℓ1 • J1) * NormedSpace.exp (ℓ2 • J2)) ↔ J2 * J1 = J1 * J2) := by
  intro J1 J2
  have hcontrast : ∀ ℓ1 ℓ2 Z0, affineLesson H2 d2 ℓ2 (affineLesson H1 d1 ℓ1 Z0) -
      affineLesson H1 d1 ℓ1 (affineLesson H2 d2 ℓ2 Z0) =
      ((NormedSpace.exp (ℓ2 • J2) * NormedSpace.exp (ℓ1 • J1) -
        NormedSpace.exp (ℓ1 • J1) * NormedSpace.exp (ℓ2 • J2)) (Z0, 1)).1 := by
    intro ℓ1 ℓ2 Z0
    rw [affineLesson_comp, affineLesson_comp]
    rfl
  refine ⟨hcontrast, ?_, ?_⟩
  · intro ℓ1 ℓ2
    constructor
    · intro h
      set P := NormedSpace.exp (ℓ2 • J2) * NormedSpace.exp (ℓ1 • J1) -
        NormedSpace.exp (ℓ1 • J1) * NormedSpace.exp (ℓ2 • J2) with hP
      have hsnd (v : E × ℝ) : (P v).2 = 0 := by
        change (NormedSpace.exp (ℓ2 • J2) (NormedSpace.exp (ℓ1 • J1) v) -
          NormedSpace.exp (ℓ1 • J1) (NormedSpace.exp (ℓ2 • J2) v)).2 = 0
        rw [Prod.snd_sub, augmented_exp_snd, augmented_exp_snd, augmented_exp_snd,
          augmented_exp_snd, sub_self]
      have hone (Z : E) : P (Z, 1) = 0 := by
        ext
        · have := hcontrast ℓ1 ℓ2 Z
          rw [h Z, sub_self] at this
          exact this.symm
        · exact hsnd _
      have hall : P = 0 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have hv : v = (v.1, 1) - (0, 1) + v.2 • ((0 : E), (1 : ℝ)) := by
          ext <;> simp
        rw [hv, map_add, map_sub, map_smul, hone, hone]
        simp
      exact sub_eq_zero.mp hall
    · intro h Z0
      have := hcontrast ℓ1 ℓ2 Z0
      rw [h, sub_self] at this
      exact sub_eq_zero.mp this
  · constructor
    · intro h
      -- differentiate in ℓ1 at 0 from the right, then in ℓ2
      have hstep (A B : (E × ℝ) →L[ℝ] (E × ℝ))
          (hAB : ∀ s : ℝ, 0 < s → A * NormedSpace.exp (s • B) = NormedSpace.exp (s • B) * A) :
          A * B = B * A := by
        have hd1 : HasDerivWithinAt (fun s : ℝ ↦ A * NormedSpace.exp (s • B) -
            NormedSpace.exp (s • B) * A) (A * (B * NormedSpace.exp ((0:ℝ) • B)) -
              (B * NormedSpace.exp ((0:ℝ) • B)) * A) (Ici 0) 0 := by
          have he := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B 0
          exact ((he.const_mul A).sub (he.mul_const A)).hasDerivWithinAt
        have hd0 : HasDerivWithinAt (fun s : ℝ ↦ A * NormedSpace.exp (s • B) -
            NormedSpace.exp (s • B) * A) 0 (Ici 0) 0 := by
          apply (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0 : (E × ℝ) →L[ℝ] (E × ℝ))).congr
          · intro s hs
            rcases (mem_Ici.mp hs).eq_or_lt with h0 | h0
            · rw [← h0, zero_smul, NormedSpace.exp_zero, mul_one, one_mul, sub_self]
            · rw [hAB s h0, sub_self]
          · simp [NormedSpace.exp_zero]
        have := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ hd1 hd0
        simp only [zero_smul, NormedSpace.exp_zero, mul_one] at this
        exact sub_eq_zero.mp this
      have h1 : ∀ ℓ2 : ℝ, 0 < ℓ2 →
          NormedSpace.exp (ℓ2 • J2) * J1 = J1 * NormedSpace.exp (ℓ2 • J2) := by
        intro ℓ2 h2
        exact hstep (NormedSpace.exp (ℓ2 • J2)) J1 (fun s hs ↦ h s ℓ2 hs h2)
      have := hstep J1 J2 (fun s hs ↦ (h1 s hs).symm)
      exact this.symm
    · intro h ℓ1 ℓ2 _ _
      have hc : Commute (ℓ2 • J2) (ℓ1 • J1) := ((Commute.smul_left h ℓ2).smul_right ℓ1)
      exact hc.exp.eq

end Affine


/-! ### RC4: a common diagonal metric -/

section Diagonal

variable {k : ℕ}

/-- RC4: a landscape for the average write 𝔟 on U with the positive diagonal metric γ: a
potential V differentiable at every point of U with 𝔟_j=-γ_j∂_jV there. -/
def DiagonalLandscape (b : (Fin k → ℝ) → (Fin k → ℝ)) (γ : Fin k → ℝ) (U : Set (Fin k → ℝ)) :
    Prop :=
  ∃ V : (Fin k → ℝ) → ℝ, ∀ Z ∈ U, DifferentiableAt ℝ V Z ∧
    ∀ j, b Z j = -γ j * fderiv ℝ V Z (Pi.single j 1)

/-- RC4: the partial derivative ∂_ℓ𝔟_j(Z) of the average write. -/
def partialWrite (b : (Fin k → ℝ) → (Fin k → ℝ)) (Z : Fin k → ℝ) (j l : Fin k) : ℝ :=
  fderiv ℝ b Z (Pi.single l 1) j

theorem pi_single_smul_one (w : Fin k → ℝ) (i : Fin k) :
    (Pi.single i (w i) : Fin k → ℝ) = w i • Pi.single i (1 : ℝ) := by
  ext m
  by_cases h : m = i
  · subst h; simp
  · simp [h]

/-- RC4 (RC4.1, the diagonal case): a landscape with a positive diagonal metric forces
γ_ℓ∂_ℓ𝔟_j=γ_j∂_j𝔟_ℓ at every point of the open domain where 𝔟 is differentiable. -/
theorem diagonal_landscape_symmetric (b : (Fin k → ℝ) → (Fin k → ℝ)) (γ : Fin k → ℝ)
    (U : Set (Fin k → ℝ)) (hU : IsOpen U) (hb : ∀ Z ∈ U, DifferentiableAt ℝ b Z)
    (hγ : ∀ j, 0 < γ j) (hL : DiagonalLandscape b γ U) :
    ∀ Z ∈ U, ∀ j l, γ l * partialWrite b Z j l = γ j * partialWrite b Z l j := by
  obtain ⟨V, hV⟩ := hL
  intro Z hZ j l
  set f' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ :=
    fun y ↦ ∑ i, (-(b y i) * (γ i)⁻¹) • ContinuousLinearMap.proj i with hf'
  have hfV : ∀ y ∈ U, fderiv ℝ V y = f' y := by
    intro y hy
    refine ContinuousLinearMap.ext fun w ↦ ?_
    have hw : w = ∑ i, w i • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single w]
      exact Finset.sum_congr rfl (fun i _ ↦ pi_single_smul_one w i)
    have hval (i : Fin k) : fderiv ℝ V y (Pi.single i 1) = -(b y i) * (γ i)⁻¹ := by
      have := (hV y hy).2 i
      have hγi := (hγ i).ne'
      field_simp
      linarith
    conv_lhs => rw [hw]
    rw [map_sum]
    simp only [map_smul, hval, smul_eq_mul]
    rw [show f' y w = ∑ i, (-(b y i) * (γ i)⁻¹) * w i by simp [hf']]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  have hev : ∀ᶠ y in 𝓝 Z, HasFDerivAt V (f' y) y := by
    filter_upwards [hU.mem_nhds hZ] with y hy
    rw [← hfV y hy]
    exact (hV y hy).1.hasFDerivAt
  have hbZ := (hb Z hZ).hasFDerivAt
  have hc (i : Fin k) : HasFDerivAt (fun y ↦ -(b y i) * (γ i)⁻¹)
      ((γ i)⁻¹ • -((ContinuousLinearMap.proj i).comp (fderiv ℝ b Z))) Z :=
    (((ContinuousLinearMap.proj i).hasFDerivAt.comp Z hbZ).neg).mul_const (γ i)⁻¹
  have hf'' : HasFDerivAt f' (∑ i, ((γ i)⁻¹ • -((ContinuousLinearMap.proj i).comp
      (fderiv ℝ b Z))).smulRight (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)) Z := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hc i).smul_const
      (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ))
    exact this
  have hsym := second_derivative_symmetric_of_eventually hev hf'' (Pi.single l 1) (Pi.single j 1)
  simp [Pi.single_apply] at hsym
  unfold partialWrite
  have hj := (hγ j).ne'
  have hl := (hγ l).ne'
  field_simp at hsym
  linarith

/-- RC4: a telescoping product of ratios around a cycle is one. -/
theorem cycle_ratio_product (γ : Fin k → ℝ) (hγ : ∀ j, 0 < γ j) (c : ℕ → Fin k) (m : ℕ) :
    ∏ a ∈ Finset.range m, (γ (c a) / γ (c (a + 1))) = γ (c 0) / γ (c m) := by
  induction m with
  | zero => simp [div_self (hγ (c 0)).ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 := (hγ (c m)).ne'
    have h2 := (hγ (c (m + 1))).ne'
    field_simp

/-- RC4 clause 3's content: with a positive diagonal metric the reciprocal ratios are the fixed
γ_j/γ_ℓ at every state, the zero sets agree, and every cycle's ratio product is one. -/
theorem diagonal_landscape_ratios (b : (Fin k → ℝ) → (Fin k → ℝ)) (γ : Fin k → ℝ)
    (U : Set (Fin k → ℝ)) (hU : IsOpen U) (hb : ∀ Z ∈ U, DifferentiableAt ℝ b Z)
    (hγ : ∀ j, 0 < γ j) (hL : DiagonalLandscape b γ U) :
    (∀ Z ∈ U, ∀ j l, γ l * partialWrite b Z j l = γ j * partialWrite b Z l j) ∧
    (∀ Z ∈ U, ∀ j l, (partialWrite b Z j l = 0 ↔ partialWrite b Z l j = 0)) ∧
    (∀ Z ∈ U, ∀ j l, partialWrite b Z l j ≠ 0 →
      partialWrite b Z j l / partialWrite b Z l j = γ j / γ l ∧ 0 < γ j / γ l) ∧
    (∀ (c : ℕ → Fin k) (m : ℕ) (Zs : ℕ → Fin k → ℝ), c m = c 0 → (∀ a < m, Zs a ∈ U) →
      (∀ a < m, partialWrite b (Zs a) (c (a + 1)) (c a) ≠ 0) →
      ∏ a ∈ Finset.range m, (partialWrite b (Zs a) (c a) (c (a + 1)) /
        partialWrite b (Zs a) (c (a + 1)) (c a)) = 1) := by
  have hsym := diagonal_landscape_symmetric b γ U hU hb hγ hL
  have hratio : ∀ Z ∈ U, ∀ j l, partialWrite b Z l j ≠ 0 →
      partialWrite b Z j l / partialWrite b Z l j = γ j / γ l := by
    intro Z hZ j l hne
    have h := hsym Z hZ j l
    have hl := (hγ l).ne'
    rw [div_eq_div_iff hne hl]
    linarith
  refine ⟨hsym, ?_, fun Z hZ j l hne ↦ ⟨hratio Z hZ j l hne, div_pos (hγ j) (hγ l)⟩, ?_⟩
  · intro Z hZ j l
    have h := hsym Z hZ j l
    have hj := (hγ j).ne'
    have hl := (hγ l).ne'
    constructor
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hj
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hl
  · intro c m Zs hcyc hZs hne
    rw [Finset.prod_congr rfl (fun a ha ↦ hratio (Zs a) (hZs a (Finset.mem_range.mp ha)) _ _
      (hne a (Finset.mem_range.mp ha))), cycle_ratio_product γ hγ c m, hcyc,
      div_self (hγ (c 0)).ne']

end Diagonal


/-! ### RC1: the chronological exponential of a row's loss (RC1.1)-(RC1.2) -/

section Propagator

variable {N : ℕ}

/-- RC1 (RC1.2): the product of two N×N arrays, (AB)_{ac}=Σ_kA_{ak}B_{kc}. -/
def mmul (A B : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ := fun a c ↦ ∑ k, A a k * B k c

/-- RC1 (RC1.1): an N×N array applied to a column, (Av)_a=Σ_kA_{ak}v_k. -/
def mvec (A : Fin N → Fin N → ℝ) (v : Fin N → ℝ) : Fin N → ℝ := fun a ↦ ∑ k, A a k * v k

/-- RC1 (RC1.2): the identity array. -/
def idm : Fin N → Fin N → ℝ := fun a c ↦ if a = c then 1 else 0

/-- RC1 (RC1.2): the reversed-time right multiplication by L, the drift of the propagator's
reversed integral equation on the flattened arrays. -/
def propagatorDrift (t : ℝ) (L : ℝ → Fin N → Fin N → ℝ) (σ : ℝ) (M : Fin N × Fin N → ℝ) :
    Fin N × Fin N → ℝ :=
  fun p ↦ -∑ k, M (p.1, k) * L (t - σ) k p.2

theorem propagatorDrift_measurable (t : ℝ) (L : ℝ → Fin N → Fin N → ℝ)
    (hLm : ∀ a c, Measurable (fun s ↦ L s a c)) :
    Measurable (Function.uncurry (propagatorDrift t L)) := by
  refine Measurable.of_eval fun p ↦ ?_
  change Measurable (fun q : ℝ × (Fin N × Fin N → ℝ) ↦ -∑ k, q.2 (p.1, k) * L (t - q.1) k p.2)
  apply Measurable.neg
  apply Finset.measurable_sum
  intro k _
  exact ((measurable_pi_apply (p.1, k)).comp measurable_snd).mul
    ((hLm k p.2).comp (measurable_const.sub measurable_fst))

theorem propagatorDrift_lipschitz {t B : ℝ} (hB0 : 0 ≤ B) (L : ℝ → Fin N → Fin N → ℝ)
    (hB : ∀ s ∈ Icc 0 t, ∀ a c, |L s a c| ≤ B) :
    ∀ σ ∈ Icc 0 t, LipschitzWith ⟨N * B, by positivity⟩ (propagatorDrift t L σ) := by
  intro σ hσ
  have hs : t - σ ∈ Icc 0 t := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  refine LipschitzWith.of_dist_le_mul fun M M' ↦ ?_
  refine (dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr fun p ↦ ?_
  simp only [propagatorDrift, Real.dist_eq]
  rw [show -∑ k, M (p.1, k) * L (t - σ) k p.2 - -∑ k, M' (p.1, k) * L (t - σ) k p.2 =
    ∑ k, (M' (p.1, k) - M (p.1, k)) * L (t - σ) k p.2 by
      rw [neg_sub_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring]
  calc |∑ k, (M' (p.1, k) - M (p.1, k)) * L (t - σ) k p.2|
      ≤ ∑ k, |(M' (p.1, k) - M (p.1, k)) * L (t - σ) k p.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin N, dist M M' * B := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        apply mul_le_mul _ (hB _ hs k p.2) (abs_nonneg _) dist_nonneg
        have := dist_le_pi_dist M' M (p.1, k)
        rw [Real.dist_eq, dist_comm] at this
        exact this
    _ = N * B * dist M M' := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- RC1 (RC1.2): for an N×N array L, measurable in time and bounded by B on [0,t], there is a
backward propagator V, continuous, with V(z)=Id-∫_z^tV(s)L(s)ds on [0,t] (the chronological
exponential of -L from z to t, whose Picard iterates from Id are the series' partial sums), and it
is the only array continuous on [0,t] that solves this equation. -/
theorem backward_propagator {t : ℝ} (ht : 0 ≤ t) (L : ℝ → Fin N → Fin N → ℝ)
    (hLm : ∀ a c, Measurable (fun s ↦ L s a c)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ s ∈ Icc 0 t, ∀ a c, |L s a c| ≤ B) :
    ∃ V : ℝ → Fin N → Fin N → ℝ, Continuous V ∧
      (∀ z ∈ Icc 0 t, ∀ a c, V z a c = idm a c - ∫ s in z..t, mmul (V s) (L s) a c) ∧
      ∀ V' : ℝ → Fin N → Fin N → ℝ, ContinuousOn V' (Icc 0 t) →
        (∀ z ∈ Icc 0 t, ∀ a c, V' z a c = idm a c - ∫ s in z..t, mmul (V' s) (L s) a c) →
        ∀ z ∈ Icc 0 t, V' z = V z := by
  set b := propagatorDrift t L with hbdef
  have hm := propagatorDrift_measurable t L hLm
  have hlip := propagatorDrift_lipschitz hB0 L hB
  have hb0 : ∀ σ ∈ Icc 0 t, ‖b σ 0‖ ≤ 0 := by
    intro σ _
    have h0 : b σ 0 = 0 := by
      funext p
      simp [hbdef, propagatorDrift]
    rw [h0, norm_zero]
  set start : Fin N × Fin N → ℝ := fun p ↦ idm p.1 p.2 with hstart
  obtain ⟨x, hx, huniq⟩ := timeReflectedODE_global_lipschitz ht (fun _ ↦ false) b hm hlip 0 hb0
    start 0
  have hi := timeDrift_intervalIntegrable ht b hm hlip 0 hb0
  -- the fixed point's coordinates
  have hcoord (y : C(HorizonTime t, Fin N × Fin N → ℝ))
      (hy : timeReflectedPicard ht (fun _ ↦ false) b hi start 0 y = y)
      (σ : HorizonTime t) (p : Fin N × Fin N) :
      y σ p = start p + ∫ s in (0:ℝ)..(σ : ℝ), b s (y.IccExtend ht s) p := by
    have he := (productReflection_coordinates (fun _ ↦ false)
      (timeReflectedInput ht b hi start 0 y) σ p).2 rfl
    change timeReflectedPicard ht (fun _ ↦ false) b hi start 0 y σ p = _ at he
    rw [hy] at he
    rw [he]
    change start p + (∫ s in (0:ℝ)..(σ : ℝ), b s (y.IccExtend ht s)) p + 0 = _
    rw [add_zero]
    congr 1
    have hiσ : IntervalIntegrable (fun s ↦ b s (y.IccExtend ht s)) volume 0 σ :=
      (hi y).mono_set (by
        rw [uIcc_of_le σ.property.1, uIcc_of_le ht]
        exact Icc_subset_Icc le_rfl σ.property.2)
    exact ((ContinuousLinearMap.proj p : (Fin N × Fin N → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
      hiσ).symm
  -- reversing time turns the forward fixed-point equation into the backward one
  have hrev (y : ℝ → Fin N × Fin N → ℝ) (hyc : Continuous y)
      (hyeq : ∀ σ ∈ Icc 0 t, ∀ p, y σ p = start p + ∫ s in (0:ℝ)..σ, b s (y s) p) :
      ∀ z ∈ Icc 0 t, ∀ a c, y (t - z) (a, c) =
        idm a c - ∫ s in z..t, mmul (fun a' c' ↦ y (t - s) (a', c')) (L s) a c := by
    intro z hz a c
    rw [hyeq (t - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩ (a, c)]
    simp only [hstart, hbdef, propagatorDrift, mmul]
    rw [intervalIntegral.integral_neg, sub_eq_add_neg]
    congr 2
    have h := intervalIntegral.integral_comp_sub_left
      (fun s ↦ ∑ k, y (t - s) (a, k) * L s k c) t (a := 0) (b := t - z)
    simp only [sub_sub_cancel, sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
  refine ⟨fun z a c ↦ x.IccExtend ht (t - z) (a, c), ?_, ?_, ?_⟩
  · exact continuous_pi fun a ↦ continuous_pi fun c ↦ (continuous_apply (a, c)).comp
      ((x.IccExtend ht).continuous.comp (continuous_const.sub continuous_id))
  · intro z hz a c
    have := hrev (fun σ ↦ x.IccExtend ht σ) (x.IccExtend ht).continuous (by
      intro σ hσ p
      rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ hσ]
      exact hcoord x hx ⟨σ, hσ⟩ p) z hz a c
    exact this
  · intro V' hV'c hV' z hz
    -- the reversed V' is a fixed point, hence the fixed point
    set y' : ℝ → Fin N × Fin N → ℝ := fun σ p ↦ V' (t - σ) p.1 p.2 with hy'
    have hy'c : ContinuousOn y' (Icc 0 t) := by
      have hmap : MapsTo (fun σ : ℝ ↦ t - σ) (Icc 0 t) (Icc 0 t) :=
        fun σ hσ ↦ ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
      have := hV'c.comp (continuous_const.sub continuous_id).continuousOn hmap
      exact continuousOn_pi.mpr fun p ↦ (continuousOn_pi.mp (continuousOn_pi.mp this p.1)) p.2
    let Y : C(HorizonTime t, Fin N × Fin N → ℝ) :=
      ⟨fun σ ↦ y' σ, hy'c.domRestrict⟩
    have hYext : ∀ σ ∈ Icc 0 t, Y.IccExtend ht σ = y' σ := by
      intro σ hσ
      rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ hσ]
      rfl
    have hYfix : timeReflectedPicard ht (fun _ ↦ false) b hi start 0 Y = Y := by
      ext σ p
      have he := (productReflection_coordinates (fun _ ↦ false)
        (timeReflectedInput ht b hi start 0 Y) σ p).2 rfl
      change timeReflectedPicard ht (fun _ ↦ false) b hi start 0 Y σ p = _ at he
      rw [he]
      change start p + (∫ s in (0:ℝ)..(σ : ℝ), b s (Y.IccExtend ht s)) p + 0 = y' σ p
      rw [add_zero]
      have hiσ : IntervalIntegrable (fun s ↦ b s (Y.IccExtend ht s)) volume 0 σ :=
        (hi Y).mono_set (by
          rw [uIcc_of_le σ.property.1, uIcc_of_le ht]
          exact Icc_subset_Icc le_rfl σ.property.2)
      have hc := (ContinuousLinearMap.proj p :
        (Fin N × Fin N → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm hiσ
      rw [show (∫ s in (0:ℝ)..(σ : ℝ), b s (Y.IccExtend ht s)) p =
        ∫ s in (0:ℝ)..(σ : ℝ), b s (Y.IccExtend ht s) p from hc.symm]
      have hz' : t - σ ∈ Icc 0 t := ⟨by linarith [σ.property.2], by linarith [σ.property.1]⟩
      change _ = V' (t - σ) p.1 p.2
      rw [hV' (t - σ) hz' p.1 p.2]
      simp only [hstart, hbdef, propagatorDrift, mmul]
      rw [intervalIntegral.integral_neg, sub_eq_add_neg]
      congr 2
      have h := intervalIntegral.integral_comp_sub_left
        (fun s ↦ ∑ k, V' s p.1 k * L s k p.2) t (a := 0) (b := (σ : ℝ))
      simp only [sub_zero] at h
      rw [← h]
      apply intervalIntegral.integral_congr_ae
      rw [uIoc_of_le σ.property.1]
      filter_upwards with s hs
      rw [hYext s ⟨hs.1.le, hs.2.trans σ.property.2⟩]
    have hYx : Y = x := huniq Y hYfix
    funext a c
    have hzt : t - z ∈ Icc 0 t := ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have h1 : Y ⟨t - z, hzt⟩ (a, c) = V' z a c := by
      change V' (t - (t - z)) a c = V' z a c
      rw [sub_sub_cancel]
    rw [← h1, hYx]
    change x ⟨t - z, hzt⟩ (a, c) = x.IccExtend ht (t - z) (a, c)
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ hzt]

end Propagator


section PropagatorVariation

variable {N : ℕ}

/-- RC1 (RC1.2): with V the backward propagator of L to t, a continuous column W with
W(z)=W(0)+∫_0^z(𝐝-LW) on [0,t] is W(t)=V(0)W(0)+∫_0^tV(z)𝐝(z)dz: the variation of constants. -/
theorem propagator_variation {t : ℝ} (ht : 0 ≤ t) (L : ℝ → Fin N → Fin N → ℝ)
    (dv : ℝ → Fin N → ℝ) (V : ℝ → Fin N → Fin N → ℝ) (W : ℝ → Fin N → ℝ)
    (hVc : Continuous V) (hWc : Continuous W)
    (hLi : ∀ a c, IntervalIntegrable (fun s ↦ L s a c) volume 0 t)
    (hdi : ∀ a, IntervalIntegrable (fun s ↦ dv s a) volume 0 t)
    (hV : ∀ z ∈ Icc 0 t, ∀ a c, V z a c = idm a c - ∫ s in z..t, mmul (V s) (L s) a c)
    (hW : ∀ z ∈ Icc 0 t, ∀ a, W z a = W 0 a + ∫ s in (0:ℝ)..z, (dv s a - mvec (L s) (W s) a)) :
    ∀ a, W t a = mvec (V 0) (W 0) a + ∫ z in (0:ℝ)..t, mvec (V z) (dv z) a := by
  intro a
  have hVac (b c : Fin N) : Continuous (fun s ↦ V s b c) :=
    (continuous_apply c).comp ((continuous_apply b).comp hVc)
  have hWac (b : Fin N) : Continuous (fun s ↦ W s b) := (continuous_apply b).comp hWc
  -- the integrands
  set fV : Fin N → ℝ → ℝ := fun k s ↦ mmul (V s) (L s) a k with hfV
  set fW : Fin N → ℝ → ℝ := fun k s ↦ dv s k - mvec (L s) (W s) k with hfW
  have hfVi (k : Fin N) : IntervalIntegrable (fV k) volume 0 t := by
    have : IntervalIntegrable (fun s ↦ ∑ m, V s a m * L s m k) volume 0 t :=
      (IntervalIntegrable.sum (Finset.univ) fun m _ ↦
        (hLi m k).continuousOn_mul (hVac a m).continuousOn).congr
          (fun s _ ↦ Finset.sum_apply s _ _)
    exact this
  have hfWi (k : Fin N) : IntervalIntegrable (fW k) volume 0 t := by
    have : IntervalIntegrable (fun s ↦ ∑ m, L s k m * W s m) volume 0 t :=
      (IntervalIntegrable.sum (Finset.univ) fun m _ ↦
        (hLi k m).mul_continuousOn (hWac m).continuousOn).congr
          (fun s _ ↦ Finset.sum_apply s _ _)
    exact (hdi k).sub this
  -- V in forward form
  have hVf (k : Fin N) (z : ℝ) (hz : z ∈ Icc 0 t) :
      V z a k = V 0 a k + ∫ s in (0:ℝ)..z, fV k s := by
    have h1 := hV z hz a k
    have h0 := hV 0 ⟨le_rfl, ht⟩ a k
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hfVi k).mono_set (by rw [uIcc_of_le hz.1, uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hz.2))
      ((hfVi k).mono_set (by rw [uIcc_of_le hz.2, uIcc_of_le ht]; exact Icc_subset_Icc hz.1 le_rfl))
    change V z a k = idm a k - ∫ s in z..t, fV k s at h1
    change V 0 a k = idm a k - ∫ s in (0:ℝ)..t, fV k s at h0
    linarith
  -- integration by parts for each product V_{ak}W_k
  have hpart (k : Fin N) :
      ∫ s in (0:ℝ)..t, (fV k s * W s k + V s a k * fW k s) = V t a k * W t k - V 0 a k * W 0 k := by
    set P := fun z ↦ V 0 a k + ∫ s in (0:ℝ)..z, fV k s with hP
    set Q := fun z ↦ W 0 k + ∫ s in (0:ℝ)..z, fW k s with hQ
    have hPac : AbsolutelyContinuousOnInterval P 0 t :=
      (LipschitzWith.const (V 0 a k)).lipschitzOnWith.absolutelyContinuousOnInterval.add
        ((hfVi k).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hQac : AbsolutelyContinuousOnInterval Q 0 t :=
      (LipschitzWith.const (W 0 k)).lipschitzOnWith.absolutelyContinuousOnInterval.add
        ((hfWi k).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    have hprod := hPac.integral_deriv_mul_eq_sub hQac
    have hPeq (z : ℝ) (hz : z ∈ Icc 0 t) : P z = V z a k := (hVf k z hz).symm
    have hQeq (z : ℝ) (hz : z ∈ Icc 0 t) : Q z = W z k := by
      simp only [hQ, hfW]
      exact (hW z hz k).symm
    rw [hPeq t ⟨ht, le_rfl⟩, hPeq 0 ⟨le_rfl, ht⟩, hQeq t ⟨ht, le_rfl⟩, hQeq 0 ⟨le_rfl, ht⟩] at hprod
    rw [← hprod]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(hfVi k).ae_hasDerivAt_integral, (hfWi k).ae_hasDerivAt_integral]
      with s h1 h2 hs
    have hsI : s ∈ Icc 0 t := by
      rw [uIoc_of_le ht] at hs; exact ⟨hs.1.le, hs.2⟩
    have hsu : s ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact hsI
    have hd1 : HasDerivAt P (fV k s) s := (h1 hsu 0 left_mem_uIcc).const_add _
    have hd2 : HasDerivAt Q (fW k s) s := (h2 hsu 0 left_mem_uIcc).const_add _
    rw [hd1.deriv, hd2.deriv, hPeq s hsI, hQeq s hsI]
  -- sum over k
  have hsumint : ∫ s in (0:ℝ)..t, ∑ k, (fV k s * W s k + V s a k * fW k s) =
      ∑ k, (V t a k * W t k - V 0 a k * W 0 k) := by
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ ↦ hpart k
    · intro k _
      exact ((hfVi k).mul_continuousOn (hWac k).continuousOn).add
        ((hfWi k).continuousOn_mul (hVac a k).continuousOn)
  have hcancel (s : ℝ) : ∑ k, (fV k s * W s k + V s a k * fW k s) = ∑ k, V s a k * dv s k := by
    simp only [hfV, hfW, mmul, mvec]
    have h1 : ∑ k, (∑ m, V s a m * L s m k) * W s k = ∑ k, V s a k * ∑ m, L s k m * W s m := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [← sub_eq_zero]
    have : ∑ k, ((∑ m, V s a m * L s m k) * W s k + V s a k * (dv s k - ∑ m, L s k m * W s m)) -
        ∑ k, V s a k * dv s k =
        ∑ k, (∑ m, V s a m * L s m k) * W s k - ∑ k, V s a k * ∑ m, L s k m * W s m := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [this, h1, sub_self]
  simp only [hcancel] at hsumint
  have hVt (k : Fin N) : V t a k = idm a k := by
    rw [hV t ⟨ht, le_rfl⟩ a k, intervalIntegral.integral_same, sub_zero]
  rw [Finset.sum_sub_distrib] at hsumint
  simp only [hVt, idm] at hsumint
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsumint
  simp only [mvec]
  linarith

end PropagatorVariation


/-! ### RC1: one history's two directed writes along a reference -/

section RowReference

variable {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

/-- RC1 (RC1.1): receiver i's row loss array along a verified reference,
𝖫_{kc}=M{(1-β)c_kx_c+βx_iδ_{kc}}, with the reference's own gain, presences and activities. -/
def LearningReference.rowLoss (R : LearningReference d H) (i : Fin N) (s : ℝ) :
    Fin N → Fin N → ℝ :=
  fun k c ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s)
      (R.path.IccExtend H.coe_nonneg s) a b|) *
    ((1 - d.β) * d.presence (mindTrace (R.path.IccExtend H.coe_nonneg s) k) *
        mindActivity (R.path.IccExtend H.coe_nonneg s) c +
      d.β * mindActivity (R.path.IccExtend H.coe_nonneg s) i * idm k c)

/-- RC1 (RC1.1): receiver i's row forcing column along a verified reference,
𝐝_k=Mc_k{(1-β)e_i+βx_i}, e_i the drive at the reference's own input and native mode. -/
def LearningReference.rowForcing (R : LearningReference d H) (i : Fin N) (s : ℝ) : Fin N → ℝ :=
  fun k ↦ d.gain (fun a b ↦ |assembledResidual d (R.input s)
      (R.path.IccExtend H.coe_nonneg s) a b|) *
    d.presence (mindTrace (R.path.IccExtend H.coe_nonneg s) k) *
    ((1 - d.β) * d.drive (R.input s i) (R.mode s i)
        (mindValue (R.path.IccExtend H.coe_nonneg s) i) +
      d.β * mindActivity (R.path.IccExtend H.coe_nonneg s) i)

/-- RC1: receiver i's incoming row W_i=(W_ik)_k along a verified reference. -/
def LearningReference.row (R : LearningReference d H) (i : Fin N) (s : ℝ) : Fin N → ℝ :=
  fun k ↦ mindRelation (R.path.IccExtend H.coe_nonneg s) i k

/-- RC1 (RC1.1): every II drift of row i is 𝐝_k-(𝖫W_i)_k. -/
theorem LearningReference.row_drift (R : LearningReference d H) (i k : Fin N) (s : ℝ) :
    assembledDrift d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) (.inl (i, k)) =
      R.rowForcing i s k - mvec (R.rowLoss i s) (R.row i s) k := by
  set x := R.path.IccExtend H.coe_nonneg s
  set m := d.gain (fun a b ↦ |assembledResidual d (R.input s) x a b|)
  have hsum : mvec (R.rowLoss i s) (R.row i s) k =
      m * ((1 - d.β) * d.presence (mindTrace x k) * ∑ c, mindActivity x c * mindRelation x i c) +
        m * (d.β * mindActivity x i * mindRelation x i k) := by
    have h1 : mvec (R.rowLoss i s) (R.row i s) k = ∑ c, (m * ((1 - d.β) *
        d.presence (mindTrace x k)) * (mindActivity x c * mindRelation x i c) +
        m * (d.β * mindActivity x i) * (idm k c * mindRelation x i c)) := by
      simp only [mvec, LearningReference.rowLoss, LearningReference.row]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [idm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [hsum]
  simp only [assembledDrift, Sum.elim_inl, LearningReference.rowForcing]
  have hc : ∑ l, mindRelation x i l * mindActivity x l =
      ∑ c, mindActivity x c * mindRelation x i c :=
    Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  rw [hc]
  ring

/-- RC1 (RC1.2): on a regular drift, the row loss array along a verified reference agrees on
[0,H] with an array measurable in time and bounded on [0,t], t ≤ H. -/
theorem LearningReference.rowLoss_regular [Finite T] (hd : PhysicalCoefficientRegularity d)
    (R : LearningReference d H) (i : Fin N) (t : ℝ) :
    ∃ Lx : ℝ → Fin N → Fin N → ℝ, (∀ a c, Measurable (fun s ↦ Lx s a c)) ∧
      (∀ s ∈ Icc 0 (H : ℝ), Lx s = R.rowLoss i s) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc 0 t, ∀ a c, |Lx s a c| ≤ B := by
  set x := fun s ↦ R.path.IccExtend H.coe_nonneg s with hx
  have hxc : Continuous x := (R.path.IccExtend H.coe_nonneg).continuous
  have hxr (s : ℝ) (k : Fin N) : 0 ≤ mindTrace (x s) k := (R.physical _).2 k
  set Φ := fun p : (Fin N → ℝ) × MindState (Fin N) n T Λ ↦
    (extendMindData d).gain (fun a b ↦ |assembledResidual (extendMindData d) p.1 p.2 a b|) with hΦ
  have hΦc := extended_gain_continuous d hd
  obtain ⟨M, hM0, hM⟩ := (extendMindData_regular d hd).gain_bound
  set g : Fin N → Fin N → ℝ → ℝ := fun k c s ↦ (1 - d.β) * d.presence (mindTrace (x s) k) *
    mindActivity (x s) c + d.β * mindActivity (x s) i * idm k c with hg
  have hgc (k c : Fin N) : Continuous (g k c) :=
    (((continuous_const.mul (presence_path_continuous d hd x hxc hxr k)).mul
      ((continuous_apply _).comp hxc)).add
      ((continuous_const.mul ((continuous_apply _).comp hxc)).mul continuous_const))
  have hsumc : Continuous (fun s ↦ ∑ k, ∑ c, |g k c s|) :=
    continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun c _ ↦ (hgc k c).abs
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn (hsumc.continuousOn (s := Icc 0 t))
  refine ⟨fun s k c ↦ Φ (R.input s, x s) * g k c s, ?_, ?_, M * max G 0, by positivity, ?_⟩
  · intro k c
    exact (hΦc.measurable.comp (R.input_measurable.prodMk hxc.measurable)).mul (hgc k c).measurable
  · intro s hs
    funext k c
    simp only [LearningReference.rowLoss, hg, hΦ]
    rw [extendMindData_gain_eq d (R.input s) (x s) (R.input_nonnegative s hs) (hxr s)]
  · intro s hs k c
    rw [abs_mul]
    apply mul_le_mul (hM _) _ (abs_nonneg _) hM0
    have h1 : |g k c s| ≤ ∑ k, ∑ c, |g k c s| :=
      (Finset.single_le_sum (f := fun c ↦ |g k c s|) (fun c _ ↦ abs_nonneg _)
        (Finset.mem_univ c)).trans (Finset.single_le_sum (f := fun k ↦ ∑ c, |g k c s|)
          (fun k _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg _) (Finset.mem_univ k))
    have h2 := hG s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun c _ ↦ abs_nonneg _)] at h2
    exact h1.trans (h2.trans (le_max_left _ _))

/-- RC1 (RC1.2): the D4 traces along a verified reference are the exponential convolution of
their content's activity: r(λ,t)=e^{-λt}r(λ,0)+λ∫_0^te^{-λ(t-z)}x(z)dz. -/
theorem LearningReference.trace_convolution (R : LearningReference d H) (j : Fin N) (l : Λ)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    mindTrace (R.path.IccExtend H.coe_nonneg t) j l =
      Real.exp (-d.rate l * t) * mindTrace (R.path.IccExtend H.coe_nonneg 0) j l +
        d.rate l * ∫ z in (0:ℝ)..t, Real.exp (-d.rate l * (t - z)) *
          mindActivity (R.path.IccExtend H.coe_nonneg z) j := by
  set x := fun s ↦ R.path.IccExtend H.coe_nonneg s with hx
  set lr := d.rate l
  have hxc : Continuous x := (R.path.IccExtend H.coe_nonneg).continuous
  have hact : Continuous (fun s ↦ mindActivity (x s) j) := (continuous_apply _).comp hxc
  have hr : Continuous (fun s ↦ mindTrace (x s) j l) :=
    (continuous_apply (Sum.inr (Sum.inr (Sum.inr (j, l))) : CoordinateIndex (Fin N) n T Λ)).comp hxc
  have hw : ∀ s ∈ Icc 0 t, mindTrace (x s) j l = mindTrace (x 0) j l +
      (∫ u in (0:ℝ)..s, (lr * mindActivity (x u) j - lr * mindTrace (x u) j l)) +
        (fun _ ↦ (0:ℝ)) s := by
    intro s hs
    have hsH : s ∈ Icc 0 (H : ℝ) := ⟨hs.1, hs.2.trans htH⟩
    have h := learningReference_coordinate R ⟨s, hsH⟩ (.inr (.inr (.inr (j, l))))
    simp only [mindFloor, Sum.elim_inr, Bool.false_eq_true, ite_false, add_zero] at h
    have h0 : R.path.IccExtend H.coe_nonneg 0 = R.start.val := by
      rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ ⟨le_rfl, H.coe_nonneg⟩]
      exact learningReference_initial R
    have hte : R.path.IccExtend H.coe_nonneg s = R.path ⟨s, hsH⟩ := by
      rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ hsH]
    change mindTrace (R.path.IccExtend H.coe_nonneg s) j l = mindTrace (R.path.IccExtend _ 0) j l +
      _ + 0
    rw [add_zero, hte, h0]
    unfold mindTrace
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr
    intro u _
    simp only [learningForcing, assembledDrift, Sum.elim_inr, mindTrace, mindActivity]
    ring
  have hlv := linear_variation ht0 (fun s ↦ mindTrace (x s) j l) (fun _ ↦ 0) (fun _ ↦ lr)
    (fun s ↦ lr * mindActivity (x s) j) intervalIntegrable_const
    ((continuous_const.mul hact).intervalIntegrable _ _) hr continuous_const hw
  simp only [mul_zero, sub_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlv
  change mindTrace (x t) j l = _
  rw [hlv, mul_add, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  · ring_nf
    rfl
  · apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    rw [show -lr * (t - z) = -(t * lr) + z * lr by ring, Real.exp_add]
    ring

end RowReference


section RowFormula

variable {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

/-- RC1 (RC1.2): on a regular drift with finite horizon index, receiver i's row along a verified
reference has a unique backward propagator U of its row loss to t (the chronological exponential),
and W_i(t)=U(0)W_i(0)+∫_0^tU(z)𝐝(z)dz. -/
theorem LearningReference.row_formula [Finite T] (hd : PhysicalCoefficientRegularity d)
    (R : LearningReference d H) (i : Fin N) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    ∃ U : ℝ → Fin N → Fin N → ℝ, Continuous U ∧
      (∀ z ∈ Icc 0 t, ∀ a c, U z a c = idm a c - ∫ s in z..t, mmul (U s) (R.rowLoss i s) a c) ∧
      (∀ U' : ℝ → Fin N → Fin N → ℝ, ContinuousOn U' (Icc 0 t) →
        (∀ z ∈ Icc 0 t, ∀ a c,
          U' z a c = idm a c - ∫ s in z..t, mmul (U' s) (R.rowLoss i s) a c) →
        ∀ z ∈ Icc 0 t, U' z = U z) ∧
      ∀ k, R.row i t k =
        mvec (U 0) (R.row i 0) k + ∫ z in (0:ℝ)..t, mvec (U z) (R.rowForcing i z) k := by
  obtain ⟨Lx, hLxm, hLxeq, B, hB0, hB⟩ := R.rowLoss_regular hd i t
  obtain ⟨U, hUc, hU, hUu⟩ := backward_propagator ht0 Lx hLxm hB0 hB
  have hint_eq (V : ℝ → Fin N → Fin N → ℝ) (z : ℝ) (hz : z ∈ Icc 0 t) (a c : Fin N) :
      ∫ s in z..t, mmul (V s) (Lx s) a c = ∫ s in z..t, mmul (V s) (R.rowLoss i s) a c := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hz.2] at hs
    simp only [hLxeq s ⟨hz.1.trans hs.1, hs.2.trans htH⟩]
  have hUeq : ∀ z ∈ Icc 0 t, ∀ a c,
      U z a c = idm a c - ∫ s in z..t, mmul (U s) (R.rowLoss i s) a c :=
    fun z hz a c ↦ by rw [hU z hz a c, hint_eq U z hz a c]
  refine ⟨U, hUc, hUeq, fun U' hU'c hU' ↦ hUu U' hU'c
    (fun z hz a c ↦ by rw [hU' z hz a c, hint_eq U' z hz a c]), ?_⟩
  intro k
  set x := fun s ↦ R.path.IccExtend H.coe_nonneg s with hx
  have hxc : Continuous x := (R.path.IccExtend H.coe_nonneg).continuous
  have hxr (s : ℝ) (k : Fin N) : 0 ≤ mindTrace (x s) k := (R.physical _).2 k
  have hrowc : Continuous (R.row i) :=
    continuous_pi fun k ↦
      (continuous_apply (Sum.inl (i, k) : CoordinateIndex (Fin N) n T Λ)).comp hxc
  have hLi : ∀ a c, IntervalIntegrable (fun s ↦ R.rowLoss i s a c) volume 0 t := by
    intro a c
    have hg : Continuous (fun s ↦ (1 - d.β) * d.presence (mindTrace (x s) a) *
        mindActivity (x s) c + d.β * mindActivity (x s) i * idm a c) :=
      (((continuous_const.mul (presence_path_continuous d hd x hxc hxr a)).mul
        ((continuous_apply _).comp hxc)).add
        ((continuous_const.mul ((continuous_apply _).comp hxc)).mul continuous_const))
    exact reference_gain_integrable hd R _ hg ht0 htH
  have hmv (a : Fin N) : IntervalIntegrable (fun s ↦ mvec (R.rowLoss i s) (R.row i s) a)
      volume 0 t :=
    (IntervalIntegrable.sum (Finset.univ) fun m _ ↦
      (hLi a m).mul_continuousOn ((continuous_apply m).comp hrowc).continuousOn).congr
        (fun s _ ↦ Finset.sum_apply s _ _)
  have hdi : ∀ a, IntervalIntegrable (fun s ↦ R.rowForcing i s a) volume 0 t := by
    intro a
    exact ((reference_drift_integrable R (.inl (i, a)) ht0 htH).add (hmv a)).congr
      (fun s _ ↦ by simp only [R.row_drift i a s]; ring)
  have hW : ∀ z ∈ Icc 0 t, ∀ a, R.row i z a = R.row i 0 a +
      ∫ s in (0:ℝ)..z, (R.rowForcing i s a - mvec (R.rowLoss i s) (R.row i s) a) := by
    intro z hz a
    have h := learningReference_relation R i a hz.1 (hz.2.trans htH)
    change (R.path.IccExtend H.coe_nonneg z) (.inl (i, a)) =
      (R.path.IccExtend H.coe_nonneg 0) (.inl (i, a)) + _
    rw [h]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    exact R.row_drift i a s
  exact propagator_variation ht0 (R.rowLoss i) (R.rowForcing i) U (R.row i) hUc hrowc hLi hdi
    hUeq hW k

end RowFormula

/-- For any case of noise. At the constant case this theorem is `result_RC1_clause_1`. -/
theorem result_RC1_clause_1_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    (∀ s k, assembledDrift experiment.data.toPhysicalNoiseData.data (R.input s) (R.mode s)
        (R.path.IccExtend H.coe_nonneg s) (.inl (i, k)) =
      R.rowForcing i s k - mvec (R.rowLoss i s) (R.row i s) k) ∧
    (∃ U : ℝ → Fin N → Fin N → ℝ, Continuous U ∧
      (∀ z ∈ Icc 0 t, ∀ a c, U z a c = idm a c - ∫ s in z..t, mmul (U s) (R.rowLoss i s) a c) ∧
      (∀ U' : ℝ → Fin N → Fin N → ℝ, ContinuousOn U' (Icc 0 t) →
        (∀ z ∈ Icc 0 t, ∀ a c,
          U' z a c = idm a c - ∫ s in z..t, mmul (U' s) (R.rowLoss i s) a c) →
        ∀ z ∈ Icc 0 t, U' z = U z) ∧
      ∀ k, R.row i t k =
        mvec (U 0) (R.row i 0) k + ∫ z in (0:ℝ)..t, mvec (U z) (R.rowForcing i z) k) ∧
    (∀ (j : Fin N) (l : Λ), mindTrace (R.path.IccExtend H.coe_nonneg t) j l =
      Real.exp (-experiment.data.toPhysicalNoiseData.data.rate l * t) *
          mindTrace (R.path.IccExtend H.coe_nonneg 0) j l +
        experiment.data.toPhysicalNoiseData.data.rate l * ∫ z in (0:ℝ)..t,
          Real.exp (-experiment.data.toPhysicalNoiseData.data.rate l * (t - z)) *
            mindActivity (R.path.IccExtend H.coe_nonneg z) j) :=
  ⟨fun s k ↦ R.row_drift i k s, R.row_formula experiment.data.toPhysicalNoiseData.regular i ht0 htH,
    fun j l ↦ R.trace_convolution j l ht0 htH⟩

/-- For any case of noise. At the constant case this theorem is `result_RC1_clause_2`. -/
theorem result_RC1_clause_2_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩) {H : ℝ≥0}
    (R : LearningReference experiment.data.toPhysicalNoiseData.data H) (i : Fin N) {t : ℝ}
    (ht0 : 0 ≤ t) (htH : t ≤ H) :
    ∃ U : ℝ → Fin N → Fin N → ℝ, Continuous U ∧
      (∀ z ∈ Icc 0 t, ∀ a c, U z a c = idm a c - ∫ s in z..t, mmul (U s) (R.rowLoss i s) a c) ∧
      (∀ U' : ℝ → Fin N → Fin N → ℝ, ContinuousOn U' (Icc 0 t) →
        (∀ z ∈ Icc 0 t, ∀ a c,
          U' z a c = idm a c - ∫ s in z..t, mmul (U' s) (R.rowLoss i s) a c) →
        ∀ z ∈ Icc 0 t, U' z = U z) ∧
      ∀ k, (let Δ := mvec (fun a c ↦ U 0 a c - idm a c) (R.row i 0) k +
          ∫ z in (0:ℝ)..t, mvec (U z) (R.rowForcing i z) k
        R.row i t k - R.row i 0 k = Δ ∧ (R.row i 0 k < R.row i t k ↔ 0 < Δ) ∧
          (R.row i t k = R.row i 0 k ↔ Δ = 0) ∧ (R.row i t k < R.row i 0 k ↔ Δ < 0)) := by
  obtain ⟨-, ⟨U, hUc, hU, hUu, hform⟩, -⟩ := result_RC1_clause_1_general experiment R i ht0 htH
  refine ⟨U, hUc, hU, hUu, fun k ↦ ?_⟩
  intro Δ
  have hid : mvec (fun a c ↦ U 0 a c - idm a c) (R.row i 0) k =
      mvec (U 0) (R.row i 0) k - R.row i 0 k := by
    simp only [mvec, sub_mul, Finset.sum_sub_distrib, idm, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hΔ : R.row i t k - R.row i 0 k = Δ := by
    simp only [Δ, hid, hform k]
    ring
  refine ⟨hΔ, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

end
end MindFormal
