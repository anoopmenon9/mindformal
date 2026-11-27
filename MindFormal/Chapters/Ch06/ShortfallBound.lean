import MindFormal.Chapters.Ch06.ClauseProofs
import MindFormal.Chapters.Ch06.Quorum
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.14 (SF12): the independent shortfall bound on the actual run. On the enclosure event every
member's actual complete target stays below the upper target function, so the convolution of its
own target stays at most the upper comparison x̄⁺ ≤ x^need − d. The reflected activity stays
within twice its innovation's running maximum of that convolution (RP5); a member therefore
reaches x^need by t only if its innovation reaches d/2 in absolute value by then. That has
probability at most 2e^{−d²/(8χ²t)} ≤ 2e^{−d²/(8𝒱(t))}, 𝒱(t) = χ²(e^{2νt} − 1)/(2ν), by the
per-coordinate Gaussian bound; m members reaching x^need at one time need m such innovations, whose
events are independent, and a union over the m-member subsets gives (SF12).
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 02.20 / SE1: the actual activity innovation on [0,H] is the run's driver coordinate. -/
theorem actualScalarDriver_apply {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (S : PhysicalNoiseData Ω N n T Λ J 𝒩) (H : ℝ≥0) (i : Fin N) (z : Ω)
    (r : HorizonTime (H : ℝ)) :
    actualScalarDriver S H i z r = (S.globalData z).driver (r : ℝ).toNNReal (.inr (.inl i)) := by
  rw [Real.toNNReal_of_nonneg r.2.1]
  rfl

/-- 11.14 (SF12), the independent shortfall bound for any case of noise, from a bound `p` on the
chance that each member's actual activity innovation reaches `d/2` by `t`: on the enclosure event
a member reaches need only if its innovation does (RP5), the members' innovation paths are
independent, and a union over the `m`-member subsets gives `min 1 (ε + C(N,m) p^m)`. -/
theorem shortfall_SF12_of_tail {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}
    (S : PhysicalNoiseData Ω N n T Λ J 𝒩) [IsProbabilityMeasure S.μ] (t : ℝ≥0)
    (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (hi : ℝ → ℝ)
    (hhi : IntervalIntegrable hi volume 0 t) {zp d ε p : ℝ}
    (hzp : ∀ z, ∀ i ∈ members, mindActivity (S.start z).val i ≤ zp)
    (hshort : ∀ s ∈ Icc (0 : ℝ) t, expConv S.data.activity.ν zp hi s ≤ need - d)
    (E : Set Ω) (hfail : S.μ.real Eᶜ ≤ ε)
    (enclosure : ∀ z ∈ E, ∀ i ∈ members, ∀ s : HorizonTime (t : ℝ),
      actualTarget S i z s ≤ hi s)
    (htail : ∀ i ∈ members,
      S.μ.real {z | ∃ r : HorizonTime (t : ℝ), d / 2 ≤ |actualScalarDriver S t i z r|} ≤ p)
    (hind : iIndepFun (fun (i : members) z ↦ actualScalarDriver S t i z) S.μ) :
    S.μ.real {z | searchQuorum members m need (fun i ↦ actualScalarPath S t i z)} ≤
      min 1 (ε + (members.card.choose m : ℝ) * p ^ m) := by
  classical
  set μ := S.μ with hμdef
  set ν := S.data.activity.ν with hνdef
  have hν : 0 < ν := S.data.activity.ν_pos
  -- the innovation paths that reach d/2
  set A : Set C(HorizonTime (t : ℝ), ℝ) := {f | ∃ r, d / 2 ≤ |f r|} with hAdef
  have hA : MeasurableSet A := by
    have hc : Aᶜ = {f : C(HorizonTime (t : ℝ), ℝ) | MapsTo f univ (Ioo (-(d / 2)) (d / 2))} := by
      ext f
      simp only [hAdef, mem_compl_iff, mem_ofPred_eq, not_exists, not_le, MapsTo, mem_univ,
        true_implies, mem_Ioo, abs_lt]
    have ho : IsOpen Aᶜ := by
      rw [hc]
      exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioo
    exact ho.measurableSet.of_compl
  set Bad : Fin N → Set Ω := fun i ↦ actualScalarDriver S t i ⁻¹' A with hBad
  -- off its excursion event, on E, a member stays below need through t
  have hbelow : ∀ z ∈ E, ∀ i ∈ members, z ∉ Bad i → ∀ s : HorizonTime (t : ℝ),
      actualScalarPath S t i z s < need := by
    intro z hz i hi' hzi s
    set G := S.globalData z with hGdef
    have hξ : ∀ r : HorizonTime (t : ℝ), |G.driver (r : ℝ).toNNReal (.inr (.inl i))| < d / 2 := by
      intro r
      rw [← actualScalarDriver_apply]
      by_contra hr
      exact hzi ⟨r, le_of_not_gt hr⟩
    have hcont : Continuous fun r : ℝ ↦ |G.driver r.toNNReal (.inr (.inl i))| :=
      ((continuous_apply _).comp (G.driver.continuous.comp continuous_real_toNNReal)).abs
    obtain ⟨r0, hr0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr s.2.1)
      (hcont.continuousOn (s := Icc 0 (s : ℝ)))
    have hϖ : |G.driver r0.toNNReal (.inr (.inl i))| < d / 2 :=
      hξ ⟨r0, hr0.1, hr0.2.trans s.2.2⟩
    have hcorr := G.activity_near_targetConv i (t1 := s)
      (ϖ := |G.driver r0.toNNReal (.inr (.inl i))|) (fun r hr ↦ hmax hr) s ⟨s.2.1, le_rfl⟩
    have h0 : mindActivity (G.state 0) i ≤ zp := by
      rw [physicalGlobal_state_zero]; exact hzp z i hi'
    have hconv : G.targetConv i s ≤ expConv ν zp hi s :=
      expConv_mono hν s.2.1 h0 (G.target_integrable i s.2.1)
        (hhi.mono_set (by
          rw [uIcc_of_le s.2.1, uIcc_of_le t.coe_nonneg]
          exact Icc_subset_Icc le_rfl s.2.2))
        fun w hw ↦ enclosure z hz i hi' ⟨w, hw.1, hw.2.trans s.2.2⟩
    have hup := hshort s ⟨s.2.1, s.2.2⟩
    have h1 := (abs_le.mp hcorr).2
    change mindActivity (G.state s) i < need
    linarith
  -- the quorum event needs m members past their excursions, or the enclosure's failure
  set U := ⋃ Tm ∈ (Finset.univ : Finset members).powersetCard m, ⋂ i ∈ Tm, Bad i with hU
  have hsub : {z | searchQuorum members m need (fun i ↦ actualScalarPath S t i z)} ⊆ Eᶜ ∪ U := by
    rintro z ⟨s, hs⟩
    by_cases hz : z ∈ E
    swap
    · exact Or.inl hz
    right
    set F := members.filter (fun i ↦ need ≤ actualScalarPath S t i z s) with hF
    have hcard : m ≤ (F.subtype (· ∈ members)).card := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem fun i hi ↦ (Finset.mem_filter.mp hi).1]
      exact hs
    obtain ⟨Tm, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
    rw [hU, mem_iUnion₂]
    refine ⟨Tm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, ?_⟩
    rw [mem_iInter₂]
    intro i hiT
    have hiF := Finset.mem_subtype.mp (hTsub hiT)
    obtain ⟨him, hneed⟩ := Finset.mem_filter.mp hiF
    by_contra hbad
    have := hbelow z hz i him hbad s
    linarith
  -- the members' excursions are independent
  have hprod : ∀ Tm : Finset members, μ.real (⋂ i ∈ Tm, Bad i) = ∏ i ∈ Tm, μ.real (Bad i) := by
    intro Tm
    have h := hind.meas_biInter (S := Tm) (s := fun i ↦ Bad i)
      (fun i _ ↦ ⟨A, hA, rfl⟩)
    rw [measureReal_def, h, ENNReal.toReal_prod]
    rfl
  -- the union over the m-member subsets
  have hUle : μ.real U ≤ (members.card.choose m : ℝ) * p ^ m := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ Tm ∈ (Finset.univ : Finset members).powersetCard m,
        μ.real (⋂ i ∈ Tm, Bad i) ≤ p ^ m := by
      intro Tm hTm
      rw [hprod Tm, ← (Finset.mem_powersetCard.mp hTm).2, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ htail i i.2
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]
  refine le_min measureReal_le_one ?_
  calc μ.real {z | searchQuorum members m need (fun i ↦ actualScalarPath S t i z)}
      ≤ μ.real (Eᶜ ∪ U) := measureReal_mono hsub
    _ ≤ μ.real Eᶜ + μ.real U := measureReal_union_le _ _
    _ ≤ ε + (members.card.choose m : ℝ) * p ^ m := add_le_add hfail hUle

/-- 11.14 (SF12): the variance bound. `χ²t` is at most `𝒱(t) = χ²(e^{2νt} − 1)/(2ν)`, so a tail
`2exp(-(d/2)²/(2χ²t))` is at most `2exp(-d²/(8𝒱(t)))`. -/
theorem shortfall_exponent_le {ν χ d t : ℝ} (hν : 0 < ν) (ht : 0 < t) (hχ : 0 < χ ^ 2) :
    2 * Real.exp (-(d / 2) ^ 2 / (2 * (χ ^ 2 * t))) ≤
      2 * Real.exp (-(d ^ 2 / (8 * (χ ^ 2 * (Real.exp (2 * ν * t) - 1) / (2 * ν))))) := by
  have htV : t ≤ (Real.exp (2 * ν * t) - 1) / (2 * ν) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.add_one_le_exp (2 * ν * t)]
  have hLV : χ ^ 2 * t ≤ χ ^ 2 * (Real.exp (2 * ν * t) - 1) / (2 * ν) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left htV hχ.le
  have hpos : 0 < 8 * (χ ^ 2 * t) := by positivity
  have hq : d ^ 2 / (8 * (χ ^ 2 * (Real.exp (2 * ν * t) - 1) / (2 * ν))) ≤
      (d / 2) ^ 2 / (2 * (χ ^ 2 * t)) := by
    rw [show (d / 2) ^ 2 / (2 * (χ ^ 2 * t)) = d ^ 2 / (8 * (χ ^ 2 * t)) by field_simp; ring]
    exact div_le_div_of_nonneg_left (sq_nonneg d) hpos (by linarith)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [neg_div]
  linarith

/-- 11.14 (SF12), THE INDEPENDENT SHORTFALL BOUND. See the module header; `hi` is the upper
target function, `zp` the upper comparison's start, `d` the shortfall, `χ` the members' common
loading norm, `E` the enclosure event with failure at most `ε`. -/
theorem independent_shortfall_SF12 (experiment : AdmittedExperiment Ω N n T Λ J) (t : ℝ≥0)
    (ht : 0 < t) (members : Finset (Fin N)) (m : ℕ) (need : ℝ) (hi : ℝ → ℝ)
    (hhi : IntervalIntegrable hi volume 0 t) {zp d χ ε : ℝ} (hd : 0 < d)
    (hzp : ∀ z, ∀ i ∈ members,
      mindActivity (experiment.data.toPhysicalBrownianData.start z).val i ≤ zp)
    (hshort : ∀ s ∈ Icc (0 : ℝ) t,
      expConv experiment.data.toPhysicalBrownianData.data.activity.ν zp hi s ≤ need - d)
    (E : Set Ω) (hfail : experiment.data.μ.real Eᶜ ≤ ε)
    (enclosure : ∀ z ∈ E, ∀ i ∈ members, ∀ s : HorizonTime (t : ℝ),
      actualTarget experiment.data.toPhysicalBrownianData i z s ≤ hi s)
    (hχ : ∀ i ∈ members,
      Real.sqrt (loadNormSq (experiment.constant.matrix (.inr (.inl i)))) ≤ χ)
    (hind : iIndepFun (fun (i : members) z ↦
      actualScalarDriver experiment.data.toPhysicalBrownianData t i z) experiment.data.μ) :
    experiment.data.μ.real {z | searchQuorum members m need
        (fun i ↦ actualScalarPath experiment.data.toPhysicalBrownianData t i z)} ≤
      min 1 (ε + (members.card.choose m : ℝ) *
        min 1 (2 * Real.exp (-(d ^ 2 / (8 * (χ ^ 2 *
          (Real.exp (2 * experiment.data.toPhysicalBrownianData.data.activity.ν * t) - 1) /
            (2 * experiment.data.toPhysicalBrownianData.data.activity.ν)))))) ^ m) := by
  classical
  set S := experiment.data.toPhysicalBrownianData with hSdef
  set μ := experiment.data.μ with hμdef
  have : IsProbabilityMeasure μ := experiment.ground.probability
  set ν := S.data.activity.ν with hνdef
  have hν : 0 < ν := S.data.activity.ν_pos
  have htr : (0 : ℝ) < t := ht
  set V := χ ^ 2 * (Real.exp (2 * ν * t) - 1) / (2 * ν) with hVdef
  set p := min 1 (2 * Real.exp (-(d ^ 2 / (8 * V)))) with hpdef
  have hgood := physicalBrownian_good_ae S
  -- each member's excursion has probability at most p
  have hp : ∀ i ∈ members,
      μ.real {z | ∃ r : HorizonTime (t : ℝ), d / 2 ≤ |actualScalarDriver S t i z r|} ≤ p := by
    intro i hi'
    refine le_min measureReal_le_one ?_
    set M := experiment.constant.matrix (.inr (.inl i))
    have hae : {z | ∃ r : HorizonTime (t : ℝ), d / 2 ≤ |actualScalarDriver S t i z r|} ≤ᵐ[μ]
        {z | ∃ r ≤ t, d / 2 ≤ |loadedSum M experiment.ground.brownian r z|} := by
      filter_upwards [hgood] with z hzG hz
      obtain ⟨r, hr⟩ := hz
      refine ⟨(r : ℝ).toNNReal, Real.toNNReal_le_iff_le_coe.mpr r.2.2, ?_⟩
      rw [← admitted_driver_eq experiment hzG, ← actualScalarDriver_apply]
      exact hr
    have h1 : μ.real {z | ∃ r : HorizonTime (t : ℝ), d / 2 ≤ |actualScalarDriver S t i z r|} ≤
        μ.real {z | ∃ r ≤ t, d / 2 ≤ |loadedSum M experiment.ground.brownian r z|} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
    have : IsProbabilityMeasure experiment.ground.μ := experiment.ground.probability
    have h2 := loaded_excursion experiment.ground.isBrownian experiment.ground.joint_independent M
      t ht (half_pos hd)
    refine h1.trans (h2.trans ?_)
    split_ifs with h0
    · positivity
    have hℓ : 0 < loadNormSq M := lt_of_le_of_ne (loadNormSq_nonneg M) (Ne.symm h0)
    have hℓχ : loadNormSq M ≤ χ ^ 2 := by
      have := hχ i hi'
      rw [← Real.sq_sqrt (loadNormSq_nonneg M)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
    have htV : (t : ℝ) ≤ (Real.exp (2 * ν * t) - 1) / (2 * ν) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.add_one_le_exp (2 * ν * t)]
    have hLV : loadNormSq M * t ≤ V := by
      rw [hVdef, mul_div_assoc]
      exact mul_le_mul hℓχ htV htr.le (sq_nonneg χ)
    have hpos : 0 < 8 * (loadNormSq M * t) := by positivity
    have hq : d ^ 2 / (8 * V) ≤ (d / 2) ^ 2 / (2 * loadNormSq M * t) := by
      rw [show (d / 2) ^ 2 / (2 * loadNormSq M * t) = d ^ 2 / (8 * (loadNormSq M * t)) by
        field_simp; ring]
      exact div_le_div_of_nonneg_left (sq_nonneg d) hpos (by linarith)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have : IsProbabilityMeasure S.μ := experiment.ground.probability
  exact shortfall_SF12_of_tail S t members m need hi hhi hzp hshort E hfail enclosure hp hind

end
end MindFormal
