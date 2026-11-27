import MindFormal.Run.A783TwiceDynkin.Contract
set_option linter.style.header false

/-! **H01 as a conditional mean.** The relative bound of `h01`, held on every event known at
the cut inside the preparation, is the same bound on the conditional mean given the cut,
almost surely on the preparation. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

/-- **A function measurable at the cut whose integral over every event inside `P` is at most
`K μ(A)` in size is at most `K` in size, almost surely on `P`.** -/
theorem ae_abs_le_of_setIntegral {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {Y : Ω → ℝ} (hY : StronglyMeasurable[m] Y)
    (hYi : Integrable Y μ) {P : Set Ω} (hP : MeasurableSet[m] P) {K : ℝ}
    (h : ∀ A, MeasurableSet[m] A → A ⊆ P → |∫ ω in A, Y ω ∂μ| ≤ K * μ.real A) :
    ∀ᵐ ω ∂μ, ω ∈ P → |Y ω| ≤ K := by
  have hYm : Measurable[m] Y := hY.measurable
  have hnull : ∀ (g : Ω → ℝ), Measurable[m] g → Integrable g μ →
      (∀ A, MeasurableSet[m] A → A ⊆ P → ∫ ω in A, g ω ∂μ ≤ K * μ.real A) →
      ∀ᵐ ω ∂μ, ω ∉ P ∩ {ω | K < g ω} := by
    intro g hg hgi hle
    set A := P ∩ {ω | K < g ω}
    have hA : MeasurableSet[m] A := hP.inter (measurableSet_lt measurable_const hg)
    have hAm : MeasurableSet A := hm _ hA
    have hint : ∫ ω in A, (g ω - K) ∂μ ≤ 0 := by
      rw [integral_sub hgi.integrableOn (integrable_const K), setIntegral_const, smul_eq_mul,
        mul_comm]
      linarith [hle A hA inter_subset_left]
    have hpos : 0 ≤ᵐ[μ.restrict A] fun ω ↦ g ω - K :=
      ae_restrict_of_forall_mem hAm fun ω hω ↦ sub_nonneg.mpr hω.2.le
    have hA0 : μ A = 0 := by
      by_contra hne
      have hsupp : Function.support (fun ω ↦ g ω - K) ∩ A = A := by
        refine inter_eq_right.mpr fun ω hω ↦ ?_
        exact (sub_pos.mpr hω.2).ne'
      have := (setIntegral_pos_iff_support_of_nonneg_ae hpos
        (hgi.sub (integrable_const K)).integrableOn).mpr
          (by rw [hsupp]; exact pos_iff_ne_zero.mpr hne)
      linarith
    exact measure_eq_zero_iff_ae_notMem.mp hA0
  have h1 := hnull Y hYm hYi fun A hA hAP ↦ (le_abs_self _).trans (h A hA hAP)
  have h2 := hnull (fun ω ↦ -Y ω) hYm.neg hYi.neg fun A hA hAP ↦ by
    rw [integral_neg]
    exact (neg_le_abs _).trans (h A hA hAP)
  filter_upwards [h1, h2] with ω h1 h2 hω
  simp only [mem_inter_iff, mem_ofPred_eq, not_and, not_lt] at h1 h2
  exact abs_le.mpr ⟨by linarith [h2 hω], h1 hω⟩

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB} {a : A} {c m : ℝ≥0}
  [Fintype J] (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S)
  (floor : A674GeneralNoise.FloorOnly E) (Q : Protocol E a c m)

omit [Countable J] in
include hnull floor in
/-- **H01 given the cut**: the conditional mean of the read at `c + t` given the information at
the cut is the twice-Dynkin expansion at the cut state up to `ε t²`, almost surely on the
preparation, for every `t ≤ t₀`. -/
theorem h01_cond (hm : 0 < m) {f φ G : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ}
    (hf : Measurable f) {Mf : ℝ} (hMf : ∀ x, |f x| ≤ Mf)
    (hφ : ContDiff ℝ 2 φ) {Mφ C₁ C₂ : ℝ} (hMφ : ∀ x, |φ x| ≤ Mφ)
    (hφ1 : ∀ x i, |stateFirst φ x i| ≤ C₁) (hφ2 : ∀ x i k, |stateSecond φ x i k| ≤ C₂)
    (hfφ : ∀ x ∈ Q.U, f x = φ x) (hGφ : ∀ x ∈ Q.U, G x = gen Q.drift Q.cov φ x)
    (hdomφ : ∀ x ∈ Q.U, ∀ i ∈ activityCoords a, x i = 0 → stateFirst φ x i = 0)
    (hG : ContDiff ℝ 2 G) {MG D₁ D₂ : ℝ} (hMG : ∀ x, |G x| ≤ MG)
    (hG1 : ∀ x i, |stateFirst G x i| ≤ D₁) (hG2 : ∀ x i k, |stateSecond G x i k| ≤ D₂)
    (hdomG : ∀ x ∈ Q.U, ∀ i ∈ activityCoords a, x i = 0 → stateFirst G x i = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ t : ℝ≥0, 0 < t → t ≤ t₀ → ∀ᵐ ω ∂μ, ω ∈ Q.P →
      |condExp (ℱ c) μ (fun ω ↦ f (E.observed.path a (c + t) ω)) ω -
        (f (E.observed.path a c ω) + t * G (E.observed.path a c ω) +
          (t : ℝ) ^ 2 / 2 * gen Q.drift Q.cov G (E.observed.path a c ω))| ≤ ε * (t : ℝ) ^ 2 := by
  obtain ⟨t₀, ht₀, h⟩ := h01 hnull floor Q hm hf hMf hφ hMφ hφ1 hφ2 hfφ hGφ hdomφ hG hMG hG1
    hG2 hdomG hε
  refine ⟨t₀, ht₀, fun t ht0 htt ↦ ?_⟩
  have hHc := gen_continuousOn Q.drift_continuousOn Q.cov_continuousOn hG
  obtain ⟨CH, hCH⟩ := Q.U_compact.exists_bound_of_continuousOn hHc
  set H' : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ :=
    fun x ↦ if x ∈ Q.U then gen Q.drift Q.cov G x else 0
  have hH'm : Measurable H' := closed_piece_measurable Q.U_compact.isClosed hHc
  have hH'b : ∀ x, |H' x| ≤ max CH 0 := fun x ↦ by
    simp only [H']
    split_ifs with hx
    · have := hCH x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hxc : Measurable[ℱ c] (E.observed.path a c) := (E.observed.adapted a c).measurable
  set Z : Ω → ℝ := fun ω ↦ f (E.observed.path a c ω) + t * G (E.observed.path a c ω) +
    (t : ℝ) ^ 2 / 2 * H' (E.observed.path a c ω)
  have hZm : Measurable[ℱ c] Z :=
    ((hf.comp hxc).add (measurable_const.mul (hG.continuous.measurable.comp hxc))).add
      (measurable_const.mul (hH'm.comp hxc))
  have hbound : ∀ {g : MindState (Fin (N a)) (n a) (V a) (Λ a) → ℝ} {M : ℝ}, Measurable g →
      (∀ x, |g x| ≤ M) → ∀ s, Integrable (fun ω ↦ g (E.observed.path a s ω)) μ :=
    fun {g M} hg hM s ↦ Integrable.of_bound (C := M)
      (hg.comp ((E.observed.adapted a s).measurable.mono (ℱ.le s) le_rfl)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hM _))
  have hfi := hbound hf hMf
  have hGi := hbound hG.continuous.measurable hMG c
  have hHi := hbound hH'm hH'b c
  have hZi : Integrable Z μ := ((hfi c).add (hGi.const_mul _)).add (hHi.const_mul _)
  have hUc : ∀ ω ∈ Q.P, E.observed.path a c ω ∈ Q.U := fun ω hω ↦
    Q.margin _ (Q.prep_state ω hω) _ (by rw [dist_self]; exact Q.δ.coe_nonneg)
  have key := ae_abs_le_of_setIntegral (μ := μ) (ℱ.le c)
    ((stronglyMeasurable_condExp (f := fun ω ↦ f (E.observed.path a (c + t) ω))).sub
      hZm.stronglyMeasurable)
    (integrable_condExp.sub hZi) Q.P_measurable (K := ε * (t : ℝ) ^ 2) fun A hA hAP ↦ by
      have hAm : MeasurableSet A := ℱ.le c A hA
      simp only [Pi.sub_apply]
      rw [integral_sub integrable_condExp.integrableOn hZi.integrableOn,
        setIntegral_condExp (ℱ.le c) (hfi (c + t)) hA]
      have hZA : ∫ ω in A, Z ω ∂μ = (∫ ω in A, f (E.observed.path a c ω) ∂μ) +
          t * (∫ ω in A, G (E.observed.path a c ω) ∂μ) +
          (t : ℝ) ^ 2 / 2 * ∫ ω in A, gen Q.drift Q.cov G (E.observed.path a c ω) ∂μ := by
        have hHA : ∫ ω in A, H' (E.observed.path a c ω) ∂μ =
            ∫ ω in A, gen Q.drift Q.cov G (E.observed.path a c ω) ∂μ :=
          setIntegral_congr_fun hAm fun ω hω ↦ by simp only [H', hUc ω (hAP hω), ite_true]
        simp only [Z]
        rw [integral_add (f := fun ω ↦ f (E.observed.path a c ω) +
            (t : ℝ) * G (E.observed.path a c ω))
          (g := fun ω ↦ (t : ℝ) ^ 2 / 2 * H' (E.observed.path a c ω))
          ((hfi c).integrableOn.add (hGi.const_mul _).integrableOn)
          (hHi.const_mul _).integrableOn, integral_add (f := fun ω ↦ f (E.observed.path a c ω))
          (g := fun ω ↦ (t : ℝ) * G (E.observed.path a c ω)) (hfi c).integrableOn
          (hGi.const_mul _).integrableOn, integral_const_mul, integral_const_mul, hHA]
      rw [hZA]
      exact (h t ht0 htt A hA hAP).trans (le_of_eq (by ring))
  filter_upwards [key] with ω hω hωP
  have := hω hωP
  simp only [Z, Pi.sub_apply, H', hUc ω hωP, ite_true] at this
  exact this

end
end MindFormal.A783TwiceDynkin
