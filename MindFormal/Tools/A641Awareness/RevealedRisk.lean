import MindFormal.Tools.A641Awareness.FactorRisk

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A641Awareness.FactorRisk
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω D : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [Fintype D] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Z : D → Ω → Bool) (hZ : ∀ d,Measurable (Z d))

include hZ

def subprod (S : Finset D) (ω : Ω) : ℝ := ∏ d:S,bit (Z d ω)

omit [Fintype D] [IsProbabilityMeasure μ] in
lemma subprod_integral {π : ℝ} (hπ : ∀ d,μ.real (Z d ⁻¹' {true})=π)
    (hi : iIndepFun Z μ) (S : Finset D) :
    (∫ ω,subprod Z S ω ∂μ)=π^S.card := by
  have hind := (iIndepFun.precomp (f:=Z) (g:=fun d:S ↦ (d:D)) Subtype.val_injective hi).comp
    (fun _ ↦ bit) (fun _ ↦ bit_measurable)
  have hh := hind.integral_fun_prod_eq_prod_integral
    (fun d ↦ (bit_measurable.comp (hZ d)).aestronglyMeasurable)
  change (∫ ω,(∏ d:S,bit (Z d ω)) ∂μ)=_
  simp only [Function.comp_def] at hh
  rw [hh]
  have he (d:S) : (∫ ω,bit (Z d ω) ∂μ)=π := by
    have heq : (fun ω ↦ bit (Z d ω))=(Z d ⁻¹' {true}).indicator (1:Ω→ℝ) := by
      funext ω;simp [bit,Set.indicator]
    rw [heq,integral_indicator ((hZ d) (measurableSet_singleton _))]
    change (∫ _ in Z d ⁻¹' {true},(1:ℝ) ∂μ)=_
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hπ d
  simp_rw [he]
  simp

omit hZ [Fintype D] in
omit mΩ in
lemma subprod_sq (S : Finset D) (ω : Ω) : subprod Z S ω^2=subprod Z S ω := by
  unfold subprod
  rw [← Finset.prod_pow]
  simp only [bit_sq]

omit hZ in
omit mΩ in
lemma subprod_split (S : Finset D) : conjunction Z=subprod Z S*subprod Z Sᶜ := by
  funext ω
  change (∏ d,bit (Z d ω))=(∏ d:S,bit (Z d ω))*(∏ d:↑Sᶜ,bit (Z d ω))
  rw [Finset.prod_coe_sort S (fun d ↦ bit (Z d ω)),
    Finset.prod_coe_sort Sᶜ (fun d ↦ bit (Z d ω))]
  exact (Finset.prod_mul_prod_compl S (fun d ↦ bit (Z d ω))).symm

/-- Exactly the revealed-bit information condition. Every observed bit is
usable, and the whole unrevealed tuple is independent of that full record.
Independent private read randomization can be included in the record. -/
lemma revealed_posterior (hm : m≤mΩ) (S : Finset D) {π : ℝ}
    (hπ : ∀ d,μ.real (Z d ⁻¹' {true})=π) (hi : iIndepFun Z μ)
    (hseen : ∀ d∈S,@Measurable Ω Bool m inferInstance (Z d))
    (hmiss : Indep (MeasurableSpace.comap (fun ω (d:↑Sᶜ) ↦ Z d ω) inferInstance) m μ) :
    ConditionalRisk.posterior hm (target (μ:=μ) Z hZ)=ᵐ[μ]
      fun ω ↦ subprod Z S ω*π^(Fintype.card D-S.card) := by
  let rem := fun ω (d:↑Sᶜ) ↦ Z d ω
  have hU : MeasurableSpace.comap rem inferInstance≤mΩ :=
    (Measurable.of_eval (fun d:↑Sᶜ ↦ hZ d)).comap_le
  have hUs : @StronglyMeasurable Ω ℝ _ (MeasurableSpace.comap rem inferInstance) (subprod Z Sᶜ) := by
    let : MeasurableSpace Ω := MeasurableSpace.comap rem inferInstance
    have ht : Measurable (fun ω (d:↑Sᶜ) ↦ Z d ω) := Measurable.of_comap_le le_rfl
    exact ((Finset.measurable_prod (Finset.univ:Finset ↑Sᶜ) fun d _ ↦
      bit_measurable.comp ((measurable_pi_apply d).comp ht))).stronglyMeasurable
  have hOs : @StronglyMeasurable Ω ℝ _ m (subprod Z S) := by
    let : MeasurableSpace Ω := m
    exact (Finset.measurable_prod (Finset.univ:Finset S) fun d _ ↦ bit_measurable.comp (hseen d d.property)).stronglyMeasurable
  have hu := condExp_indep_eq hU hm hUs hmiss
  have hUi : Integrable (subprod Z Sᶜ) μ :=
    (conjunction_memLp (μ:=μ) (fun d:↑Sᶜ ↦ Z d) (fun d ↦ hZ d)).integrable (by norm_num)
  have hYi : Integrable (conjunction Z) μ :=
    (conjunction_memLp (μ:=μ) Z hZ).integrable (by norm_num)
  have hpull := condExp_mul_of_stronglyMeasurable_left hOs
    (by simpa only [← subprod_split] using hYi) hUi
  have hp := (conjunction_memLp (μ:=μ) Z hZ).condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
  apply hp.trans
  rw [subprod_split]
  apply hpull.trans
  filter_upwards [hu] with ω hω
  change subprod Z S ω*μ[subprod Z Sᶜ|m] ω=_
  rw [hω,subprod_integral Z hZ hπ hi,Finset.card_compl]

/-- AS6.12, including every specified native read's execution distance.
The optimum is attained by the conditional mean itself; a record generated
only from the revealed bits and independent noise has this same bound. -/
theorem revealed_risk (hm : m≤mΩ) (S : Finset D) {π : ℝ}
    (hπ : ∀ d,μ.real (Z d ⁻¹' {true})=π) (hi : iIndepFun Z μ)
    (hseen : ∀ d∈S,@Measurable Ω Bool m inferInstance (Z d))
    (hmiss : Indep (MeasurableSpace.comap (fun ω (d:↑Sᶜ) ↦ Z d ω) inferInstance) m μ)
    (read : Lp ℝ 2 μ) (hr : AEStronglyMeasurable[m] read μ) :
    ‖target (μ:=μ) Z hZ-ConditionalRisk.posterior hm (target (μ:=μ) Z hZ)‖^2=
        π^Fintype.card D*(1-π^(Fintype.card D-S.card)) ∧
    ‖target (μ:=μ) Z hZ-read‖^2=
      π^Fintype.card D*(1-π^(Fintype.card D-S.card))+
        ‖read-ConditionalRisk.posterior hm (target (μ:=μ) Z hZ)‖^2 := by
  have hp := revealed_posterior Z hZ hm S hπ hi hseen hmiss
  have hmoment : ‖ConditionalRisk.posterior hm (target (μ:=μ) Z hZ)‖^2=
      (π^(Fintype.card D-S.card))^2*π^S.card := by
    rw [ConditionalRisk.norm_sq]
    calc
      _ = ∫ ω,(π^(Fintype.card D-S.card))^2*subprod Z S ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [hp] with ω hω
        rw [hω,mul_pow,subprod_sq]
        ring
      _ = _ := by rw [integral_const_mul,subprod_integral Z hZ hπ hi]
  have hc : π^Fintype.card D=π^S.card*π^(Fintype.card D-S.card) := by
    rw [← pow_add,Nat.add_sub_of_le (Finset.card_le_univ S)]
  have hinfo : ‖target (μ:=μ) Z hZ-ConditionalRisk.posterior hm (target (μ:=μ) Z hZ)‖^2=
      π^Fintype.card D*(1-π^(Fintype.card D-S.card)) := by
    rw [ConditionalRisk.information hm _,target_moment Z hZ hπ hi,hmoment,hc]
    ring
  exact ⟨hinfo,by rw [ConditionalRisk.decomposition hm _ _ hr,hinfo]⟩

end
end MindFormal.A641Awareness.FactorRisk
