import MindFormal.Chapters.Ch12.Writers
import MindFormal.Run.OwnIntegral
import MindFormal.Tools.ConditionalMomentClosure
set_option linter.style.header false

/-! The stationary expectation step and its explicit remaining premise.
The native innovation premise is proved below for globally bounded rows.
Its extension to unbounded writer rows under the entry's moment holds remains
open; no stationary law or moment bound is asserted to exist. -/
namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal BigOperators
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The named remaining premise in the general stationary writer step.
This is a property to prove, not an axiom or a field of an admitted mind. -/
def OwnInnovationMeanZero (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ) : Prop :=
  Integrable (fun ω ↦ (E.supportHistory ω).driver t c) E.ground.μ ∧
    (∫ ω, (E.supportHistory ω).driver t c ∂E.ground.μ) = 0

/-- A primitive global amplitude-row bound discharges OwnInnovationMeanZero
on the actual own run. Activity rows have such a bound by admission; requiring
it of a writer row is the explicitly narrower bounded-row corner. -/
theorem own_innovation_mean_bounded (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) {K : ℝ}
    (hrow : ∀ z ∈ instanceArgumentDomain, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ K ^ 2)
    (t : ℝ≥0) : OwnInnovationMeanZero E t c := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  have he : (fun ω ↦ (E.supportHistory ω).driver t c) =ᵐ[E.ground.μ]
      itoVecCont E.ground.brownian E.horizon (E.ownRow c hrow) t := by
    filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
      E.ownPath_eq_integral c hrow] with ω hgood hpath
    exact (E.own_driver_eq hgood t c).trans (hpath t)
  have hm := itoVecCont_martingale hB E.horizon (E.ownRow c hrow)
  refine ⟨(hm.integrable t).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  have h := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  simp only [setIntegral_univ] at h
  rw [← h]
  simp only [(itoVecCont_spec hB E.horizon _).2.1, integral_zero]

/-- For activity, admission itself discharges the native zero-mean premise.
No extra bounded-row corner is needed for this band. -/
theorem own_activity_mean (E : StateExperiment Ω N n T Λ J) (t : ℝ≥0) (i : Fin N) :
    OwnInnovationMeanZero E t (.inr (.inl i)) := by
  obtain ⟨K, hK⟩ := E.admission.activity_amplitude_bounded
  apply own_innovation_mean_bounded E _ (K := Real.sqrt (Fintype.card J) * K)
  intro z hz
  calc
    (∑ j, (E.mind.amplitude z (.inr (.inl i)) j) ^ 2) ≤ ∑ _j : J, K ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hj : |E.mind.amplitude z (.inr (.inl i)) j| ≤ |K| :=
        (norm_le_pi_norm _ j).trans ((hK z hz i).trans (le_abs_self K))
      exact (sq_le_sq).mpr hj
    _ = (Real.sqrt (Fintype.card J) * K) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simp

/-- The complete finite-variation increment, including the native reflection
only in activity coordinates. -/
def accumulatedDrift (E : StateExperiment Ω N n T Λ J) (t : ℝ≥0)
    (c : CoordinateIndex (Fin N) n T Λ) (ω : Ω) : ℝ :=
  (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift (E.supportHistory ω).data
    ((E.supportHistory ω).input s) ((E.supportHistory ω).pulse s)
    ((E.supportHistory ω).state s) c) +
    (match c with | .inr (.inl i) => (E.supportHistory ω).realPush t i | _ => 0)

/-- J7's integrated stationary balance on the own run, conditional on the
explicitly named OwnInnovationMeanZero. Equal laws and integrability are the
entry's stationary-regime holds. The actual equation is derived, not assumed. -/
theorem stationary_integrated_balance_own (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (c : CoordinateIndex (Fin N) n T Λ)
    (h0 : Integrable (fun ω ↦ (E.supportHistory ω).state 0 c) E.ground.μ)
    (hD : Integrable (accumulatedDrift E t c) E.ground.μ)
    (hmeanOwn : OwnInnovationMeanZero E t c)
    (hstationary : IdentDistrib (fun ω ↦ (E.supportHistory ω).state t c)
      (fun ω ↦ (E.supportHistory ω).state 0 c) E.ground.μ E.ground.μ) :
    (∫ ω, accumulatedDrift E t c ω ∂E.ground.μ) = 0 := by
  have heq : (fun ω ↦ (E.supportHistory ω).state t c) =ᵐ[E.ground.μ]
      fun ω ↦ (E.supportHistory ω).state 0 c + accumulatedDrift E t c ω +
        (E.supportHistory ω).driver t c := by
    apply Eventually.of_forall
    intro ω
    dsimp only
    rw [E.support_history_equation ω t t.coe_nonneg c, Real.toNNReal_coe]
    unfold accumulatedDrift
    rcases c with ij | (i | (iba | il)) <;> dsimp only <;> ring
  exact stationary_increment_balance h0 hD hmeanOwn.1 hmeanOwn.2 hstationary heq

/-- J7's pointwise expectation follows from the integrated native balance
and stationarity of the complete drift. The reflection expectation is retained
as its mean rate. The sole unproved native premise at general writer-row
generality is hmeanOwn; all other hypotheses are the declared regime holds. -/
theorem stationary_drift_balance_own (E : StateExperiment Ω N n T Λ J)
    (t : ℝ≥0) (ht : 0 < t) (c : CoordinateIndex (Fin N) n T Λ)
    (h0 : Integrable (fun ω ↦ (E.supportHistory ω).state 0 c) E.ground.μ)
    (hdrift : Integrable (fun p : Ω × ℝ ↦ assembledDrift (E.supportHistory p.1).data
      ((E.supportHistory p.1).input p.2) ((E.supportHistory p.1).pulse p.2)
      ((E.supportHistory p.1).state p.2) c) (E.ground.μ.prod (volume.restrict (Ioc 0 t))))
    (hreflection : Integrable (fun ω ↦ match c with
      | .inr (.inl i) => (E.supportHistory ω).realPush t i | _ => 0) E.ground.μ)
    (hmeanOwn : OwnInnovationMeanZero E t c)
    (hstationary : IdentDistrib (fun ω ↦ (E.supportHistory ω).state t c)
      (fun ω ↦ (E.supportHistory ω).state 0 c) E.ground.μ E.ground.μ)
    (hstationaryDrift : ∀ s ∈ Ioc (0 : ℝ) t, IdentDistrib
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input s)
        ((E.supportHistory ω).pulse s) ((E.supportHistory ω).state s) c)
      (fun ω ↦ assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
        ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) c)
      E.ground.μ E.ground.μ) :
    (∫ ω, assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input 0)
      ((E.supportHistory ω).pulse 0) ((E.supportHistory ω).state 0) c ∂E.ground.μ) +
      (∫ ω, (match c with | .inr (.inl i) => (E.supportHistory ω).realPush t i | _ => 0)
        ∂E.ground.μ) / t = 0 := by
  have := E.ground.probability
  let d := fun ω s ↦ assembledDrift (E.supportHistory ω).data
    ((E.supportHistory ω).input s) ((E.supportHistory ω).pulse s)
    ((E.supportHistory ω).state s) c
  let R := fun ω ↦ match c with | .inr (.inl i) => (E.supportHistory ω).realPush t i | _ => 0
  have hi : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), d ω s) E.ground.μ := by
    simpa only [intervalIntegral.integral_of_le t.coe_nonneg] using hdrift.integral_prod_left
  have he := stationary_integrated_balance_own E t c h0 (hi.add hreflection)
    hmeanOwn hstationary
  change (∫ ω, ((∫ s in (0 : ℝ)..(t : ℝ), d ω s) + R ω) ∂E.ground.μ) = 0 at he
  rw [integral_add hi hreflection] at he
  have hswap : (∫ ω, (∫ s in (0 : ℝ)..(t : ℝ), d ω s) ∂E.ground.μ) =
      (t : ℝ) * ∫ ω, d ω 0 ∂E.ground.μ := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    rw [integral_integral_swap hdrift]
    calc
      _ = ∫ _s in Ioc (0 : ℝ) t, (∫ ω, d ω 0 ∂E.ground.μ) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hstationaryDrift s hs).integral_eq
      _ = _ := by simp
  rw [hswap] at he
  have ht' : (t : ℝ) ≠ 0 := (show (0 : ℝ) < t from ht).ne'
  change (∫ ω, d ω 0 ∂E.ground.μ) + (∫ ω, R ω ∂E.ground.μ) / t = 0
  field_simp
  nlinarith [he]

end
end MindFormal.Judgment
