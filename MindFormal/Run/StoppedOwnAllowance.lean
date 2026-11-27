import MindFormal.Run.OwnConditionalExcursion
import MindFormal.Run.ConditionalRowBudget
import MindFormal.Tools.SequentialEvents
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- The original stopped innovation, together with its local coefficient cap.
The cap is inside the event being priced; it is never a supplied chance bound. -/
def stoppedOwnFailure (c : CoordinateIndex (Fin N) n T Λ)
    (τ σ : Ω → WithTop ℝ≥0) (h : ℝ≥0) (A : Set Ω) (d G : ℝ) : Set Ω :=
  {ω | ω ∈ A ∧
    (∃ t ≤ E.horizon,
      d ≤ |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c) σ)
        (fun ω ↦ τ ω+h) t ω-
        stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω c) σ) τ t ω|) ∧
    ∀ᵐ s : ℝ≥0 ∂timeMeasure.restrict (Ioc 0 E.horizon),
      τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω+h ∧ (s : WithTop ℝ≥0) ≤ σ ω →
        ∑ j, (E.ownLoading ω s c j)^2 ≤ G^2}

/-- Arbitrary native stops retain the exact zero-row convention of FR8.
The positive-variance estimate is the existing own-driver theorem. -/
theorem stoppedOwnFailure_price (c : CoordinateIndex (Fin N) n T Λ)
    {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (hσ : IsStoppingTime E.ground.filtration σ) (h : ℝ≥0) (hh : 0 < h)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    {d G : ℝ} (hd : 0 < d) :
    E.ground.μ.real (E.stoppedOwnFailure c τ σ h A d G) ≤
      conditionalRowPrice d G h*E.ground.μ.real A := by
  have := E.ground.probability
  by_cases hz : G=0
  · rw [conditionalRowPrice,ite_eq_left hz,zero_mul]
    have hsmall (v : ℝ) (hv : 0 < v) :
        E.ground.μ.real (E.stoppedOwnFailure c τ σ h A d G) ≤
          2*Real.exp (-d^2/(2*(v^2*h)))*E.ground.μ.real A := by
      apply le_trans (measureReal_mono (s₂ := E.stoppedOwnFailure c τ σ h A d v) ?_)
        (E.ownDuration_exp_bound c hτ hσ h hA hd
          (mul_pos (sq_pos_of_pos hv) (show 0 < (h : ℝ) from hh)))
      rintro ω ⟨ha,he,hc⟩
      refine ⟨ha,he,?_⟩
      filter_upwards [hc] with s hs ht
      have hz' : ∑ j, (E.ownLoading ω s c j)^2 ≤ 0 := by
        simpa only [hz,zero_pow two_ne_zero] using hs ht
      exact hz'.trans (sq_nonneg v)
    have hlim : Tendsto (fun r : ℝ ↦ 2*Real.exp (-r)*E.ground.μ.real A)
        atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2).mul_const
        (E.ground.μ.real A)
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    let v := Real.sqrt (d^2/(2*r*(h : ℝ)))
    have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
    have hv2 : v^2=d^2/(2*r*(h : ℝ)) := Real.sq_sqrt (by positivity)
    have he : -d^2/(2*(v^2*(h : ℝ))) = -r := by
      rw [hv2]
      field_simp
    simpa only [he] using hsmall v hv
  · exact (E.ownDuration_exp_bound c hτ hσ h hA hd
      (mul_pos (sq_pos_of_ne_zero hz) (show 0 < (h : ℝ) from hh))).trans_eq
      (by rw [conditionalRowPrice,ite_eq_right hz])

/-- One measurable event controls every original scalar row whenever that
row's cap holds up to the supplied stop. The stop can include the next act;
no coefficient control after it is requested. Zero rows have zero price. -/
theorem stoppedOwnAllowance_event {D : Type*} [Fintype D]
    (row : D → CoordinateIndex (Fin N) n T Λ)
    {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime E.ground.filtration τ)
    (hσ : IsStoppingTime E.ground.filtration σ) (h : ℝ≥0) (hh : 0 < h)
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (d G : D → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ A ∧
      E.ground.μ.real A-(∑ i,conditionalRowPrice (d i) (G i) h)*E.ground.μ.real A ≤
        E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧ ∀ i,
        (∀ᵐ s : ℝ≥0 ∂timeMeasure.restrict (Ioc 0 E.horizon),
          τ ω < s ∧ (s : WithTop ℝ≥0) ≤ τ ω+h ∧ (s : WithTop ℝ≥0) ≤ σ ω →
            ∑ j, (E.ownLoading ω s (row i) j)^2 ≤ (G i)^2) →
        ∀ t ≤ E.horizon,
          |stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ)
            (fun ω ↦ τ ω+h) t ω-
            stoppedProcess (stoppedProcess (fun t ω ↦ E.ownPath t ω (row i)) σ) τ t ω| < d i := by
  have := E.ground.probability
  obtain ⟨good,hm,ha,hg,hp⟩ := finite_certificate_event E.ground.μ A
    (hτ.measurableSpace_le _ hA) (ε := 1-E.ground.μ.real A) (by linarith)
    (fun i ↦ E.stoppedOwnFailure (row i) τ σ h A (d i) (G i))
    (fun i ↦ conditionalRowPrice (d i) (G i) h*E.ground.μ.real A)
    (fun i ↦ E.stoppedOwnFailure_price (row i) hτ hσ h hh hA (hd i))
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  refine ⟨good,hm,ha,?_,fun ω hω ↦ ⟨(hg ω hω).1,?_⟩⟩
  · have hb := min_le_right (1 : ℝ)
      (1-E.ground.μ.real A+∑ i,conditionalRowPrice (d i) (G i) h*E.ground.μ.real A)
    rw [← Finset.sum_mul] at hb hp
    linarith
  · intro i hc t ht
    apply lt_of_not_ge
    intro he
    exact (hg ω hω).2 i ⟨ha hω,⟨t,ht,he⟩,hc⟩

end
end MindFormal.StateExperiment
