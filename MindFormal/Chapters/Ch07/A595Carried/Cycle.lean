import MindFormal.Example.A595Carried.CycleMechanisms
import MindFormal.Example.A595Carried.CycleCertificate
import MindFormal.Example.A595Carried.CycleVariation
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory Filter Topology MindFormal.A595Carried.Cycle
open scoped NNReal

/-- 12.29.8, RC9.6. P: the printed two-content, two-element instance,
native reference and causal received-stream program, and an arbitrary
completed finite original Brownian ground. H: a positive finite horizon,
positive original innovation amplitude and driver allowance at most .001;
no desired native record, presence, recurrence, corridor or event is supplied.
C: the full I--III/D4 reference has its own IV and V events at every integer,
its strict-past V record produces the alternating 101/100 deliveries, its
presences saturate by an invariant-box proof, and its vector III has the
displayed phase maps and distinct limiting endpoints. Consequently the whole
physical reference has no point limit. Both II terms are nonzero, all value
coordinates move initially, and the gain changes along the solved path.
On one constructed measurable event of mass at least
1-20 exp(-b²/(2 ε² H)), all ten original nontrace innovations are paid, the
actual complete IV/V record and returned inputs agree, the full-state error
is at most 2b exp(2 L t), and each value error is at most 3b. No relation or
value is reflected or capped; activity retains its minimal zero-floor push.
On one probability-one set no W/v coordinate is constant on any nondegenerate
interval, by its original positive quadratic variation and finite-variation
native drift remainder.
This excludes universal point settlement; it does not assert that all other
coordinates approach a cycle or that a stationary law exists. Steps: none. -/
@[clause "12.29" 8]
theorem result_12_29_8_L598 {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    {ε : ℝ} (hε : 0<ε) (H : ℝ≥0) (hH : 0<H)
    {b : ℝ} (hb : 0<b) (hbsmall : b≤ 1/1000) :
    InstanceAdmission (mind ε) ∧
    (∀ t∈Ici (0:ℝ),
      (∀ i j,0≤ mindRelation (reference.state t) i j ∧ mindRelation (reference.state t) i j≤ 1) ∧
      (∀ i,reference.data.presence (mindTrace (reference.state t) i)=1/10)) ∧
    (∀ K : ℝ≥0,∀ k : ℕ,(k:ℝ)≤ K →
      ((reference.native K true).search k).event=some ((k:ℝ),0) ∧
      ((reference.native K false).search k).event=some ((k:ℝ),0)) ∧
    (∀ k : ℕ,∀ t∈Ioo (k:ℝ) (k+1:ℝ),
      reference.input t=if Even k then ![101,100] else ![100,100]) ∧
    (∀ t∈Ici (0:ℝ),w 1 t=5*(1-Real.exp (-t/25))) ∧
    (∀ k : ℕ,∀ t∈Icc (k:ℝ) (k+1:ℝ),
      w 0 t=(if Even k then (101/20:ℝ) else 5)+
        (w 0 k-(if Even k then (101/20:ℝ) else 5))*Real.exp (-(1/50:ℝ)*(t-k))) ∧
    (∀ m : ℕ,w 0 (2*(m:ℝ))=TwoPhase.low+(w 0 0-TwoPhase.low)*TwoPhase.gamma^(2*m)) ∧
    (Tendsto (fun m : ℕ ↦ w 0 (2*(m:ℝ))) atTop (𝓝 TwoPhase.low) ∧
      Tendsto (fun m : ℕ ↦ w 0 (2*(m:ℝ)+1)) atTop (𝓝 TwoPhase.high)) ∧
    (0<TwoPhase.high-TwoPhase.low) ∧
    (¬∃ z : MindState (Fin 2) 2 Unit Unit,Tendsto (fun t : ℝ ↦ reference.state t) atTop (𝓝 z)) ∧
    (actualGain reference (1/50)<actualGain reference (1/100)) ∧
    (∀ i j,0<(1-reference.data.β)*reference.data.presence (mindTrace (reference.state 0) j)*
      actualError reference i 0 ∧
      0<reference.data.β*mindActivity (reference.state 0) i*
        (reference.data.presence (mindTrace (reference.state 0) j)-mindRelation (reference.state 0) i j)) ∧
    (∀ i b',0<assembledDrift reference.data (reference.input 0) (reference.pulse 0) (reference.state 0)
      (.inr (.inr (.inl (i,b',()))))) ∧
    (∃ good : Set Ω,MeasurableSet good ∧
      1-20*Real.exp (-(b^2/(2*ε^2*(H:ℝ))))≤ B.μ.real good ∧
      ∀ z∈good,CertifiedPath B hB hε H b z) ∧
    (∀ᵐ z ∂B.μ,∀ d : SignedRows,∀ u v : ℝ≥0,u<v → v≤ H →
      ∀ χ : ℝ,¬∀ t∈Icc u v,
        ((experiment B hB ε hε H).supportHistory z).state t (signedRow d)=χ) := by
  refine ⟨admitted hε,fun t ht ↦ ⟨(reference_box t ht).1,reference_presence ht⟩,
    fun K k hk ↦ ⟨reference_focuses K k hk,reference_actions K k hk⟩,
    fun k _ ht ↦ reference_input_phase k ht,fun _ ht ↦ w_second ht,
    fun k _ ht ↦ w_phase k ht,w_even_exact,w_endpoint_limits,?_,
    reference_no_point_limit,gain_moves,initial_writers,initial_values,
    cycle_certificate B hB hε H b hH hb hbsmall,signed_no_flat B hB hε H⟩
  exact TwoPhase.gap.2

end
end MindFormal.A595Carried
