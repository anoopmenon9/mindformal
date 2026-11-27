import MindFormal.Run.CountableContinuationRepair.Outcomes
import MindFormal.Run.CountableContinuationRepair.CommonBattery
import MindFormal.Chapters.Ch08.TemplateErrors
import MindFormal.Equations.TargetLipschitz
import MindTag
set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.CountableContinuationRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- P11's verified deterministic presence/template equations, including
ramp derivatives and delivery mismatch. This verifies the reference's
identity-response bank; arbitrary mixed responses use the full H11 tube. -/
structure TemplateControl (C : CorridorControl E a H) where
  element : Fin (n a)
  horizon : V a
  nativeBank : Ω → ℝ → EuclideanSpace ℝ (Fin (N a))
  template : Ω → ℝ → EuclideanSpace ℝ (Fin (N a))
  presence : Ω → ℝ → EuclideanSpace ℝ (Fin (N a))
  presenceDerivative : Ω → ℝ → EuclideanSpace ℝ (Fin (N a))
  heldPresence : Ω → ℝ → EuclideanSpace ℝ (Fin (N a))
  delivery : Ω → ℝ → ℝ
  heldDelivery : Ω → ℝ → ℝ
  eta : ℝ
  tau : ℝ
  bankBound : ℝ
  entrance : ℝ
  eta_nonneg : 0 ≤ eta
  tau_pos : 0 < tau
  verified : ∀ ω ∈ C.enclosure, ∀ t ∈ Icc 0 (H : ℝ), ∀ i,
    nativeBank ω t i = C.reference.path ω t.toNNReal (.inr (.inr (.inl (i,element,horizon))))
  native_ac : ∀ ω ∈ C.enclosure, AbsolutelyContinuousOnInterval (nativeBank ω) 0 H
  template_ac : ∀ ω ∈ C.enclosure, AbsolutelyContinuousOnInterval (template ω) 0 H
  native_equation : ∀ ω ∈ C.enclosure, ∀ᵐ t : ℝ, t ∈ Ioo 0 (H : ℝ) →
    HasDerivAt (nativeBank ω)
      ((eta * (delivery ω t + inner ℝ (presenceDerivative ω t) (nativeBank ω t) -
        inner ℝ (presence ω t) (nativeBank ω t) / tau)) • presence ω t) t
  template_equation : ∀ ω ∈ C.enclosure, ∀ᵐ t : ℝ, t ∈ Ioo 0 (H : ℝ) →
    HasDerivAt (template ω)
      ((eta * (heldDelivery ω t - inner ℝ (heldPresence ω t) (template ω t) / tau)) • heldPresence ω t) t
  template_bound : ∀ ω ∈ C.enclosure, ∀ t ∈ Icc 0 (H : ℝ), ‖template ω t‖ ≤ bankBound
  entrance_bound : ∀ ω ∈ C.enclosure, ‖nativeBank ω 0 - template ω 0‖ ≤ entrance
  defect_integrable : ∀ ω ∈ C.enclosure, IntervalIntegrable
    (fun t ↦ eta * (‖presence ω t‖ * ‖presenceDerivative ω t‖ +
      (‖presence ω t‖ + ‖heldPresence ω t‖) * ‖presence ω t - heldPresence ω t‖ / tau)) volume 0 H
  forcing_integrable : ∀ ω ∈ C.enclosure, IntervalIntegrable
    (fun t ↦ eta * |heldDelivery ω t| * ‖presence ω t - heldPresence ω t‖ +
      eta * |delivery ω t - heldDelivery ω t| * ‖presence ω t‖) volume 0 H

namespace TemplateControl
variable {C : CorridorControl E a H} (T : TemplateControl C)

def error (ω : Ω) : ℝ := templateErrorBudget (T.presence ω) (T.presenceDerivative ω)
  (T.heldPresence ω) (T.delivery ω) (T.heldDelivery ω) T.eta T.tau H T.bankBound T.entrance

theorem deterministic (ω : Ω) (hω : ω ∈ C.enclosure) :
    ∀ t ∈ Icc 0 (H : ℝ), ‖T.nativeBank ω t - T.template ω t‖ ≤ T.error ω :=
  complete_template_error _ _ _ _ _ _ _ T.eta_nonneg T.tau_pos H.coe_nonneg
    (T.native_ac ω hω) (T.template_ac ω hω) (T.native_equation ω hω)
    (T.template_equation ω hω) (T.template_bound ω hω) (T.entrance_bound ω hω)
    (T.defect_integrable ω hω) (T.forcing_integrable ω hω)

theorem native (ω : Ω) (hω : ω ∈ C.enclosure) (h : C.Tube ω)
    (t : ℝ≥0) (ht : t ≤ H) (i : Fin (N a)) :
    |E.observed.path a t ω (.inr (.inr (.inl (i,T.element,T.horizon)))) - T.template ω t i| ≤
      C.error + T.error ω := by
  have hb := T.deterministic ω hω t ⟨t.coe_nonneg, by exact_mod_cast ht⟩
  have hc0 : |T.nativeBank ω t i - T.template ω t i| ≤ ‖T.nativeBank ω t - T.template ω t‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (T.nativeBank ω t - T.template ω t) i
  have hc := hc0.trans hb
  rw [T.verified ω hω t ⟨t.coe_nonneg, by exact_mod_cast ht⟩, Real.toNNReal_coe] at hc
  have hn := h.coordinate t ht (.inr (.inr (.inl (i,T.element,T.horizon))))
  exact (abs_sub_le _ _ _).trans (add_le_add hn hc)

theorem native_tail (ω : Ω) (hω : ω ∈ C.enclosure) (h : C.Tube ω)
    (t : ℝ≥0) (ht : t ≤ H) (i : Fin (N a)) (target tail : ℝ)
    (htail : |T.template ω t i - target| ≤ tail) :
    |E.observed.path a t ω (.inr (.inr (.inl (i,T.element,T.horizon)))) - target| ≤
      C.error + T.error ω + tail :=
  (abs_sub_le _ _ _).trans (add_le_add (T.native ω hω h t ht i) htail)

end TemplateControl

/-- One event for every finite value-witness case and every P11 template
verified there. Full H11 tubes do not require an identity response. -/
theorem native_finite_values [Countable J] {Case : Type*} [Fintype Case]
    (E : Case → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (member : Case → A) (H : ℝ≥0) (C : ∀ k, CorridorControl (E k) (member k) H) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (∑ k, (C k).failure) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, ω ∈ (C k).enclosure ∧ (C k).Tube ω ∧
        (∀ α, (C k).Protected ω α) ∧
        ∀ T : TemplateControl (C k), ∀ t ≤ H, ∀ i,
          |(E k).observed.path (member k) t ω (.inr (.inr (.inl (i,T.element,T.horizon)))) -
            T.template ω t i| ≤ (C k).error + T.error ω := by
  obtain ⟨good, hm, hp, hg⟩ := finite_native_certificate E member H C
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω k
  obtain ⟨he, ht, ha⟩ := hg ω hω k
  exact ⟨he, ht, ha, fun T t hT i ↦ T.native ω he ht t hT i⟩

/-- P11 with a preparation/input bill shared once by all finite cases. -/
theorem native_finite_values_common [Countable J] {Case : Type*} [Fintype Case]
    (E : Case → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    (member : Case → A) (H : ℝ≥0) (C : ∀ k, CorridorControl (E k) (member k) H)
    (cap : Set Ω) (hm : MeasurableSet cap) {ε : ℝ} (hp : 1 - ε ≤ μ.real cap)
    (hcap : ∀ k, cap ⊆ (C k).enclosure) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (ε + ∑ k, ∑ c, CountableScopeRepair.rowPrice ((C k).allowance c)
        ((C k).rowBound c ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k, ω ∈ (C k).enclosure ∧ (C k).Tube ω ∧
        (∀ α, (C k).Protected ω α) ∧
        ∀ T : TemplateControl (C k), ∀ t ≤ H, ∀ i,
          |(E k).observed.path (member k) t ω (.inr (.inr (.inl (i,T.element,T.horizon)))) -
            T.template ω t i| ≤ (C k).error + T.error ω := by
  obtain ⟨good, hgm, hgc, hmass, hg⟩ := finite_native_common E member H C cap hm hp hcap
  refine ⟨good, hgm, hgc, hmass, ?_⟩
  intro ω hω k
  obtain ⟨he, ht, ha⟩ := hg ω hω k
  exact ⟨he, ht, ha, fun T t hT i ↦ T.native ω he ht t hT i⟩

/-- 13.18.18, VH5.8/P11, L567. P: finite families of supplied complete
native histories on the original countable-source ground, verified complete
continuing references, and the finite identity-bank template equations when
P11 is used. H: all coefficient, preparation/input enclosure, initial,
input/focus discrepancy and exit-clearance bounds in CorridorControl;
TemplateControl retains complete presence, its derivative, all ramps and
delivery differences. No desired event, tube or record is supplied. C: the
finite-case native event and its complete union bill (shared enclosure once), full H11 errors for
arbitrary response maps (hence P5's stated H11 alternative), P11's computed
integral defect/forcing error plus native error, and separately added tails.
All coordinate signs, two-coordinate contrasts, linear and local Lipschitz
reads, complete drift signs, awareness/exclusion/holding/time brackets,
paired-world errors, and both native-clock hit/deferral/absence margins are
included below. Native clock transfers retain all rivals and carried release.
Complete-pool Lipschitz transfer and conditional preparation multiplication
are included; no independence or infinite noisy conclusion is asserted.
Full P/H/C: Chapters/CountableContinuationRepair/L567.md. No supplied steps. -/
@[clause "13.18" 18]
theorem result_13_18_18_L567 :
    (type_of% (@native_finite_values_common)) ∧
    (type_of% (@native_finite_values)) ∧
    (type_of% (@TemplateControl.deterministic)) ∧
    (type_of% (@TemplateControl.native_tail)) ∧
    (type_of% (@CorridorControl.Tube.sign)) ∧
    (type_of% (@CorridorControl.Tube.contrast)) ∧
    (type_of% (@CorridorControl.Tube.linear)) ∧
    (type_of% (@CorridorControl.Tube.read)) ∧
    (type_of% (@CorridorControl.Tube.drift_sign)) ∧
    (type_of% (@paired_error)) ∧
    (type_of% (@CorridorControl.Tube.native_mark)) ∧
    (type_of% (@CorridorControl.Tube.native_defers)) ∧
    (type_of% (@CorridorControl.Tube.native_absent)) ∧
    (type_of% (@normalizedTarget_lipschitz)) ∧
    (type_of% (@prefix_probability)) :=
  ⟨@native_finite_values_common, @native_finite_values, @TemplateControl.deterministic, @TemplateControl.native_tail,
    @CorridorControl.Tube.sign, @CorridorControl.Tube.contrast, @CorridorControl.Tube.linear,
    @CorridorControl.Tube.read, @CorridorControl.Tube.drift_sign, @paired_error,
    @CorridorControl.Tube.native_mark, @CorridorControl.Tube.native_defers,
    @CorridorControl.Tube.native_absent, @normalizedTarget_lipschitz, @prefix_probability⟩

end
end MindFormal.CountableContinuationRepair
