import MindFormal.Run.LearningCorridor
import MindFormal.Run.OwnLoading
import MindFormal.Run.SupportHistory
set_option linter.style.header false

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PG1.20's full-state error, with the reflection factor two. -/
def completeError (H L δ b A : ℝ) : ℝ := 2 * (δ + b + A) * Real.exp (2 * L * H)

/-- The deterministic prefix comparison closes using the own-loading allowance
only while the physical state is within the envelope. All state coordinates,
both writers and the actual free focus remain in the comparison. -/
theorem complete_state_path (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (R : LearningReference E.mind.drift H) (ω : Ω)
    (B : Set (MindState (Fin N) n T Λ)) (U : Set (Fin N → ℝ))
    (L δ b A r : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hb : 0 < b) (hA : 0 ≤ A)
    (hroom : completeError H L δ b A < r)
    (hbox : ∀ t, ∀ s, PhysicalMindState s → ‖s - R.path t‖ ≤ r → s ∈ B)
    (hlip : ∀ u ∈ U, ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0, 1} : Set ℝ)) →
      ∀ s ∈ B, PhysicalMindState s → ∀ s' ∈ B, PhysicalMindState s' →
        ‖assembledDrift E.mind.drift u q s - assembledDrift E.mind.drift u q s'‖ ≤ L * ‖s-s'‖)
    (hstart : ‖(E.start.state ω).val - R.start.val‖ ≤ δ)
    (m : ℝ → ℝ) (hm : IntervalIntegrable m volume 0 H)
    (hm0 : ∀ t ∈ Icc (0 : ℝ) H, 0 ≤ m t) (hbudget : (∫ t in (0 : ℝ)..H, m t) ≤ A)
    (hinput : ∀ t ∈ Icc (0 : ℝ) H, (E.supportHistory ω).input t ∈ U)
    (hmismatch : ∀ t ∈ Icc (0 : ℝ) H, ∀ s ∈ B,
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        assembledDrift E.mind.drift (R.input t) (R.mode t) s‖ ≤ m t)
    (hnoise : ∀ t : ℝ≥0, t ≤ H →
      (∀ s : ℝ≥0, s ≤ t → (E.supportHistory ω).state s ∈ B) →
      ∀ s : ℝ≥0, s ≤ t → ∀ c, |(E.supportHistory ω).driver s c| < b) :
    ∀ t ∈ Icc (0 : ℝ) H,
      ‖(E.supportHistory ω).state t - R.path.IccExtend H.coe_nonneg t‖ ≤ completeError H L δ b A ∧
      (E.supportHistory ω).state t ∈ B := by
  let G := E.supportHistory ω
  let D := G.toFinite H
  let x := D.response D.coupledHistory
  let f := fun t ↦ assembledDrift D.data (D.coupledInput t) (D.coupledMode t)
    (x.IccExtend H.coe_nonneg t)
  let g := learningForcing E.mind.drift H.coe_nonneg R.input R.mode R.path
  obtain ⟨hx0, hxphys, hf, hx⟩ := physical_response_spec D D.coupledHistory
  change IntervalIntegrable f volume 0 H at hf
  change reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = x at hx
  have hs (t : HorizonTime H) : G.state t = x t := by
    rw [physicalGlobal_state_eq G H t t.property]
    exact Set.IccExtend_val H.coe_nonneg x t
  have hu (t : HorizonTime H) : G.input t = D.coupledInput t :=
    physicalGlobal_input_eq G H t t.property
  have hq (t : HorizonTime H) : G.pulse t = D.coupledMode t :=
    funext (physicalGlobal_pulse_eq G H t t.property)
  have hE : δ ≤ completeError H L δ b A := by
    have he := Real.one_le_exp (show 0 ≤ 2 * L * (H : ℝ) by positivity)
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * (δ+b+A) by positivity)
    unfold completeError; nlinarith
  have hr : 0 < r := lt_of_le_of_lt (hδ.trans hE) hroom
  have href (t : HorizonTime H) : R.path t ∈ B :=
    hbox t _ (R.physical t) (by simpa using hr.le)
  have hprefix (t : HorizonTime H) : (∫ u in (0 : ℝ)..(t : ℝ), m u) ≤ A := by
    apply le_trans ?_ hbudget
    apply intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2 _ hm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hm0 u ⟨hu.1.le, hu.2⟩
  have hdr : ∀ t, (∀ s, s ≤ t → ‖x s-R.path s‖ ≤ r) →
      ∀ s, s ≤ t → ‖D.driver s - (0 : C(HorizonTime H, MindState (Fin N) n T Λ)) s‖ ≤ b := by
    intro t ht s hst
    have hn := hnoise (⟨t, t.property.1⟩ : ℝ≥0) (by exact_mod_cast t.property.2)
      (by
        intro v hv
        let v' : HorizonTime H := ⟨v, v.coe_nonneg, by exact_mod_cast hv.trans t.property.2⟩
        rw [hs v']
        exact hbox v' _ (hxphys v') (ht v' hv))
      (⟨s, s.property.1⟩ : ℝ≥0) hst
    rw [ContinuousMap.zero_apply, sub_zero]
    apply (pi_norm_le_iff_of_nonneg hb.le).mpr
    intro c
    exact (hn c).le
  have hloc (t : HorizonTime H) (ht : ‖x t - R.path t‖ ≤ r) :
      ‖f t - g t‖ ≤ L * ‖x t-R.path t‖ + m t := by
    have hxB := hbox t _ (hxphys t) ht
    have hh := hlip (G.input t) (hinput t t.property) (G.pulse t)
      (by rw [hq]; exact historyPulse_binary _ _ _) _ hxB (hxphys t) _ (href t) (R.physical t)
    have hm' := hmismatch t t.property _ (href t)
    have hn := norm_sub_le_norm_sub_add_norm_sub
      (assembledDrift E.mind.drift (G.input t) (G.pulse t) (x t))
      (assembledDrift E.mind.drift (G.input t) (G.pulse t) (R.path t))
      (assembledDrift E.mind.drift (R.input t) (R.mode t) (R.path t))
    dsimp only [f, g, learningForcing]
    rw [show x.IccExtend H.coe_nonneg t = x t from Set.IccExtend_val H.coe_nonneg x t,
      show R.path.IccExtend H.coe_nonneg t = R.path t from
        Set.IccExtend_val H.coe_nonneg R.path t, ← hu, ← hq]
    exact hn.trans (add_le_add hh hm')
  have hz : ‖x ⟨0, le_rfl, H.coe_nonneg⟩ - R.path ⟨0, le_rfl, H.coe_nonneg⟩‖ < r := by
    rw [hx0, learningReference_initial]
    exact hstart.trans_lt (hE.trans_lt hroom)
  have hc := reflectedForcing_corridor_closed H.coe_nonneg mindFloor f g hf R.integrable
    D.start.val R.start.val D.driver 0 x R.path hx R.equation hδ hb.le hL hA
    hstart hdr m hm hprefix hloc hz hroom
  intro t ht
  let t' : HorizonTime H := ⟨t, ht⟩
  rw [hs t', show R.path.IccExtend H.coe_nonneg t = R.path t' from
    Set.IccExtend_val H.coe_nonneg R.path t']
  exact ⟨(hc t').1, hbox t' _ (hxphys t') (hc t').2.le⟩

end
end MindFormal.Page
