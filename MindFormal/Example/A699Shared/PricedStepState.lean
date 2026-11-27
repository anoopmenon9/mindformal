import MindFormal.Example.A699Shared.PricedStepBank
import MindFormal.Example.AstraCarried.SeedReference
import MindFormal.Tools.A699Shared.EndpointTail
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried CoholdingCertificate
open scoped BigOperators NNReal
variable {J : Type*} [Fintype J] {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem calendarState_seed_distance (P : Parameters) (x : ℝ → Fin N → ℝ)
    (W : ℝ → RelationBank N) (Z : RelationBank N) (a : Fin N → ℝ)
    {t B : ℝ} (hB : 0 ≤ B) (hW : ‖W t - Z‖ ≤ B) (hx : ‖x t - a‖ ≤ B) :
    ‖calendarState P x W t-seedState Z a (calendarTrace P x t)‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro c
  rcases c with ij | (i | (iba | il))
  · exact (norm_le_pi_norm (W t-Z) ij).trans hW
  · simpa [calendarState,seedState] using (norm_le_pi_norm (x t-a) i).trans hx
  · simpa [calendarState,seedState] using hB
  · simpa [calendarState,seedState] using hB

/-- Activity-only acquisition of any endpoint plateau of a primitive
finite display. The complete ideal bank must solve full II, and the
constructed continuous bank pays both ramp and trace defects. All
original activity, relation and value innovations remain positive.
This extends blank-ended acquisition to the below/above-awareness
entrances needed by native help, harm, and time-zero records. -/
theorem acquire_step_state_priced (P : Parameters) (hrate : P.rate = 1)
    (cut : J → ℝ) (jump : J → Fin N → ℝ) (hcuts : ∀ j, 0 ≤ cut j)
    {T X K δ gap : ℝ} (hT : 0 < T) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hguard : X + δ / 2 < 3) (hgap : 0 < gap)
    (hstep : ∀ t ∈ Icc 0 T, ∀ i, Page.stepSignal cut jump t i ∈ Icc 0 X)
    (hcut : ∀ j, cut j < T → cut j + gap ≤ T)
    (Z : ℝ → RelationBank N) (hZ : Continuous Z) (hZ0 : Z 0 = 0)
    (hZB : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ K)
    (hZI : IntervalIntegrable (fun t ↦ calendarRelation (P.withGain 1 (by norm_num))
      (Page.stepSignal cut jump) (Page.stepSignal cut jump) (fun _ ↦ 0) t (Z t)) volume 0 T)
    (hZe : ∀ t ∈ Icc 0 T, Z t = ∫ s in (0 : ℝ)..t,
      calendarRelation (P.withGain 1 (by norm_num))
        (Page.stepSignal cut jump) (Page.stepSignal cut jump) (fun _ ↦ 0) s (Z s))
    (m : ℚ) (hm : 0 < m)
    (hbank : (m : ℝ) * (calendarDefect (N := N) (P.withGain 1 (by norm_num)) X K
      (N * Page.jumpVariation cut jump T)
      (N * (Page.jumpVariation cut jump T + Page.jumpVariation cut jump T)) *
      Real.exp (calendarRelationL N (P.withGain 1 (by norm_num)) X X * T)) ≤ δ / 2)
    (hend : ((m : ℝ) / gap) * (∑ j, ‖jump j‖) ≤ δ / 2)
    (C : Calendar N) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hcH : T / (m : ℝ) ≤ H)
    (hC : ∀ t ∈ Icc 0 (T / m), C.input t = 0) :
    ∃ r : Fin N → ℝ, (∀ i, r i ∈ Icc 0 X) ∧
      r = calendarTrace (P.withGain m hm)
        (smoothCalendar 1 (fun j ↦ cut j/(m : ℝ)) jump) (T/(m : ℝ)) ∧
      PricedEntrance C (by omega) (P.withGain m hm) he G hG
        ⟨T/m,div_nonneg hT.le (by exact_mod_cast hm.le)⟩ H
        (seedState (Z T) (Page.stepSignal cut jump T) r) δ := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let Q := P.withGain m hm
  let c : ℝ≥0 := ⟨T/(m : ℝ),(div_pos hT hmR).le⟩
  let cuts := fun j ↦ cut j/(m : ℝ)
  let x := smoothCalendar 1 cuts jump
  have hcuts' (j : J) : 0 ≤ cuts j := div_nonneg (hcuts j) hmR.le
  obtain ⟨W,hW,hW0,hWe,hWB⟩ := smooth_bank_from_step P hrate m hm hT.le hX hK
    cut jump hcuts hstep Z hZ hZ0 hZB hZI hZe
  have hx (i : Fin N) := smoothCalendar_lipschitz (by norm_num : (0 : ℝ) ≤ 1) cuts jump i
  have hxc : Continuous x := continuous_pi fun i ↦ (hx i).continuous
  have hxB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) c) (i : Fin N) : x t i ∈ Icc 0 X := by
    apply smoothCalendar_bounds (by norm_num) hX cuts jump hcuts' _ ht i
    intro s hs j
    rw [stepSignal_rescale hmR]
    exact hstep _ ⟨mul_nonneg hmR.le hs.1,by
      simpa only [mul_comm] using (le_div_iff₀ hmR).mp hs.2⟩ j
  let A := calendarPreparation C Q he G hG c 0 hC hx hW
    (smoothCalendar_zero 1 cuts jump hcuts') hW0 hX hxB
    (fun _ ↦ le_rfl) (by positivity : 0 < δ/2) hguard hWe
  let r := calendarTrace Q x c
  have hr (i : Fin N) : r i ∈ Icc 0 X :=
    calendarTrace_bounds Q hxc hX ⟨c.coe_nonneg,le_rfl⟩ hxB i
  refine ⟨r,hr,rfl,?_⟩
  apply priced_entrance_certificate C (by omega) Q he G hG c H
    (show 0 < c from div_pos hT hmR) (show c ≤ H from hcH) A
  have hb : ‖x c-Page.stepSignal cut jump T‖ ≤ δ/2 :=
    (smoothCalendar_plateau_tail hmR cut jump hcut).trans
      ((mul_le_mul_of_nonneg_left (exp_neg_gap_div_le hmR hgap) (by positivity)).trans
        (by simpa only [mul_comm] using hend))
  have hd := calendarState_seed_distance Q x W (Z T) (Page.stepSignal cut jump T)
    (by positivity : 0 ≤ δ/2) (hWB.trans hbank) hb
  change ‖calendarState Q x W c-seedState (Z T) (Page.stepSignal cut jump T) r‖ ≤ δ/2 at hd
  change δ/2+‖calendarState Q x W c-seedState (Z T) (Page.stepSignal cut jump T) r‖ ≤ δ
  linarith

end
end MindFormal.A699Shared
