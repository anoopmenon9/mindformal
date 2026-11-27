import MindFormal.Example.AstraCarried.SmoothBank
import MindFormal.Example.AstraCarried.BlankState
import MindFormal.Example.AstraCarried.CalendarPreparation
import MindFormal.Example.AstraCarried.Entrance
import MindFormal.Tools.AstraCarried.BlankTail

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory CoholdingCertificate
open scoped BigOperators NNReal
variable {J : Type*} [Fintype J] {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The carried trace of the smoothed primitive display is fixed before
choosing a later probe or a Brownian ground. -/
def Display.preparedTrace (D : Display J N) (P : Parameters) (m : ℚ) (hm : 0 < m)
    (T : ℝ) : Fin N → ℝ :=
  calendarTrace (P.withGain m hm)
    (smoothCalendar 1 (fun j ↦ D.cut j / (m : ℝ)) D.jump) (T / (m : ℝ))

set_option maxHeartbeats 600000 in
-- The composed preparation constructor elaborates the full finite-source certificate.
/-- A continuous acquisition from zero with all trace tails and the final
blank paid. The ideal step bank must satisfy its complete II equation;
the following consumer constructs it from the primitive display. -/
theorem acquire_step_bank (P : Parameters) (hrate : P.rate = 1)
    (D : Display J N) {T X K δ : ℝ} (hT : 0 < T) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hguard : X + δ / 2 < 3)
    (hlevels : ∀ i, (∑ j, D.level j i) ≤ X)
    (hcut : ∀ j, D.cut j + 1 ≤ T)
    (Z : ℝ → RelationBank N) (hZ : Continuous Z) (hZ0 : Z 0 = 0)
    (hZB : ∀ t ∈ Icc 0 T, ‖Z t‖ ≤ K)
    (hZI : IntervalIntegrable (fun t ↦ calendarRelation (P.withGain 1 (by norm_num))
      (Page.stepSignal D.cut D.jump) (Page.stepSignal D.cut D.jump) (fun _ ↦ 0) t (Z t))
        volume 0 T)
    (hZe : ∀ t ∈ Icc 0 T, Z t = ∫ s in (0 : ℝ)..t,
      calendarRelation (P.withGain 1 (by norm_num))
        (Page.stepSignal D.cut D.jump) (Page.stepSignal D.cut D.jump) (fun _ ↦ 0) s (Z s))
    (m : ℚ) (hm : 0 < m)
    (hbank : (m : ℝ) *
      (calendarDefect (N := N) (P.withGain 1 (by norm_num)) X K
        (N * Page.jumpVariation D.cut D.jump T)
        (N * (Page.jumpVariation D.cut D.jump T + Page.jumpVariation D.cut D.jump T)) *
        Real.exp (calendarRelationL N (P.withGain 1 (by norm_num)) X X * T)) ≤ δ / 2)
    (hblank : (m : ℝ) * (∑ j, ‖D.jump j‖) ≤ δ / 2)
    (C : Calendar N) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (hcH : T / (m : ℝ) ≤ H)
    (hC : ∀ t ∈ Icc 0 (T / m), C.input t = 0) :
    ∃ r : Fin N → ℝ, (∀ i, r i ∈ Icc 0 X) ∧
      r = D.preparedTrace P m hm T ∧
      0 < G.μ.real (entrance (C.experiment (by omega) (P.withGain m hm) e he G hG H)
        ⟨T / m, div_nonneg hT.le (by exact_mod_cast hm.le)⟩ (blankState (Z T) r) δ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  let Q := P.withGain m hm
  let c : ℝ≥0 := ⟨T / (m : ℝ), (div_pos hT hmR).le⟩
  let cuts := fun j ↦ D.cut j / (m : ℝ)
  let x := smoothCalendar 1 cuts D.jump
  have hcuts (j : J × Bool) : 0 ≤ cuts j := div_nonneg (D.cuts_nonnegative j) hmR.le
  have hstep (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin N) :
      Page.stepSignal D.cut D.jump t i ∈ Icc 0 X := by
    rw [← D.signal_steps]
    exact D.signal_bounds hlevels t i
  obtain ⟨W, hW, hW0, hWe, hWB⟩ := smooth_bank_from_step P hrate m hm hT.le hX hK
    D.cut D.jump D.cuts_nonnegative hstep Z hZ hZ0 hZB hZI hZe
  have hx (i : Fin N) := smoothCalendar_lipschitz (by norm_num : (0 : ℝ) ≤ 1) cuts D.jump i
  have hxc : Continuous x := continuous_pi fun i ↦ (hx i).continuous
  have hxB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) c) (i : Fin N) : x t i ∈ Icc 0 X := by
    apply smoothCalendar_bounds (by norm_num) hX cuts D.jump hcuts _ ht i
    intro s hs j
    rw [stepSignal_rescale hmR]
    exact hstep _ ⟨mul_nonneg hmR.le hs.1, by
      simpa only [mul_comm] using (le_div_iff₀ hmR).mp hs.2⟩ j
  let A := calendarPreparation C Q he G hG c 0 hC hx hW
    (smoothCalendar_zero 1 cuts D.jump hcuts) hW0 hX hxB
    (by intro i; exact le_rfl) (by positivity : 0 < δ / 2) hguard hWe
  let r := calendarTrace Q x c
  have hr (i : Fin N) : r i ∈ Icc 0 X :=
    calendarTrace_bounds Q hxc hX ⟨c.coe_nonneg, le_rfl⟩ hxB i
  refine ⟨r, hr, rfl, ?_⟩
  apply priced_nearby_entrance C (by omega) Q he G hG c H
    (show 0 < c from div_pos hT hmR) (show c ≤ H from hcH) A
  have hb : ‖x c‖ ≤ δ / 2 := by
    have hh := smoothCalendar_blank_tail hmR (by norm_num : (0 : ℝ) ≤ 1)
      D.cut D.jump hcut D.total_jump_zero
    exact hh.trans ((mul_le_mul_of_nonneg_left (exp_neg_inv_le hmR) (by positivity)).trans
      (by simpa only [mul_comm] using hblank))
  have hd := calendarState_blank_distance Q x W (Z T) (by positivity : 0 ≤ δ / 2)
    (hWB.trans hbank) hb
  change ‖calendarState Q x W c - blankState (Z T) r‖ ≤ δ / 2 at hd
  change δ / 2 + ‖calendarState Q x W c - blankState (Z T) r‖ ≤ δ
  linarith

end
end MindFormal.AstraCarried
