import MindFormal.Example.A617PaperConsumers.BankPrefix
import MindFormal.Run.OwnCorridor
set_option linter.style.header false

/-! PG1.8 and the strict prefix relation cap, on the existing own-noise run. -/
namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page Filter Topology
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    (noise : ℝ) (hnoise_pos : 0 < noise) (B : EquationGround Ω Coord) (hB :
        CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (ω : Ω)

local notation "E" => experimentWorld noise hnoise_pos B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld noise hnoise_pos B hB H W) ω

/-- PG1.8's comparison dose retains the actual gain of the original run.
The display and its exact D4 filter are the only comparison quantities. -/
def roleDose {K : Type*} [Fintype K] (cut : K → ℝ)
    (inputJump targetJump : K → Fin 32 → ℝ) (i j : Fin 32) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, actualGain G s *
    expConv traceRate 0 (fun r ↦ stepSignal cut targetJump r j) s *
      ((1 - β) * stepSignal cut inputJump s i + β * stepSignal cut targetJump s i)

/-- The actual gain's bounds cover every value path, with both value elements
and their unequal rates still in the residual. No value-row excursion is needed. -/
theorem role_gain_bounds (t : ℝ) : m ≤ actualGain G t ∧ actualGain G t < 2 * m := by
  have hh := gain_bounds m_pos ε_pos.le
    (fun a b ↦ |assembledResidual (G).data ((G).input t) ((G).state t) a b|)
  refine ⟨hh.1, hh.2.trans_lt ?_⟩
  norm_num [m, ε]

/-- The moving-gain dose is integrable from the original gain measurability,
the computed finite display and the continuity of its D4 filter. -/
theorem role_dose_integrable {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin 32 → ℝ)
    (i j : Fin 32) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ actualGain G s *
      expConv traceRate 0 (fun r ↦ stepSignal cut targetJump r j) s *
        ((1 - β) * stepSignal cut inputJump s i + β * stepSignal cut targetJump s i))
      volume 0 t := by
  have hg : IntervalIntegrable (actualGain G) volume 0 t := by
    simpa only [mul_one] using
      A595Carried.actual_gain_integrable (E).own ω (fun _ ↦ 1) continuous_const ht
  have hr := (expConv_integral (ν := traceRate) (x₀ := 0) ht
    (stepSignal_integrable cut targetJump j 0 t)).1.continuousOn
  have hgr := hg.mul_continuousOn hr
  have hu := stepSignal_mul_integrable cut inputJump i hgr
  have hx := stepSignal_mul_integrable cut targetJump i hgr
  convert (hu.const_mul (1 - β)).add (hx.const_mul β) using 1
  ext s
  ring

/-- The comparison targets and their D4 filters lie in the primitive cap.
The target identity is the finite display's specification, never a path estimate. -/
theorem role_reference_bounds {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin 32 → ℝ) {t X : ℝ}
    (hX : 1 - g ≤ X)
    (hu : ∀ s ∈ Icc 0 t, 0 ≤ stepSignal cut inputJump s)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget (1 : ℝ) g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i) :
    ∀ s ∈ Icc 0 t, ∀ i,
      (0 ≤ stepSignal cut targetJump s i ∧ stepSignal cut targetJump s i ≤ X) ∧
      (0 ≤ expConv traceRate 0 (fun r ↦ stepSignal cut targetJump r i) s ∧
        expConv traceRate 0 (fun r ↦ stepSignal cut targetJump r i) s ≤ X) := by
  have hX0 : 0 ≤ X := by linarith [(by norm_num : g < 1)]
  have hs : ∀ s ∈ Icc 0 t, ∀ i,
      0 ≤ stepSignal cut targetJump s i ∧ stepSignal cut targetJump s i ≤ X := by
    intro s hs i
    rw [ ← hmodel s hs i]
    have hh := normalizedTarget_bounds (1 : ℝ) g (stepSignal cut inputJump s)
      i (by norm_num : (0 : ℝ) < 1) (by norm_num : 0 < g) (by norm_num : g < 1) (hu s hs)
    exact ⟨hh.1, hh.2.le.trans hX⟩
  intro s hst i
  have hh := expConv_bounds (by norm_num : 0 < traceRate) hst.1 (show (0 : ℝ) ≤ 0 from le_rfl)
    (stepSignal_integrable cut targetJump i 0 s)
    (fun r hr ↦ (hs r ⟨hr.1, hr.2.trans hst.2⟩ i).1)
    (fun r hr ↦ (hs r ⟨hr.1, hr.2.trans hst.2⟩ i).2)
  rw [max_eq_right hX0] at hh
  exact ⟨hs s hst i, hh⟩

/-- PG1.7: the full actual-gain comparison dose is nonnegative and at most
the printed dose cap. It is not a constant-gain comparison or an assumed mean. -/
theorem role_dose_bounds {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin 32 → ℝ) {t U X : ℝ}
    (ht : 0 ≤ t) (hX : 1 - g ≤ X)
    (hu : ∀ s ∈ Icc 0 t, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget (1 : ℝ) g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i) (i j : Fin 32) :
    0 ≤ roleDose noise hnoise_pos B hB H W ω cut inputJump targetJump i j t ∧
      roleDose noise hnoise_pos B hB H W ω cut inputJump targetJump i j t ≤ roleDoseBound U X t :=
          by
  have href := role_reference_bounds cut inputJump targetJump hX
    (fun s hs i ↦ (hu s hs i).1) hmodel
  have hX0 : 0 ≤ X := by linarith [(by norm_num : g < 1)]
  have hb := (by norm_num : 0 < β).le
  have hb1 : 0 ≤ 1 - β := by linarith [(by norm_num : β < 1)]
  constructor
  · apply intervalIntegral.integral_nonneg ht
    intro s hs
    have hm := m_pos.trans_le (role_gain_bounds noise hnoise_pos B hB H W ω s).1
    exact mul_nonneg (mul_nonneg hm.le (href s hs j).2.1)
      (add_nonneg (mul_nonneg hb1 (hu s hs i).1) (mul_nonneg hb (href s hs i).1.1))
  · have hi := intervalIntegral.integral_mono_on ht
      (role_dose_integrable noise hnoise_pos B hB H W ω cut inputJump targetJump i j ht)
      (intervalIntegrable_const (c := 2 * m * X * ((1 - β) * U + β * X)))
      (fun s hs ↦ by
        have hm := (role_gain_bounds noise hnoise_pos B hB H W ω s).2.le
        have hmi := m_pos.le
        rcases (href s hs j).2 with ⟨hr0, hrX⟩
        rcases (href s hs i).1 with ⟨hx0, hxX⟩
        rcases hu s hs i with ⟨hu0, huU⟩
        gcongr)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
    exact hi.trans_eq (by unfold roleDoseBound; ring)

/-- PG1.8 on a provisional prefix: the full writer differs from its actual-gain
display dose by the entry's Δ_W. All discrepancies are proved from the finite
display; only the cap used by the later continuity induction is provisional. -/
theorem role_link_enclosure_prefix {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin 32 → ℝ) (hc : ∀ k, 0 ≤ cut k)
    {t U X Kw bx bw : ℝ}
    (ht : 0 ≤ t) (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - g + 2 * bx ≤ X)
    (hu : ∀ s ∈ Icc 0 t, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget (1 : ℝ) g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ i,
      |(G).input s i - stepSignal cut inputJump s i| ≤ ε)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hWnoise : ∀ i j, |(G).driver t.toNNReal (.inl (i, j))| ≤ bw)
    (hcap : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw)
    (i j : Fin 32) :
    |mindRelation ((G).state t) i j -
      roleDose noise hnoise_pos B hB H W ω cut inputJump targetJump i j t| ≤
      roleLinkError U X Kw (jumpVariation cut targetJump t) bx bw t := by
  let rbar := expConv traceRate 0 (fun s ↦ stepSignal cut targetJump s j)
  let dose := fun s ↦ actualGain G s * rbar s *
    ((1 - β) * stepSignal cut inputJump s i + β * stepSignal cut targetJump s i)
  let dx := roleActivityError X Kw (jumpVariation cut targetJump t) bx t
  let C := (1 - β) * U + β * X
  let A := β * X
  let F := 4 * (1 - β) * X * ε + roleLoss X * Kw
  let bill := fun s ↦ 2 * m * (C * |mindTrace ((G).state s) j () - rbar s| +
    A * |mindActivity ((G).state s) i - stepSignal cut targetJump s i| + F)
  have hX0 : 0 ≤ X := by linarith [(by norm_num : g < 1)]
  have hb := (by norm_num : 0 < β).le
  have hb1 : 0 ≤ 1 - β := by linarith [(by norm_num : β < 1)]
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hb1 hU) (mul_nonneg hb hX0)
  have hA : 0 ≤ A := mul_nonneg hb hX0
  have hcaps := role_activity_trace_caps noise hnoise_pos B hB H W ω hbx hX hnoise
  have href := role_reference_bounds cut inputJump targetJump (X := X) (by linarith)
    (fun s hs k ↦ (hu s hs k).1) hmodel
  have hdis (k : Fin 32) := role_integrated_discrepancies noise hnoise_pos B hB H W ω cut
      inputJump targetJump hc
    ht hbx hKw hX (fun s hs k ↦ (hu s hs k).1) hmodel hreturn hnoise hcap k
  have hdose : IntervalIntegrable dose volume 0 t :=
    role_dose_integrable noise hnoise_pos B hB H W ω cut inputJump targetJump i j ht
  have hdrift := physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) le_rfl ht
  have hri : IntervalIntegrable (fun s ↦ |mindTrace ((G).state s) j () - rbar s|) volume 0 t :=
    ((((continuous_apply _).comp (G).state.continuous).intervalIntegrable _ _).sub
      (expConv_integral (ν := traceRate) (x₀ := 0) ht
        (stepSignal_integrable cut targetJump j 0 t)).1.continuousOn.intervalIntegrable).abs
  have hxi : IntervalIntegrable
      (fun s ↦ |mindActivity ((G).state s) i - stepSignal cut targetJump s i|) volume 0 t :=
    ((((continuous_apply _).comp (G).state.continuous).intervalIntegrable _ _).sub
      (stepSignal_integrable cut targetJump i 0 t)).abs
  have hbill : IntervalIntegrable bill volume 0 t :=
    (((hri.const_mul C).add (hxi.const_mul A)).add intervalIntegrable_const).const_mul (2 * m)
  have hpoint : ∀ᵐ s ∂volume, s ∈ Icc 0 t →
      |assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j)) - dose s| ≤
        bill s := by
    filter_upwards [hreturn] with s hs hst
    have hgain := role_gain_bounds noise hnoise_pos B hB H W ω s
    have hm : |actualGain G s| ≤ 2 * m := by
      rw [abs_of_pos (m_pos.trans_le hgain.1)]
      exact hgain.2.le
    have hxabs (k : Fin 32) : |mindActivity ((G).state s) k| ≤ X := by
      rw [abs_of_nonneg (hcaps s hst k).1.1]
      exact (hcaps s hst k).1.2
    have hrabs : |mindTrace ((G).state s) j ()| ≤ X := by
      rw [abs_of_nonneg (hcaps s hst j).2.1]
      exact (hcaps s hst j).2.2
    have hXabs : |stepSignal cut targetJump s i| ≤ X := by
      rw [abs_of_nonneg (href s hst i).1.1]
      exact (href s hst i).1.2
    have huabs : |stepSignal cut inputJump s i| ≤ U := by
      rw [abs_of_nonneg (hu s hst i).1]
      exact (hu s hst i).2
    have he : |drive ε ((G).input s i) ((G).pulse s i)
        (mindValue ((G).state s) i) - stepSignal cut inputJump s i| ≤ 4 * ε := by
      have hd := drive_bounds ε_pos.le ((G).input_nonneg s i) ((G).pulse_mem s i)
        (mindValue ((G).state s) i)
      have hdiff : |drive ε ((G).input s i) ((G).pulse s i)
          (mindValue ((G).state s) i) - (G).input s i| ≤ 3 * ε :=
        abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
      exact (abs_sub_le _ ((G).input s i) _).trans (by linarith [hs hst i])
    have hp := prediction_bound ((G).state s) hxabs (hcap s hst) i
    have hh := PageFamily.role_writer_error (N := 32) (rbar := rbar s) hb (by norm_num : β < 1).le
        m_pos.le hX0 hm
      hrabs (hxabs i) hXabs huabs he hp (hcap s hst i j)
    have hβ := (physical_constants noise hnoise_pos B hB H W ω).2.2.2.2
    have hp : (G).data.presence = fun r ↦ r () := by
      change (canonicalPresenceData (mind noise).drift).presence = _
      funext r
      simp [canonicalPresenceData, mind, base, RationalMind.toInstance, EquationInstance.drift]
    have hd : (G).data.drive = drive ε := rfl
    simp only [assembledDrift, Sum.elim_inl, hβ, hp, hd]
    change |((1 - β) * mindTrace ((G).state s) j () *
        (drive ε ((G).input s i) ((G).pulse s i) (mindValue ((G).state s) i) -
          ∑ k, mindRelation ((G).state s) i k * mindActivity ((G).state s) k) +
        β * mindActivity ((G).state s) i *
          (mindTrace ((G).state s) j () - mindRelation ((G).state s) i j)) *
        actualGain G s - actualGain G s * rbar s *
          ((1 - β) * stepSignal cut inputJump s i + β * stepSignal cut targetJump s i)| ≤ bill s
    exact hh.trans_eq (by dsimp [bill, C, A, F, roleLoss]; ring)
  have hint : (∫ s in (0 : ℝ)..t,
      |assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j)) - dose s|) ≤
      ∫ s in (0 : ℝ)..t, bill s := by
    apply intervalIntegral.integral_mono_ae_restrict ht (hdrift.sub hdose).abs hbill
    filter_upwards [ae_restrict_of_ae hpoint, ae_restrict_mem measurableSet_Icc] with s hs hst
    exact hs hst
  have hbillval : (∫ s in (0 : ℝ)..t, bill s) ≤ 2 * m * ((C + A) * dx + F * t) := by
    dsimp only [bill]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hri.const_mul C).add (hxi.const_mul A))
        intervalIntegrable_const,
      intervalIntegral.integral_add (hri.const_mul C) (hxi.const_mul A),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    have hrr := mul_le_mul_of_nonneg_left (hdis j).2 hC
    have hxx := mul_le_mul_of_nonneg_left (hdis i).1 hA
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) m_pos.le)
    change C * (∫ s in (0 : ℝ)..t, |mindTrace ((G).state s) j () - rbar s|) +
      A * (∫ s in (0 : ℝ)..t, |mindActivity ((G).state s) i - stepSignal cut targetJump s i|) + t
          * F ≤ _
    dsimp only [dx] at *
    nlinarith
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hweq := physicalGlobal_increment G (.inl (i, j)) rfl le_rfl ht
  simp only [Real.toNNReal_zero] at hweq
  change mindRelation ((G).state t) i j - mindRelation ((G).state 0) i j =
    (∫ s in (0 : ℝ)..t,
      assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j))) +
        ((G).driver t.toNNReal (.inl (i, j)) - (G).driver 0 (.inl (i, j))) at hweq
  rw [hstart, (G).driver_zero] at hweq
  simp only [mindRelation, Pi.zero_apply, sub_zero] at hweq
  have heq : mindRelation ((G).state t) i j -
      roleDose noise hnoise_pos B hB H W ω cut inputJump targetJump i j t =
      (∫ s in (0 : ℝ)..t,
        assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j)) - dose s) +
        (G).driver t.toNNReal (.inl (i, j)) := by
    rw [intervalIntegral.integral_sub hdrift hdose]
    change mindRelation ((G).state t) i j - (∫ s in (0 : ℝ)..t, dose s) = _
    dsimp only [mindRelation]
    linarith
  rw [heq]
  calc
    _ ≤ |∫ s in (0 : ℝ)..t,
        assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j)) - dose s| +
        |(G).driver t.toNNReal (.inl (i, j))| := abs_add_le _ _
    _ ≤ (∫ s in (0 : ℝ)..t,
        |assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s)
          (.inl (i, j)) - dose s|) + bw :=
      add_le_add (intervalIntegral.abs_integral_le_integral_abs ht) (hWnoise i j)
    _ ≤ 2 * m * ((C + A) * dx + F * t) + bw :=
      add_le_add (hint.trans hbillval) le_rfl
    _ = _ := by dsimp [C, A, dx, F, roleLinkError]; ring

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
