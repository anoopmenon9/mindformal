import MindFormal.Chapters.Ch11.RolePrefix
import MindFormal.Run.OwnCorridor
set_option linter.style.header false

/-! PG1.8 and the strict prefix relation cap, on the existing own-noise run. -/
namespace MindFormal.Page
noncomputable section
open Set MeasureTheory PageFamily Filter Topology
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

local notation "E" => experimentWorld P B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

/-- PG1.8's comparison dose retains the actual gain of the original run.
The display and its exact D4 filter are the only comparison quantities. -/
def roleDose {K : Type*} [Fintype K] (cut : K → ℝ)
    (inputJump targetJump : K → Fin N → ℝ) (i j : Fin N) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, actualGain G s *
    expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r j) s *
      ((1-P.β)*stepSignal cut inputJump s i + P.β*stepSignal cut targetJump s i)

/-- The actual gain's bounds cover every value path, with both value elements
and their unequal rates still in the residual. No value-row excursion is needed. -/
theorem role_gain_bounds (t : ℝ) : P.m ≤ actualGain G t ∧ actualGain G t < 2*P.m :=
  gain_bounds P.m_pos _ (fun _ _ ↦ abs_nonneg _)

/-- The moving-gain dose is integrable from the original gain measurability,
the computed finite display and the continuity of its D4 filter. -/
theorem role_dose_integrable {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ actualGain G s *
      expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r j) s *
        ((1-P.β)*stepSignal cut inputJump s i + P.β*stepSignal cut targetJump s i))
      volume 0 t := by
  have hg : IntervalIntegrable (actualGain G) volume 0 t := by
    simpa only [mul_one] using actual_gain_integrable (E).own ω (fun _ ↦ 1) continuous_const ht
  have hr := (expConv_integral (ν := P.rate) (x₀ := 0) ht
    (stepSignal_integrable cut targetJump j 0 t)).1.continuousOn
  have hgr := hg.mul_continuousOn hr
  have hu := stepSignal_mul_integrable cut inputJump i hgr
  have hx := stepSignal_mul_integrable cut targetJump i hgr
  convert (hu.const_mul (1-P.β)).add (hx.const_mul P.β) using 1
  ext s
  ring

/-- The comparison targets and their D4 filters lie in the primitive cap.
The target identity is the finite display's specification, never a path estimate. -/
theorem role_reference_bounds {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) {t X : ℝ}
    (hX : 1 - P.activity.g ≤ X)
    (hu : ∀ s ∈ Icc 0 t, 0 ≤ stepSignal cut inputJump s)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i) :
    ∀ s ∈ Icc 0 t, ∀ i,
      (0 ≤ stepSignal cut targetJump s i ∧ stepSignal cut targetJump s i ≤ X) ∧
      (0 ≤ expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r i) s ∧
        expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r i) s ≤ X) := by
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hs : ∀ s ∈ Icc 0 t, ∀ i,
      0 ≤ stepSignal cut targetJump s i ∧ stepSignal cut targetJump s i ≤ X := by
    intro s hs i
    rw [← hmodel s hs i]
    have hh := normalizedTarget_bounds P.activity.σ P.activity.g (stepSignal cut inputJump s)
      i P.activity.σ_pos P.activity.g_pos P.activity.g_lt_one (hu s hs)
    exact ⟨hh.1, hh.2.le.trans hX⟩
  intro s hst i
  have hh := expConv_bounds P.rate_pos hst.1 (show (0 : ℝ) ≤ 0 from le_rfl)
    (stepSignal_integrable cut targetJump i 0 s)
    (fun r hr ↦ (hs r ⟨hr.1, hr.2.trans hst.2⟩ i).1)
    (fun r hr ↦ (hs r ⟨hr.1, hr.2.trans hst.2⟩ i).2)
  rw [max_eq_right hX0] at hh
  exact ⟨hs s hst i, hh⟩

/-- PG1.7: the full actual-gain comparison dose is nonnegative and at most
the printed dose cap. It is not a constant-gain comparison or an assumed mean. -/
theorem role_dose_bounds {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) {t U X : ℝ}
    (ht : 0 ≤ t) (hX : 1 - P.activity.g ≤ X)
    (hu : ∀ s ∈ Icc 0 t, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i) (i j : Fin N) :
    0 ≤ roleDose P B hB H W ω cut inputJump targetJump i j t ∧
      roleDose P B hB H W ω cut inputJump targetJump i j t ≤ roleDoseBound P U X t := by
  have href := role_reference_bounds P cut inputJump targetJump hX
    (fun s hs i ↦ (hu s hs i).1) hmodel
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  constructor
  · apply intervalIntegral.integral_nonneg ht
    intro s hs
    have hm := P.m_pos.trans_le (role_gain_bounds P B hB H W ω s).1
    exact mul_nonneg (mul_nonneg hm.le (href s hs j).2.1)
      (add_nonneg (mul_nonneg hb1 (hu s hs i).1) (mul_nonneg hb (href s hs i).1.1))
  · have hi := intervalIntegral.integral_mono_on ht
      (role_dose_integrable P B hB H W ω cut inputJump targetJump i j ht)
      (intervalIntegrable_const (c := 2*P.m*X*((1-P.β)*U+P.β*X)))
      (fun s hs ↦ by
        have hm := (role_gain_bounds P B hB H W ω s).2.le
        have hmi := P.m_pos.le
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
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k)
    (hsat : P.saturated = false) {t U X Kw bx bw : ℝ}
    (ht : 0 ≤ t) (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - P.activity.g + 2 * bx ≤ X)
    (hu : ∀ s ∈ Icc 0 t, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ i,
      |(G).input s i - stepSignal cut inputJump s i| ≤ P.a)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hWnoise : ∀ i j, |(G).driver t.toNNReal (.inl (i, j))| ≤ bw)
    (hcap : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw)
    (i j : Fin N) :
    |mindRelation ((G).state t) i j-roleDose P B hB H W ω cut inputJump targetJump i j t| ≤
      roleLinkError P U X Kw (jumpVariation cut targetJump t) bx bw t := by
  let rbar := expConv P.rate 0 (fun s ↦ stepSignal cut targetJump s j)
  let dose := fun s ↦ actualGain G s * rbar s *
    ((1-P.β)*stepSignal cut inputJump s i + P.β*stepSignal cut targetJump s i)
  let dx := roleActivityError P X Kw (jumpVariation cut targetJump t) bx t
  let C := (1-P.β)*U+P.β*X
  let A := P.β*X
  let F := 4*(1-P.β)*X*P.a+roleLoss P X*Kw
  let bill := fun s ↦ 2*P.m*(C*|mindTrace ((G).state s) j ()-rbar s| +
    A*|mindActivity ((G).state s) i-stepSignal cut targetJump s i|+F)
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hb1 hU) (mul_nonneg hb hX0)
  have hA : 0 ≤ A := mul_nonneg hb hX0
  have hcaps := role_activity_trace_caps P B hB H W ω hbx hX hnoise
  have href := role_reference_bounds P cut inputJump targetJump (X := X) (by linarith)
    (fun s hs k ↦ (hu s hs k).1) hmodel
  have hdis (k : Fin N) := role_integrated_discrepancies P B hB H W ω cut inputJump targetJump hc
    ht hbx hKw hX (fun s hs k ↦ (hu s hs k).1) hmodel hreturn hnoise hcap k
  have hdose : IntervalIntegrable dose volume 0 t :=
    role_dose_integrable P B hB H W ω cut inputJump targetJump i j ht
  have hdrift := physicalGlobal_drift_coordinate_integrable G (.inl (i, j)) le_rfl ht
  have hri : IntervalIntegrable (fun s ↦ |mindTrace ((G).state s) j ()-rbar s|) volume 0 t :=
    (((continuous_apply _).comp (G).state.continuous).intervalIntegrable _ _ |>.sub
      (expConv_integral (ν := P.rate) (x₀ := 0) ht
        (stepSignal_integrable cut targetJump j 0 t)).1.continuousOn.intervalIntegrable).abs
  have hxi : IntervalIntegrable
      (fun s ↦ |mindActivity ((G).state s) i-stepSignal cut targetJump s i|) volume 0 t :=
    (((continuous_apply _).comp (G).state.continuous).intervalIntegrable _ _ |>.sub
      (stepSignal_integrable cut targetJump i 0 t)).abs
  have hbill : IntervalIntegrable bill volume 0 t :=
    (((hri.const_mul C).add (hxi.const_mul A)).add intervalIntegrable_const).const_mul (2*P.m)
  have hpoint : ∀ᵐ s ∂volume, s ∈ Icc 0 t →
      |assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j))-dose s| ≤
        bill s := by
    filter_upwards [hreturn] with s hs hst
    have hgain := role_gain_bounds P B hB H W ω s
    have hm : |actualGain G s| ≤ 2*P.m := by
      rw [abs_of_pos (P.m_pos.trans_le hgain.1)]
      exact hgain.2.le
    have hxabs (k : Fin N) : |mindActivity ((G).state s) k| ≤ X := by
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
    have he : |PageFamily.drive P.a ((G).input s i) ((G).pulse s i)
        (mindValue ((G).state s) i)-stepSignal cut inputJump s i| ≤ 4*P.a := by
      have hd := drive_bounds P.a_pos.le ((G).input_nonneg s i) ((G).pulse_mem s i)
        (mindValue ((G).state s) i)
      have hdiff : |PageFamily.drive P.a ((G).input s i) ((G).pulse s i)
          (mindValue ((G).state s) i)-(G).input s i| ≤ 3*P.a :=
        abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩
      exact (abs_sub_le _ ((G).input s i) _).trans (by linarith [hs hst i])
    have hp := PageFamily.prediction_bound ((G).state s) hxabs i (hcap s hst i)
    have hh := role_writer_error (N := N) (rbar := rbar s) hb P.β_lt_one.le P.m_pos.le hX0 hm
      hrabs (hxabs i) hXabs huabs he hp (hcap s hst i j)
    change |((1-P.β)*presence P.saturated (mindTrace ((G).state s) j)*
        (PageFamily.drive P.a ((G).input s i) ((G).pulse s i) (mindValue ((G).state s) i)-
          ∑ k, mindRelation ((G).state s) i k*mindActivity ((G).state s) k) +
        P.β*mindActivity ((G).state s) i*
          (presence P.saturated (mindTrace ((G).state s) j)-mindRelation ((G).state s) i j))*
        actualGain G s - actualGain G s*rbar s*
          ((1-P.β)*stepSignal cut inputJump s i+P.β*stepSignal cut targetJump s i)| ≤ bill s
    simp only [presence, hsat, Bool.false_eq_true, ↓reduceIte]
    exact hh.trans_eq (by dsimp [bill, C, A, F, roleLoss]; ring)
  have hint : (∫ s in (0 : ℝ)..t,
      |assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j))-dose s|) ≤
      ∫ s in (0 : ℝ)..t, bill s := by
    apply intervalIntegral.integral_mono_ae_restrict ht (hdrift.sub hdose).abs hbill
    filter_upwards [ae_restrict_of_ae hpoint, ae_restrict_mem measurableSet_Icc] with s hs hst
    exact hs hst
  have hbillval : (∫ s in (0 : ℝ)..t, bill s) ≤ 2*P.m*((C+A)*dx+F*t) := by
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
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) P.m_pos.le)
    change C*(∫ s in (0 : ℝ)..t, |mindTrace ((G).state s) j ()-rbar s|) +
      A*(∫ s in (0 : ℝ)..t, |mindActivity ((G).state s) i-stepSignal cut targetJump s i|)+t*F ≤ _
    dsimp only [dx] at *
    nlinarith
  have hstart : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hweq := physicalGlobal_increment G (.inl (i, j)) rfl le_rfl ht
  simp only [Real.toNNReal_zero] at hweq
  change mindRelation ((G).state t) i j-mindRelation ((G).state 0) i j =
    (∫ s in (0 : ℝ)..t,
      assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j))) +
        ((G).driver t.toNNReal (.inl (i, j))-(G).driver 0 (.inl (i, j))) at hweq
  rw [hstart, (G).driver_zero] at hweq
  simp only [mindRelation, Pi.zero_apply, sub_zero] at hweq
  have heq : mindRelation ((G).state t) i j-
      roleDose P B hB H W ω cut inputJump targetJump i j t =
      (∫ s in (0 : ℝ)..t,
        assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j))-dose s) +
        (G).driver t.toNNReal (.inl (i, j)) := by
    rw [intervalIntegral.integral_sub hdrift hdose]
    change mindRelation ((G).state t) i j-(∫ s in (0 : ℝ)..t, dose s) = _
    dsimp only [mindRelation]
    linarith
  rw [heq]
  calc
    _ ≤ |∫ s in (0 : ℝ)..t,
        assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j))-dose s| +
        |(G).driver t.toNNReal (.inl (i, j))| := abs_add_le _ _
    _ ≤ (∫ s in (0 : ℝ)..t,
        |assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s)
          (.inl (i, j))-dose s|)+bw :=
      add_le_add (intervalIntegral.abs_integral_le_integral_abs ht) (hWnoise i j)
    _ ≤ 2*P.m*((C+A)*dx+F*t)+bw :=
      add_le_add (hint.trans hbillval) le_rfl
    _ = _ := by dsimp [C, A, dx, F, roleLinkError]; ring

end
end MindFormal.Page
