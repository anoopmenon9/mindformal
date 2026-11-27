import MindFormal.Chapters.Ch11.PageReductions.FlatPrefix
import MindFormal.Example.PageRoleBounds
import MindFormal.Run.OwnCorridor
set_option linter.style.header false

/-! TR1 T2 and the original flat-gain relation bill, on the existing own-noise run. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page Filter Topology
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)

local notation "E" => experimentWorld P B hB H W
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

def loss (P : Parameters N) (X : ℝ) : ℝ := (1-P.β)*N*X^2+P.β*X

def firstOrderBound (P : Parameters N) (U X t : ℝ) : ℝ :=
  P.gain*X*((1-P.β)*U+P.β*X)*t

def linkError (P : Parameters N) (U X Kw V bx bw t : ℝ) : ℝ :=
  P.gain*((1-P.β)*U+2*P.β*X)*activityError P X Kw V bx t+
    P.gain*loss P X*Kw*t+bw

/-- TR1 T2's comparison uses exactly the old constant gain.
The display and its exact D4 filter are the only comparison quantities. -/
def firstOrderMatrix {K : Type*} [Fintype K] (cut : K → ℝ)
    (inputJump targetJump : K → Fin N → ℝ) (i j : Fin N) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, P.gain *
    expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r j) s *
      ((1-P.β)*stepSignal cut inputJump s i + P.β*stepSignal cut targetJump s i)

/-- The original flat-gain first-order matrix is integrable from the finite display
and continuity of its D4 filter. -/
theorem firstOrder_integrable {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ)
    (i j : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ P.gain *
      expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r j) s *
        ((1-P.β)*stepSignal cut inputJump s i + P.β*stepSignal cut targetJump s i))
      volume 0 t := by
  have hg : IntervalIntegrable (fun _ : ℝ ↦ P.gain) volume 0 t := intervalIntegrable_const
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
theorem reference_bounds {K : Type*} [Fintype K]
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

/-- TR1 T2: the full constant-gain comparison dose is nonnegative and at most
the printed dose cap. The comparison is not asserted to be the actual mean. -/
theorem firstOrder_bounds {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) {t U X : ℝ}
    (ht : 0 ≤ t) (hX : 1 - P.activity.g ≤ X)
    (hu : ∀ s ∈ Icc 0 t, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i) (i j : Fin N) :
    0 ≤ firstOrderMatrix P cut inputJump targetJump i j t ∧
      firstOrderMatrix P cut inputJump targetJump i j t ≤ firstOrderBound P U X t := by
  have href := reference_bounds P cut inputJump targetJump hX
    (fun s hs i ↦ (hu s hs i).1) hmodel
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  constructor
  · apply intervalIntegral.integral_nonneg ht
    intro s hs
    have hm := P.gain_pos
    exact mul_nonneg (mul_nonneg hm.le (href s hs j).2.1)
      (add_nonneg (mul_nonneg hb1 (hu s hs i).1) (mul_nonneg hb (href s hs i).1.1))
  · have hi := intervalIntegral.integral_mono_on ht
      (firstOrder_integrable P cut inputJump targetJump i j ht)
      (intervalIntegrable_const (c := P.gain*X*((1-P.β)*U+P.β*X)))
      (fun s hs ↦ by
        have hmi := P.gain_pos.le
        rcases (href s hs j).2 with ⟨hr0, hrX⟩
        rcases (href s hs i).1 with ⟨hx0, hxX⟩
        rcases hu s hs i with ⟨hu0, huU⟩
        gcongr)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
    exact hi.trans_eq (by unfold firstOrderBound; ring)

/-- TR1 T2 on a provisional prefix: the full writer differs from its actual-gain
display dose by the entry's Δ_W. All discrepancies are proved from the finite
display; only the cap used by the later continuity induction is provisional. -/
theorem link_enclosure_prefix {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k)
    (hsat : P.saturated = false) (hres : P.residue = 0) {t U X Kw bx bw : ℝ}
    (ht : 0 ≤ t) (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - P.activity.g + 2 * bx ≤ X) (hbar : X < P.attention)
    (hu : ∀ s ∈ Icc 0 t, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc 0 t, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc 0 t → (G).input s = stepSignal cut inputJump s)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i, |(G).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hWnoise : ∀ i j, |(G).driver t.toNNReal (.inl (i, j))| ≤ bw)
    (hcap : ∀ s ∈ Icc 0 t, ∀ i j, |mindRelation ((G).state s) i j| ≤ Kw)
    (i j : Fin N) :
    |mindRelation ((G).state t) i j-firstOrderMatrix P cut inputJump targetJump i j t| ≤
      linkError P U X Kw (jumpVariation cut targetJump t) bx bw t := by
  let rbar := expConv P.rate 0 (fun s ↦ stepSignal cut targetJump s j)
  let dose := fun s ↦ P.gain * rbar s *
    ((1-P.β)*stepSignal cut inputJump s i + P.β*stepSignal cut targetJump s i)
  let dx := activityError P X Kw (jumpVariation cut targetJump t) bx t
  let C := (1-P.β)*U+P.β*X
  let A := P.β*X
  let F := loss P X*Kw
  let bill := fun s ↦ P.gain*(C*|mindTrace ((G).state s) j ()-rbar s| +
    A*|mindActivity ((G).state s) i-stepSignal cut targetJump s i|+F)
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hb := P.β_pos.le
  have hb1 : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hb1 hU) (mul_nonneg hb hX0)
  have hA : 0 ≤ A := mul_nonneg hb hX0
  have hcaps := activity_trace_caps P B hB H W ω hbx hX hnoise
  have href := reference_bounds P cut inputJump targetJump (X := X) (by linarith)
    (fun s hs k ↦ (hu s hs k).1) hmodel
  have hdis (k : Fin N) := integrated_discrepancies P B hB H W ω hres cut inputJump targetJump hc
    ht hbx hKw hX hbar (fun s hs k ↦ (hu s hs k).1) hmodel hreturn hnoise hcap k
  have hdose : IntervalIntegrable dose volume 0 t :=
    firstOrder_integrable P cut inputJump targetJump i j ht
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
    (((hri.const_mul C).add (hxi.const_mul A)).add intervalIntegrable_const).const_mul (P.gain)
  have hpoint : ∀ᵐ s ∂volume, s ∈ Icc 0 t →
      |assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j))-dose s| ≤
        bill s := by
    filter_upwards [hreturn] with s hs hst
    have hm : |P.gain| ≤ 2*(P.gain/2) := by rw [abs_of_pos P.gain_pos]; linarith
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
    have hq := quiet_pulse P B hB H W ω hbx hX hbar hnoise s hst
    have he : |drive P.focus ((G).input s i) ((G).pulse s i)
        (mindValue ((G).state s) i)-stepSignal cut inputJump s i| ≤ 4*(0 : ℝ) := by
      rw [hq, hs hst]
      simp [drive]
    have hp := prediction_bound ((G).state s) hxabs i (hcap s hst i)
    have hh := PageFamily.role_writer_error (N := N) (rbar := rbar s)
      hb P.β_lt_one.le (by linarith [P.gain_pos] : 0 ≤ P.gain/2) hX0 hm
      hrabs (hxabs i) hXabs huabs he hp (hcap s hst i j)
    change |((1-P.β)*PageFamily.presence P.saturated (mindTrace ((G).state s) j)*
        (drive P.focus ((G).input s i) ((G).pulse s i) (mindValue ((G).state s) i)-
          ∑ k, mindRelation ((G).state s) i k*mindActivity ((G).state s) k) +
        P.β*mindActivity ((G).state s) i*
          (PageFamily.presence P.saturated (mindTrace ((G).state s) j)-mindRelation ((G).state s)
            i j))*
        P.gain - P.gain*rbar s*
          ((1-P.β)*stepSignal cut inputJump s i+P.β*stepSignal cut targetJump s i)| ≤ bill s
    simp only [PageFamily.presence, hsat, Bool.false_eq_true, ↓reduceIte]
    exact hh.trans_eq (by dsimp [bill, C, A, F, loss]; ring)
  have hint : (∫ s in (0 : ℝ)..t,
      |assembledDrift (G).data ((G).input s) ((G).pulse s) ((G).state s) (.inl (i, j))-dose s|) ≤
      ∫ s in (0 : ℝ)..t, bill s := by
    apply intervalIntegral.integral_mono_ae_restrict ht (hdrift.sub hdose).abs hbill
    filter_upwards [ae_restrict_of_ae hpoint, ae_restrict_mem measurableSet_Icc] with s hs hst
    exact hs hst
  have hbillval : (∫ s in (0 : ℝ)..t, bill s) ≤ P.gain*((C+A)*dx+F*t) := by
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
    apply mul_le_mul_of_nonneg_left _ P.gain_pos.le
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
      firstOrderMatrix P cut inputJump targetJump i j t =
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
    _ ≤ P.gain*((C+A)*dx+F*t)+bw :=
      add_le_add (hint.trans hbillval) le_rfl
    _ = _ := by dsimp [C, A, dx, F, linkError]; ring

end
end MindFormal.PageReductions.Flat
