import MindFormal.Chapters.Ch07.A595Carried.CT1BatteryPrepared

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1.Embedded
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def PreparedBattery.cut (B : PreparedBattery) (k : Fin 20) :
    HorizonTime (B.preparationTime k+B.reference.horizon : ℝ≥0) :=
  ⟨B.preparationTime k,(B.preparationTime k).coe_nonneg,by
    change (B.preparationTime k : ℝ) ≤ (B.preparationTime k : ℝ)+B.reference.horizon
    linarith [B.reference.horizon.coe_nonneg]⟩

@[simp] theorem PreparedBattery.cut_horizon (B : PreparedBattery) (k : Fin 20) :
    cutHorizon (B.cut k)=B.preparationTime k := rfl

@[simp] theorem PreparedBattery.rest_horizon (B : PreparedBattery) (k : Fin 20) :
    restHorizon (B.cut k)=B.reference.horizon := by
  apply NNReal.eq
  change (B.preparationTime k : ℝ)+(B.reference.horizon : ℝ)-B.preparationTime k=
    B.reference.horizon
  ring

def PreparedBattery.input (B : PreparedBattery) (k : Fin 20) : ℝ → Fin 6 → ℝ :=
  featurePulse (totalDose (B.calendar.words (batteryStage k))/(B.parameters.m : ℝ))
    (views (batteryView k))

theorem PreparedBattery.input_unit (B : PreparedBattery) (k : Fin 20) (t : ℝ) (i : Fin 6) :
    B.input k t i ∈ Icc 0 1 := featurePulse_bounds _ _ (views_unit _) t i

theorem PreparedBattery.input_continuous (B : PreparedBattery) (k : Fin 20) :
    Continuous (B.input k) := featurePulse_continuous _ _

def PreparedBattery.setting (B : PreparedBattery) (G : EquationGround Ω (Sources 6))
    (hG : CompletedEquationGround G) {e : ℝ} (he : 0 < e) (k : Fin 20) :
    ConstantSetting (B.preparationTime k+B.reference.horizon) Ω 6 1 Unit Unit :=
  inputSetting _ B.parameters he G hG (B.input k) (B.input_continuous k).measurable 1 (by norm_num)
    (fun t ↦ (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (fun i ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (B.input_unit k t i).1]
        exact (B.input_unit k t i).2))
    (fun t i ↦ (B.input_unit k t i).1) (start 6)

/-- Positive reads are joint and retained for one full unit; negative
reads exclude every hit on the entire fixed read horizon. The same native
records, content indices, bar and physical feature map serve every case. -/
def PreparedBattery.nativeRead (B : PreparedBattery) (k : Fin 20)
    (C : ConstantSetting (B.preparationTime k+B.reference.horizon) Ω 6 1 Unit Unit) : Set Ω :=
  {ω | (∀ d n,(((C.actual ω).native (B.preparationTime k+B.reference.horizon) d).search n).event=none) ∧
    (∀ t ∈ Icc B.reference.readStart (B.reference.horizon : ℝ),∀ i ∈ batteryYes k,
      1/50+B.reference.clearance < mindActivity ((C.actual ω).state (B.preparationTime k+t)) i) ∧
    ∀ t ∈ Icc (0 : ℝ) B.reference.horizon,∀ i ∈ batteryNo k,
      mindActivity ((C.actual ω).state (B.preparationTime k+t)) i < 1/50}

theorem PreparedBattery.read_of_corridor (B : PreparedBattery) (k : Fin 20)
    (C : ConstantSetting (B.preparationTime k+B.reference.horizon) Ω 6 1 Unit Unit)
    (Q : ControlledBank B.parameters (restHorizon (B.cut k)) (B.preparation k).endState
      (frozenExtension (B.reference.probe k).activity) (fun _ ↦ 0))
    (δ₀ : ℝ) :
    twoStageNative C (B.cut k) (B.preparation k).fullPath Q.path δ₀ B.reference.clearance ⊆
      B.nativeRead k C := by
  intro ω hω
  have hcoord (t : ℝ) (ht : t ∈ Icc (0 : ℝ) B.reference.horizon) (i : Fin 6) :
      |mindActivity ((C.actual ω).state (B.preparationTime k+t)) i-
        (B.reference.probe k).activity i t| < B.reference.clearance := by
    let a : HorizonTime (restHorizon (B.cut k)) :=
      ⟨t,ht.1,by simpa only [B.rest_horizon] using ht.2⟩
    have hh := (norm_le_pi_norm
      ((C.actual ω).state (B.cut k+a)-Q.path a) (.inr (.inl i))).trans_lt (hω.2.2 a)
    change |mindActivity ((C.actual ω).state (B.preparationTime k+t)) i-
      mindActivity (Q.state t) i| < B.reference.clearance at hh
    rw [Q.activity] at hh
    simpa only [frozenExtension,max_eq_left ht.1] using hh
  refine ⟨hω.1,?_,?_⟩
  · intro t ht i hi
    have ht₀ : 0 ≤ t := by linarith [B.reference.readStart_one,ht.1]
    have href := B.reference.accepted k ht i hi
    have hc := (abs_lt.mp (hcoord t ⟨ht₀,ht.2⟩ i)).1
    linarith
  · intro t ht i hi
    have href := (B.reference.probe k).rejected t ht.1 i hi
    have hc := (abs_lt.mp (hcoord t ht i)).2
    linarith [B.reference.clearance_small]

def PreparedBattery.NativePaid (B : PreparedBattery) (G : EquationGround Ω (Sources 6))
    (hG : CompletedEquationGround G) (η e : ℝ) (he : 0 < e) (k : Fin 20) : Prop :=
  ∃ Q : ControlledBank B.parameters (restHorizon (B.cut k)) (B.preparation k).endState
    (frozenExtension (B.reference.probe k).activity) (fun _ ↦ 0),
  ∃ δ₀ : ℝ,0 < δ₀ ∧ δ₀ ≤ 1/4 ∧ ∃ b₀ : ℝ,0 < b₀ ∧
    let A := DeterministicBrownianShift.Joint.pastShiftedGrid G.brownian
      (B.preparationTime k) (fun _ ↦ e) (B.preparation k).inputRawControl b₀
    0 < (B.preparation k).inputPrice e b₀ ∧
    (B.preparation k).inputPrice e b₀ ≤ G.μ.real A ∧
    MeasurableSet[G.filtration (B.preparationTime k)] A ∧
    ∃ good : Set Ω,MeasurableSet good ∧
      good ⊆ A ∩ twoStageNative (B.setting G hG he k) (B.cut k)
        (B.preparation k).fullPath Q.path δ₀ B.reference.clearance ∧
      good ⊆ B.nativeRead k (B.setting G hG he k) ∧
      (1-η)*G.μ.real A ≤ G.μ.real good

set_option maxHeartbeats 1200000 in
-- Dependent horizons identify the same full preparation endpoint and both original clocks.
theorem PreparedBattery.one_native (B : PreparedBattery) (G : EquationGround Ω (Sources 6))
    (hG : CompletedEquationGround G) {η : ℝ} (hη : 0 < η) (k : Fin 20) :
    ∃ e₀ : ℝ,0 < e₀ ∧ ∀ e : ℝ,∀ he : 0 < e,e ≤ e₀ → B.NativePaid G hG η e he k := by
  let bs := B.calendar.words (batteryStage k)
  let z := views (batteryView k)
  have huFuture : ∀ t ∈ Icc (0 : ℝ)
      ((B.preparationTime k+B.reference.horizon : ℝ≥0)-B.cut k),
      B.input k (B.cut k+t)=0 := by
    intro t ht
    apply featurePulse_after
    change totalDose bs/(B.parameters.m : ℝ)+2 ≤ (B.preparationTime k : ℝ)+t
    rw [← B.preparation_duration k]
    linarith [ht.1]
  have hK : 0 ≤ pulseBankBound 6 (totalDose bs+2) := by
    unfold pulseBankBound
    have hh := totalDose_nonneg bs
    positivity
  obtain ⟨Q,δ₀,hδ₀,hδ₀₁,b₀,hb₀,e₀,he₀,hpaid⟩ := prepared_frozen_native
    G hG B.parameters B.activity_rate B.trace_rate B.gain_small (B.cut k) (B.preparation_pos k)
    (B.input k) (B.input_continuous k) (B.input_unit k) huFuture (B.preparation k)
    (fun t _ i ↦ finished_bounds _ bs z (views_unit _) t i)
    (finished_lipschitz _ bs z (views_unit _)) hK (B.preparation_bound k)
    (banks (batteryStage k)) (B.reference.probe k).activity (B.reference.probe k).solution
    (B.reference.probe k).upper
    (fun i ↦ (B.preparation_activity k i).trans ((B.reference.probe k).initial i).symm)
    B.rowError_pos.le B.rowError_small (B.preparation_error k) B.reference.clearance_pos
    (B.reference.clearance_small.trans (by norm_num)) hη
    (by simpa only [B.rest_horizon] using B.probe_error k)
  refine ⟨e₀,he₀,?_⟩
  intro e he hemax
  obtain ⟨hp,hprice,good,hgood,hcorr,hchance⟩ := hpaid e he hemax
  refine ⟨Q,δ₀,hδ₀,hδ₀₁,b₀,hb₀,hp,hprice,
    DeterministicBrownianShift.Joint.pastShiftedGrid_measurable (groundFiltration G) _ _ _ _,
    good,hgood,hcorr,?_,hchance⟩
  exact fun ω hω ↦ B.read_of_corridor k (B.setting G hG he k) Q δ₀ (hcorr hω).2

/-- One positive original loading bound serves the entire fixed finite
battery. The gain, physical histories and read parameters were chosen
before the original Brownian ground and before any realized preparation. -/
theorem PreparedBattery.all_native (B : PreparedBattery) (G : EquationGround Ω (Sources 6))
    (hG : CompletedEquationGround G) {η : ℝ} (hη : 0 < η) :
    ∃ e₀ : ℝ,0 < e₀ ∧ ∀ e : ℝ,∀ he : 0 < e,e ≤ e₀ →
      ∀ k,B.NativePaid G hG η e he k := by
  choose e₀ he₀ hpaid using B.one_native G hG hη
  let eMax := (Finset.univ : Finset (Fin 20)).inf' Finset.univ_nonempty e₀
  have hMax : 0 < eMax := (Finset.lt_inf'_iff _).mpr (fun k _ ↦ he₀ k)
  refine ⟨eMax,hMax,?_⟩
  intro e he hemax k
  exact hpaid k e he (hemax.trans (Finset.inf'_le _ (Finset.mem_univ k)))

end
end MindFormal.A595Carried.CT1.Embedded
