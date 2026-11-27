import MindFormal.Example.Overlap.World
import MindFormal.Run.OwnLoading
import MindFormal.Run.RestartedActivity
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! The source's zero-start native experiment and all-row original-driver
event. The test tail can be appended to the fixed teaching calendar without
restarting the mind, assigning a bank, or resetting its values/records. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def rowLoading : Coord → ℝ
  | .inr (.inr (.inr _)) => 0
  | _ => noise

theorem squared_row (z : InstanceArguments 18 1 Unit Unit) (c : Coord) :
    (∑ j, ((mind noise).amplitude z c j)^2) = (rowLoading c)^2 := by
  rcases c with ij | (i | (iba | il)) <;>
    simp [mind,base,RationalMind.toInstance,CoholdingExample.rationalData,
      CoholdingExample.rationalLoading,rowLoading,apply_ite]

def isNoisy : Coord → Bool
  | .inr (.inr (.inr _)) => false
  | _ => true
def noisyRows : Finset Coord := Finset.univ.filter fun c ↦ isNoisy c = true
theorem noisy_rows_card : noisyRows.card = 360 := by decide +kernel

theorem loading_filter : Finset.univ.filter (fun c ↦ rowLoading c ≠ 0) = noisyRows := by
  ext c
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,noisyRows]
  rcases c with ij | (i | (iba | il)) <;> simp [rowLoading,isNoisy,noise_pos.ne']

theorem row_price :
    (∑ c ∈ Finset.univ.filter (fun c ↦ rowLoading c ≠ 0),
      2*Real.exp (-(bN^2/(2*(rowLoading c)^2*Htot)))) = zeta/2 := by
  rw [loading_filter]
  have hr : ∀ c ∈ noisyRows, rowLoading c = noise := by
    intro c hc
    have hh : isNoisy c = true := (Finset.mem_filter.mp hc).2
    rcases c with ij | (i | (iba | il)) <;> simp_all [isNoisy,rowLoading]
  have he : (∑ c ∈ noisyRows, 2*Real.exp (-(bN^2/(2*(rowLoading c)^2*Htot)))) =
      720*Real.exp (-(bN^2/(2*noise^2*Htot))) := by
    calc
      _ = ∑ _c ∈ noisyRows, 2*Real.exp (-(bN^2/(2*noise^2*Htot))) :=
        Finset.sum_congr rfl (fun c hc ↦ by rw [hr c hc])
      _ = _ := by rw [Finset.sum_const,noisy_rows_card]; norm_num; ring
  rw [he]
  have hb := printed_noise_bill
  rw [neg_div] at hb
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

def experiment (ss : List Stage) (hs : ∀ s ∈ ss, ∀ i, 0 ≤ s.input i)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    StateExperiment Ω 18 1 Unit Unit Sources where
  mind := mind noise
  admission := admission noise_pos
  ground := G
  completed := hG
  world := calendarWorld ss hs noise G
  start := ⟨fun _ ↦ blank,measurable_const⟩
  start_sq := by let := G.probability; exact memLp_const _
  horizon := ⟨Htot,Htot_pos.le⟩
  radius := 1
  radius_pos := by norm_num
  inputBound := 1
  allow := fun _ _ ↦ 1
  allow_pos := fun _ _ _ ↦ by norm_num
  bound := fun _ ↦ noise
  bound_pos := fun _ ↦ noise_pos
  amp_bound := by
    intro c z _ _ _
    rw [squared_row]
    rcases c with ij | (i | (iba | il)) <;> simp only [rowLoading,le_refl,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg noise

variable (ss : List Stage) (hs : ∀ s ∈ ss, ∀ i, 0 ≤ s.input i)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G)

abbrev run (ω : Ω) := (experiment ss hs G hG).supportHistory ω

theorem run_start (ω : Ω) : (run ss hs G hG ω).state 0 = 0 := by
  rw [physicalGlobal_state_zero]
  rfl

theorem run_data (ω : Ω) : (run ss hs G hG ω).data = (mind noise).drift := rfl

theorem run_input (ω : Ω)
    (hω : (experiment ss hs G hG).own.data.toPhysicalNoiseData.Good ω)
    (t : ℝ) (ht : 0 ≤ t) :
    (run ss hs G hG ω).input t = calendarInput ss t := by
  simp only [PhysicalGlobalData.input,PhysicalNoiseData.globalData,hω,ite_true,max_eq_left ht]
  rfl

def OriginalOwnRun (ω : Ω) : Prop :=
  let E := experiment ss hs G hG
  ∃ k : ℕ, (E.horizon : WithTop ℝ≥0) ≤ (E.bridge.level k).ownExit ω ∧
    E.supportHistory ω = (E.level k).toNoise.data.toPhysicalNoiseData.globalData ω ∧
      (E.level k).OnOwnNoise ω E.horizon

theorem original_own_run_ae : ∀ᵐ ω ∂G.μ, OriginalOwnRun ss hs G hG ω :=
  (experiment ss hs G hG).own_run

/-- A single event prices all 360 original innovations; D4 has zero
bracket. Its probability uses no independence between row events. -/
theorem original_driver_event :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-zeta/2 ≤ G.μ.real good ∧
      ∀ ω ∈ good, (experiment ss hs G hG).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t : ℝ≥0, (t : ℝ) ≤ Htot → ∀ c,
          |(run ss hs G hG ω).driver t c| < bN := by
  let E := experiment ss hs G hG
  have : IsProbabilityMeasure G.μ := G.probability
  obtain ⟨good,hm,_hsub,hgood,hp,hd⟩ := E.own_allowance_event le_rfl
    (fun _ ↦ bN) rowLoading (fun _ ↦ bN_pos) univ MeasurableSet.univ
    (εu := 0) (by change 1-0 ≤ G.μ.real univ; simp)
  have hprice : (∑ c ∈ Finset.univ.filter (fun c ↦ rowLoading c ≠ 0),
      2*Real.exp (-(bN^2/(2*(rowLoading c)^2*E.horizon)))) = zeta/2 := row_price
  rw [zero_add,hprice,min_eq_right (by norm_num [zeta] : zeta/2 ≤ 1)] at hp
  refine ⟨good,hm,hp,fun ω hω ↦ ⟨hgood ω hω,fun t ht c ↦ ?_⟩⟩
  exact hd ω hω E.horizon le_rfl (Filter.Eventually.of_forall fun s _ c ↦ by
    change (∑ j, ((mind noise).amplitude _ c j)^2) ≤ (rowLoading c)^2
    exact (squared_row _ c).le) t ht c

end
end MindFormal.OverlapSource
