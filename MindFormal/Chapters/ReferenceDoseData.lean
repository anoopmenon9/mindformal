import MindFormal.Chapters.Ch19.SilentExample
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal
noncomputable section
open Set
open scoped BigOperators

/-- An admitted instance family for the homogeneous reference's limiting
question. Both reads use activity and value; gain, delivery and focus drive
are nonzero. No world or experiment is constructed. -/
def practiceDoseData (beta : ℚ) : RationalMind 3 1 Unit Unit Unit :=
  { SilentExample.data with
    β := beta
    attentionActivity := 1
    attentionValue := fun _ _ ↦ 1
    outputActivity := 1
    outputValue := fun _ _ ↦ 1 }

theorem practiceDoseData_admissible {beta : ℚ} (hb0 : 0 < beta) (hb1 : beta < 1) :
    (practiceDoseData beta).Admissible := by
  exact {
    horizons_nodup := SilentExample.admissible.horizons_nodup
    horizons_complete := SilentExample.admissible.horizons_complete
    rates_nodup := SilentExample.admissible.rates_nodup
    rates_complete := SilentExample.admissible.rates_complete
    ν_pos := SilentExample.admissible.ν_pos
    σ_pos := SilentExample.admissible.σ_pos
    g_pos := SilentExample.admissible.g_pos
    g_lt_one := SilentExample.admissible.g_lt_one
    β_pos := hb0
    β_lt_one := hb1
    value_dimension := SilentExample.admissible.value_dimension
    η_pos := SilentExample.admissible.η_pos
    τ_pos := SilentExample.admissible.τ_pos
    τ_distinct := SilentExample.admissible.τ_distinct
    rate_pos := SilentExample.admissible.rate_pos
    rate_distinct := SilentExample.admissible.rate_distinct
    driveInput_nonneg := SilentExample.admissible.driveInput_nonneg
    driveFocus_pos := SilentExample.admissible.driveFocus_pos
    presence_nonneg := SilentExample.admissible.presence_nonneg
    delivery_nonneg := SilentExample.admissible.delivery_nonneg
    gainFloor_pos := SilentExample.admissible.gainFloor_pos
    gainWeight_nonneg := SilentExample.admissible.gainWeight_nonneg
    gainCap_nonneg := SilentExample.admissible.gainCap_nonneg
    primary_sensed := SilentExample.admissible.primary_sensed
    attention_nonneg := by norm_num [practiceDoseData]
    output_nonneg := by norm_num [practiceDoseData]
    awareness_nonneg := SilentExample.admissible.awareness_nonneg
    pause_pos := SilentExample.admissible.pause_pos
    activity_noise := SilentExample.admissible.activity_noise
    relation_noise := SilentExample.admissible.relation_noise
    value_noise := SilentExample.admissible.value_noise
    trace_noise := SilentExample.admissible.trace_noise }

def practiceDoseState (a : ℝ) : MindState (Fin 3) 1 Unit Unit := fun c ↦
  match c with
  | .inl _ => 1
  | .inr (.inl _) => a
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => a

theorem practiceDoseState_physical {a : ℝ} (ha : 0 ≤ a) :
    PhysicalMindState (practiceDoseState a) := ⟨fun _ ↦ ha,fun _ _ ↦ ha⟩

/-- The matched homogeneous reference is identified at admitted states.
Its native coefficient keeps the entire surprise-sensitive gain. -/
theorem practiceDose_loss {beta : ℚ} (hb0 : 0 < beta) (hb1 : beta < 1)
    {a : ℝ} (ha1 : a ≤ 1/2) :
    let M := (practiceDoseData beta).toInstance (practiceDoseData_admissible hb0 hb1) 1
    rowGain M.drift (fun _ ↦ 1) (practiceDoseState a) *
      (M.drift.β*mindActivity (practiceDoseState a) 0) = 2*(beta : ℝ)*a := by
  dsimp only
  have habs : |3-3*a| = 3-3*a := abs_of_nonneg (by linarith)
  have hmin : min (3-3*a) 1 = 1 := min_eq_right (by linarith)
  let M := (practiceDoseData beta).toInstance (practiceDoseData_admissible hb0 hb1) 1
  have hd : M.delivery (fun _ ↦ 1) 0 = 3 := by
    dsimp only [M]
    unfold RationalMind.toInstance
    norm_num [practiceDoseData,SilentExample.data]
  have hres : ∀ t b, assembledResidual M.drift (fun _ ↦ 1) (practiceDoseState a) t b = 3-3*a := by
    intro t b
    fin_cases b
    norm_num [assembledResidual,assembledPresenceRate,EquationInstance.drift,
      practiceDoseState,mindActivity,mindTrace,mindValue,M,practiceDoseData,
      RationalMind.toInstance,SilentExample.data,Fin.sum_univ_succ] at hd ⊢
    linarith
  change rowGain M.drift (fun _ ↦ 1) (practiceDoseState a)*(M.drift.β*a) = _
  unfold rowGain
  have hgain (z : Unit → Fin 1 → ℝ) : M.drift.gain z = 1+min (z () 0) 1 := by
    dsimp only [M,EquationInstance.drift]
    unfold RationalMind.toInstance
    norm_num [practiceDoseData,SilentExample.data]
  rw [hgain,hres,habs,hmin]
  norm_num [EquationInstance.drift,
    practiceDoseState,mindActivity,mindTrace,mindValue,practiceDoseData,
    RationalMind.toInstance,SilentExample.data,Fin.sum_univ_succ,habs,hmin,M]
  ring

end
end MindFormal
