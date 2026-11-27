import MindFormal.Example.RetellingSeparation.Symmetric.Preparation
import MindFormal.Example.RetellingSeparation.Symmetric.DelayFocus
import MindFormal.Run.CoupledHorizon
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.RetellingSeparation.Symmetric
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]
variable (s : ℝ) (hs : 0 < s) (G : EquationGround Ω Sources)
  (hG : CompletedEquationGround G) (use : Use) (sourceQuery high : Bool) (ω : Ω)
local notation "ℰ" => experiment s hs G hG use sourceQuery high preparation
local notation "ℛ" => StateExperiment.supportHistory ℰ ω

/-- The release at 99 holds through the first question. No selection at
100 is presumed in obtaining the pulse on its strict prefix. -/
theorem question_native_focus
    (hω : (ℰ).own.data.toPhysicalNoiseData.Good ω)
    (hb : ∀ t ≤ horizon, ∀ c, |(ℛ).driver t c| ≤ innovationAllowance) :
    ∀ t ∈ Ico (0 : ℝ) 100, ∀ i, (ℛ).pulse t i = if i=event then 1 else 0 := by
  have hp := focus_pause s hs G hG use sourceQuery high ω
  have hD100 : delay ≤ (100 : ℝ) := by norm_num [delay,questionLength,epsilon]
  have hprev : ∀ k : ℕ, k<100 →
      (((ℛ).native 100 true).search k).event=some ((k : ℝ)*(ℛ).pause true,event) := by
    intro k hk
    have hkD : (k : ℝ)*(ℛ).pause true ≤ delay := by
      rw [hp,mul_one]
      have hk99 : (k : ℝ) ≤ 99 := by exact_mod_cast (show k≤99 by omega)
      exact hk99.trans delay_gt.le
    exact native_schedule_local_transfer ((ℛ).native delay true) ((ℛ).native 100 true)
      hD100 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) k _ event
      (delay_native_releases s hs G hG use sourceQuery high ω hω hb k hkD) hkD
  intro t ht i
  rw [physicalGlobal_native_focus_field (ℛ) 100 t ⟨ht.1,ht.2.le⟩]
  have hh := native_schedule_held_pulse ((ℛ).native 100 true) event hprev ht.1
    (by simpa only [hp,mul_one,Nat.cast_ofNat] using ht.2)
  rw [hh]
  simp [heldMode,eq_comm]

end
end MindFormal.RetellingSeparation.Symmetric
