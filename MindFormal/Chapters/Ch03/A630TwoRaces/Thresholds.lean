import MindFormal.Run.A630TwoRaces.CausalClocks
import MindTag
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set

variable {H : ℝ} {N : ℕ} {E : Type*} [TopologicalSpace E]

def outputGuard (O : C(E, Fin N → ℝ)) (mask : Fin N → Bool) (bar : ℝ) :
    C(E, Fin N → ℝ) := ⟨fun z i ↦ if mask i then O z i - bar else -1, by
  apply continuous_pi
  intro i
  cases mask i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop⟩

def focusGuard (x Y : C(E, Fin N → ℝ)) (α ι : ℝ) : C(E, Fin N → ℝ) :=
  ⟨fun z i ↦ min (x z i - α) (Y z i - ι), by fun_prop⟩

/-- 03.20.37. P: the native first action of a causal two-clock response.
H: empty entering records and the same prescribed-history response to the
coupled pre-action stream and original innovations; only omega is raised.
C: the new first action is no earlier. Both endogenous records are
constructed, and agreement before the relevant first hit is derived by
the earliest differing native event, rather than supplied as a path premise.
The conclusion orders times only, including absence as infinity. -/
@[clause "03.20" 37]
theorem result_03_20_37_L633 (F : CoupledFlow H N E)
    (O : C(E, Fin N → ℝ)) (mask : Fin N → Bool) {ω ω' : ℝ}
    (hω : ω ≤ ω') (hguard : F.guard false = outputGuard O mask ω) :
    nativeFirstTime F false ≤ nativeFirstTime
      (alterClock F false (F.pause false) (F.pause_pos false)
        (outputGuard O mask ω') (F.score false)) false := by
  apply nativeFirstTime_mono
  intro z i hi
  rw [hguard]
  cases hm : mask i <;> simp only [outputGuard, ContinuousMap.coe_mk, hm,
    Bool.false_eq_true, ite_false, ite_true] at hi ⊢ <;> linarith

/-- 03.20.38. P: the corresponding native focus comparison. H: a common
causal response before first focus, empty entering records, the actual joint
awareness/attention guard and a raised attention bar. C: first focus is
delayed or preserved, with all intervening action feedback and native
records retained; no claim about its label or the other clock is made. -/
@[clause "03.20" 38]
theorem result_03_20_38_L633 (F : CoupledFlow H N E)
    (x Y : C(E, Fin N → ℝ)) (α : ℝ) {ι ι' : ℝ} (hι : ι ≤ ι')
    (hguard : F.guard true = focusGuard x Y α ι) :
    nativeFirstTime F true ≤ nativeFirstTime
      (alterClock F true (F.pause true) (F.pause_pos true)
        (focusGuard x Y α ι') (F.score true)) true := by
  apply nativeFirstTime_mono
  intro z i hi
  rw [hguard]
  change 0 ≤ min (x z i - α) (Y z i - ι') at hi
  change 0 ≤ min (x z i - α) (Y z i - ι)
  exact le_min (le_min_iff.mp hi).1 (by linarith [(le_min_iff.mp hi).2])

/-- 03.20.39. P: the same native focus comparison. H: a raised awareness
bar, fixed attention bar, empty records and the same causal coupled stream
and original innovations before focus. C: the first focus cannot advance.
The continuous minimum retains awareness entry and simultaneous events. -/
@[clause "03.20" 39]
theorem result_03_20_39_L633 (F : CoupledFlow H N E)
    (x Y : C(E, Fin N → ℝ)) (ι : ℝ) {α α' : ℝ} (hα : α ≤ α')
    (hguard : F.guard true = focusGuard x Y α ι) :
    nativeFirstTime F true ≤ nativeFirstTime
      (alterClock F true (F.pause true) (F.pause_pos true)
        (focusGuard x Y α' ι) (F.score true)) true := by
  apply nativeFirstTime_mono
  intro z i hi
  rw [hguard]
  change 0 ≤ min (x z i - α') (Y z i - ι) at hi
  change 0 ≤ min (x z i - α) (Y z i - ι)
  exact le_min (by linarith [(le_min_iff.mp hi).1]) (le_min_iff.mp hi).2

/-- 03.20.43. P: native first action with empty entering event records.
H: all causal response data and guards/scores fixed, arbitrary positive
action refractory durations. C: their first action times agree, because
the action refractory interval begins only after that first act. The
endogenous pre-act agreement is proved rather than assumed. -/
@[clause "03.20" 43]
theorem result_03_20_43_L633 (F : CoupledFlow H N E) (θ : ℝ) (hθ : 0 < θ) :
    nativeFirstTime (alterClock F false θ hθ (F.guard false) (F.score false)) false =
      nativeFirstTime F false ∧
    nativeFirstEvent (alterClock F false θ hθ (F.guard false) (F.score false)) false =
      nativeFirstEvent F false :=
  ⟨nativeFirstTime_pause F false θ hθ, nativeFirstEvent_pause F false θ hθ⟩

end
end MindFormal.A630TwoRaces
