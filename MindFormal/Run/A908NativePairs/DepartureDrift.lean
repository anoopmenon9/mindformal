import MindFormal.Equations.CompanionNoisePilot.Completion
import MindFormal.Tools.A908NativePairs.DepartureScalars
set_option linter.style.header false

/-! 04.12 (7): the declared completion (D) at a=1/100, γ=4159/1375,
g=1/5 and gain m, attended at zero input. Its complete assembled I, II,
III and D4 drift equals the scalar drift of DepartureScalars, every
coordinate, on the box of radius 1/200; II, III and D4 everywhere. -/

namespace MindFormal.A908NativePairs
noncomputable section
open MindFormal.CompanionNoisePilot

/-- The completed identity-response departure subclass (D) with (7). -/
abbrev depData (m : ℝ) : MindDriftData (Fin 1) 2 Unit Unit :=
  pilotData 0 (1 / 100) m (4159 / 1375) (1 / 5) (by norm_num) (by norm_num)

abbrev depW (s : MindState (Fin 1) 2 Unit Unit) : ℝ := mindRelation s 0 0
abbrev depX (s : MindState (Fin 1) 2 Unit Unit) : ℝ := mindActivity s 0
abbrev depV (s : MindState (Fin 1) 2 Unit Unit) (h : Fin 2) : ℝ := mindValue s 0 h ()
abbrev depR (s : MindState (Fin 1) 2 Unit Unit) : ℝ := mindTrace s 0 ()

@[simp] theorem depW_apply (s : MindState (Fin 1) 2 Unit Unit) : depW s = s (.inl (0, 0)) := rfl
@[simp] theorem depX_apply (s : MindState (Fin 1) 2 Unit Unit) : depX s = s (.inr (.inl 0)) := rfl
@[simp] theorem depV_apply (s : MindState (Fin 1) 2 Unit Unit) (h : Fin 2) :
    depV s h = s (.inr (.inr (.inl (0, h, ())))) := rfl
@[simp] theorem depR_apply (s : MindState (Fin 1) 2 Unit Unit) :
    depR s = s (.inr (.inr (.inr (0, ())))) := rfl

/-- A state lies in the sup box of radius 1/200 around the equilibrium. -/
def DepState (s : MindState (Fin 1) 2 Unit Unit) : Prop :=
  DepBox (depW s) (depX s) (depV s 0) (depV s 1) (depR s)

theorem dep_drift_W (m : ℝ) (s : MindState (Fin 1) 2 Unit Unit) :
    assembledDrift (depData m) 0 (fun _ ↦ 1) s (.inl (0, 0)) =
      depFW m (depW s) (depX s) (depR s) := by
  rw [pilot_one_relation]; unfold depFW; ring

theorem dep_drift_v (m : ℝ) (s : MindState (Fin 1) 2 Unit Unit) (h : Fin 2) :
    assembledDrift (depData m) 0 (fun _ ↦ 1) s (.inr (.inr (.inl (0, h, ())))) =
      depFv (depX s) (depR s) (depV s h) := by
  rw [pilot_one_value]; unfold depFv; ring

theorem dep_drift_r (m : ℝ) (s : MindState (Fin 1) 2 Unit Unit) :
    assembledDrift (depData m) 0 (fun _ ↦ 1) s (.inr (.inr (.inr (0, ())))) =
      depFr (depX s) (depR s) := by
  simp [assembledDrift, pilotData, depFr]

/-- On the box both positive branches of I are active: the raw input
exceeds 1/4, so the target is I/(1+I)-g. -/
theorem dep_drift_x (m : ℝ) {s : MindState (Fin 1) 2 Unit Unit} (B : DepState s) :
    assembledDrift (depData m) 0 (fun _ ↦ 1) s (.inr (.inl 0)) =
      depFx (depW s) (depX s) (depR s) := by
  have hI := depInput_pos B.W B.x B.r
  have hraw : assembledInputs (depData m) 0 (fun _ ↦ 1) s 0
      = depInput (depW s) (depX s) (depR s) := by
    rw [pilot_raw_zero]
    simp only [Fin.sum_univ_one, mul_one]
    unfold depInput at hI ⊢
    rw [max_eq_left (by linarith)]
  have hfrac : 1 / 5 < depInput (depW s) (depX s) (depR s) /
      (1 + depInput (depW s) (depX s) (depR s)) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, normalizedTarget, pool,
    Fin.sum_univ_one]
  rw [hraw]
  simp only [pilotData, pilotActivity]
  rw [max_eq_left (by linarith)]
  unfold depFx
  ring

end
end MindFormal.A908NativePairs
