import MindFormal.Example.AstraCarried.NativeContinuation
import MindFormal.Example.AstraCarried.ProbeCalendar
import MindFormal.Run.AstraCarried.Prefix
import MindFormal.Run.AstraCarried.Entrance

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}

theorem calendar_data (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω) :
    ((C.experiment hn P e he G hG H).supportHistory ω).data =
      canonicalPresenceData (mind N n hn P e).drift := rfl

theorem calendar_start (C : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (ω : Ω) :
    ((C.experiment hn P e he G hG H).supportHistory ω).start = plain N n := rfl

set_option maxHeartbeats 800000 in
-- Identifies two full native solutions on their common physical prefix.
/-- Alternative probes with the same earlier physical input have the
same actual full state through the cut, on the original Brownian ground.
This identifies the paid entrance event across a before/after read battery. -/
theorem calendar_prefix_state (C D : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (H : ℝ≥0) (c : HorizonTime (H : ℝ))
    (hinput : EqOn C.input D.input (Ico 0 (c : ℝ))) :
    ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc 0 (c : ℝ),
      ((C.experiment hn P e he G hG H).supportHistory ω).state t =
      ((D.experiment hn P e he G hG H).supportHistory ω).state t := by
  let E := C.experiment hn P e he G hG H
  let F := D.experiment hn P e he G hG H
  filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData,
    physicalBrownian_good_ae F.own.data.toPhysicalNoiseData,
    E.ownPath_constant (constantNoise N n hn P e),
    F.ownPath_constant (constantNoise N n hn P e)] with ω hE hF hownE hownF
  let R := E.supportHistory ω
  let S := F.supportHistory ω
  let A := R.toFinite H
  let B := S.toFinite H
  have hw : A.driver = B.driver := by
    ext t j
    change R.driver ⟨t,t.2.1⟩ j = S.driver ⟨t,t.2.1⟩ j
    calc
      _ = E.ownPath ⟨t,t.2.1⟩ ω j := E.own_driver_eq hE _ _
      _ = loadedSum ((constantNoise N n hn P e).matrix j) G.brownian
          ⟨t,t.2.1⟩ ω := hownE _ t.2.2 j
      _ = F.ownPath ⟨t,t.2.1⟩ ω j := (hownF _ t.2.2 j).symm
      _ = _ := (F.own_driver_eq hF _ _).symm
  exact global_prefix_state R S H c C.input D.input D.bound D.measurable
    D.bounded D.nonnegative hinput
    ((calendar_data D hn P he G hG H ω).trans (calendar_data C hn P he G hG H ω).symm)
    ((calendar_start D hn P he G hG H ω).trans (calendar_start C hn P he G hG H ω).symm) hw
    (native_fixed_solution C hn P he G hG H ω hE)
    (native_fixed_solution D hn P he G hG H ω hF)

theorem delayed_entrance_eq (C D : Calendar N) (hn : 1 ≤ n) (P : Parameters)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω (Sources N n))
    (hG : CompletedEquationGround G) (c h : ℝ≥0)
    (z : MindState (Fin N) n Unit Unit) (δ : ℝ) :
    entrance ((C.delayed c).experiment hn P e he G hG (c+h)) c z δ =ᵐ[G.μ]
      entrance ((D.delayed c).experiment hn P e he G hG (c+h)) c z δ := by
  have hp := calendar_prefix_state (C.delayed c) (D.delayed c) hn P he G hG (c+h)
    ⟨c,c.coe_nonneg,by simp⟩ (by
      intro t ht
      rw [C.delayed_before c ht.2.le,D.delayed_before c ht.2.le])
  filter_upwards [hp] with ω hω
  change (‖_ - z‖ < δ) = (‖_ - z‖ < δ)
  rw [hω c ⟨c.coe_nonneg,le_rfl⟩]

end
end MindFormal.AstraCarried
