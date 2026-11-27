import MindFormal.Run.A699Shared.ConstantNative
import MindFormal.Run.GroupsWorld.PhysicalNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld GivenCompleteHistory
open scoped NNReal

variable {N n : ℕ} {V Λ J : Type*} [Fintype V] [Fintype Λ]

def regularTarget (I : EquationInstance N n V Λ J)
    (z : MindArguments (Fin N) n V Λ) (i : Fin N) : ℝ :=
  normalizedTarget I.activity.σ I.activity.g
    (assembledInputs (extendMindData I.drift) z.1 z.2.1 z.2.2) i

theorem regularTarget_continuous {I : EquationInstance N n V Λ J}
    (hI : HSInstanceAdmission I) : Continuous (regularTarget I) := by
  have hd := (assembledDrift_localLipschitz (extendMindData I.drift)
    (extendMindData_regular I.drift hI.physical_regular)).continuous
  apply continuous_pi
  intro i
  have he : (fun z : MindArguments (Fin N) n V Λ ↦ regularTarget I z i) =
      fun z ↦ assembledDrift (extendMindData I.drift) z.1 z.2.1 z.2.2 (.inr (.inl i)) /
        I.activity.ν + mindActivity z.2.2 i := by
    funext z
    change regularTarget I z i =
      I.activity.ν * (regularTarget I z i - mindActivity z.2.2 i) / I.activity.ν +
        mindActivity z.2.2 i
    field_simp [ne_of_gt I.activity.ν_pos]
    ring
  rw [he]
  exact (((continuous_apply (.inr (.inl i))).comp hd).div_const I.activity.ν).add
    ((continuous_apply (.inr (.inl i))).comp (continuous_snd.comp continuous_snd))

omit [Fintype V] in
theorem regularTarget_bounds (I : EquationInstance N n V Λ J)
    (z : MindArguments (Fin N) n V Λ) (i : Fin N) :
    0 ≤ regularTarget I z i ∧ regularTarget I z i ≤ 1 := by
  have hb := assembledTarget_bounds (extendMindData I.drift) z.1 z.2.1 z.2.2 i
  exact ⟨hb.1, hb.2.le.trans (by have := I.activity.g_pos; change 1 - I.activity.g ≤ 1; linarith)⟩

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {Ns ns : A → ℕ} {Vs Λs : A → Type*} [∀ a, Fintype (Vs a)] [∀ a, Fintype (Λs a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := Ns) (n := ns) (V := Vs) (Λ := Λs) hB)

/-- Globally bounded progressive version of the full native target. The
extension changes only primitive reads outside the physical domain and
equals the original target on one event for all times. Signed relations,
values, input, focus and all continuing writers are retained. -/
def nativeBoundedTarget (a : A) (t : ℝ≥0) (ω : Ω) : Fin (Ns a) → ℝ :=
  regularTarget (E.observed.member a)
    (E.observed.input t ω a, E.observed.rawMode t ω a, E.observed.path a t ω)

theorem nativeBoundedTarget_progressive (a : A) :
    Progressive ℱ (nativeBoundedTarget E a) := by
  intro H
  have hi := (E.observed.input_progressive H).measurable
  have hq := (E.observed.rawMode_progressive H).measurable
  have hs := ((E.observed.adapted a).isStronglyProgressive_of_continuous
    (E.observed.continuous a)).isProgressive H
  have hf := (regularTarget_continuous (E.admitted a)).measurable
  let : MeasurableSpace Ω := ℱ H
  exact (hf.comp
    (((measurable_pi_apply a).comp hi).prodMk
      (((measurable_pi_apply a).comp hq).prodMk hs))).stronglyMeasurable

theorem nativeBoundedTarget_bounds (a : A) (t : ℝ≥0) (ω : Ω) (i : Fin (Ns a)) :
    0 ≤ nativeBoundedTarget E a t ω i ∧ nativeBoundedTarget E a t ω i ≤ 1 :=
  regularTarget_bounds _ _ _

theorem nativeBoundedTarget_original (a : A) :
    ∀ᵐ ω ∂μ, ∀ t i, nativeBoundedTarget E a t ω i = target E.observed a t ω i := by
  filter_upwards [E.observed.physical] with ω hp t i
  unfold nativeBoundedTarget regularTarget target support
  rw [extendMindData_inputs_eq _ _ _ _ (E.observed.input_nonnegative t ω a)
    (E.observed.rawMode_binary t ω a) (hp a t).2]

end
end MindFormal.A699Shared
