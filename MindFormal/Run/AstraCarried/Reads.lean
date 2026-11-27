import MindFormal.Run.AstraCarried.Entrance
import MindFormal.Run.ActualScalarPaths

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ}
variable {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

def stateWindow (E : StateExperiment Ω N n T Λ J) (c h : ℝ) (ω : Ω) :
    C(HorizonTime h, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ (E.supportHistory ω).state (c + t), by fun_prop⟩

theorem stateWindow_measurable (E : StateExperiment Ω N n T Λ J) (c h : ℝ) :
    Measurable (stateWindow E c h) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro j
  exact frozen_coordinate_measurable E.own.data.toPhysicalNoiseData j (c + t)

def arrival (E : StateExperiment Ω N n T Λ J) (c h α : ℝ) (i : Fin N) : Set Ω :=
  {ω | ∃ t : HorizonTime h, α ≤ mindActivity (stateWindow E c h ω t) i}

theorem arrival_measurable (E : StateExperiment Ω N n T Λ J)
    (c h α : ℝ) (i : Fin N) : MeasurableSet (arrival E c h α i) := by
  apply scalarHit_measurable (x := fun ω ↦ pathCoordinate (stateWindow E c h ω) (.inr (.inl i)))
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact frozen_coordinate_measurable E.own.data.toPhysicalNoiseData (.inr (.inl i)) (c + t)

/-- One full-state event supports all simultaneous arrivals, exclusions
and retained reads on the window. It is Borel, including closed endpoints. -/
def within (E : StateExperiment Ω N n T Λ J) (c h : ℝ)
    (y : C(HorizonTime h, MindState (Fin N) n T Λ)) (R : ℝ) : Set Ω :=
  {ω | ∀ t, ‖stateWindow E c h ω t - y t‖ ≤ R}

theorem within_measurable (E : StateExperiment Ω N n T Λ J) (c h : ℝ)
    (y : C(HorizonTime h, MindState (Fin N) n T Λ)) (R : ℝ) :
    MeasurableSet (within E c h y R) := by
  have hc : IsClosed {x : C(HorizonTime h, MindState (Fin N) n T Λ) |
      ∀ t, ‖x t - y t‖ ≤ R} := by
    rw [show {x : C(HorizonTime h, MindState (Fin N) n T Λ) | ∀ t, ‖x t - y t‖ ≤ R} =
      ⋂ t, {x | ‖x t - y t‖ ≤ R} by ext; simp]
    exact isClosed_iInter fun t ↦ isClosed_le (by fun_prop) continuous_const
  exact hc.measurableSet.preimage (stateWindow_measurable E c h)

theorem within_activity (E : StateExperiment Ω N n T Λ J) (c h : ℝ)
    (y : C(HorizonTime h, MindState (Fin N) n T Λ)) (R : ℝ) {ω : Ω}
    (hω : ω ∈ within E c h y R) (t : HorizonTime h) (i : Fin N) :
    |mindActivity (stateWindow E c h ω t) i - mindActivity (y t) i| ≤ R :=
  (norm_le_pi_norm (stateWindow E c h ω t - y t) (.inr (.inl i))).trans (hω t)

theorem arrival_of_within (E : StateExperiment Ω N n T Λ J) (c h α : ℝ)
    (y : C(HorizonTime h, MindState (Fin N) n T Λ)) (R : ℝ) (i : Fin N)
    (hit : ∃ t, α + R ≤ mindActivity (y t) i) :
    within E c h y R ⊆ arrival E c h α i := by
  rintro ω hω
  obtain ⟨t, ht⟩ := hit
  refine ⟨t, ?_⟩
  have hh := abs_le.mp (within_activity E c h y R hω t i)
  linarith

theorem not_arrival_of_within (E : StateExperiment Ω N n T Λ J) (c h α : ℝ)
    (y : C(HorizonTime h, MindState (Fin N) n T Λ)) (R : ℝ) (i : Fin N)
    (low : ∀ t, mindActivity (y t) i + R < α) :
    within E c h y R ⊆ (arrival E c h α i)ᶜ := by
  rintro ω hω ⟨t, ht⟩
  have hh := abs_le.mp (within_activity E c h y R hω t i)
  linarith [low t]

/-- Simultaneous retention is one event on one path over the complete
closed holding interval. No product of marginal hit probabilities is used. -/
def holding (E : StateExperiment Ω N n T Λ J) (c h l α : ℝ)
    (S : Finset (Fin N)) : Set Ω :=
  {ω | ∀ t : HorizonTime h, l ≤ (t : ℝ) → ∀ i ∈ S,
    α ≤ mindActivity (stateWindow E c h ω t) i}

theorem holding_measurable (E : StateExperiment Ω N n T Λ J) (c h l α : ℝ)
    (S : Finset (Fin N)) : MeasurableSet (holding E c h l α S) := by
  have hc : IsClosed {x : C(HorizonTime h, MindState (Fin N) n T Λ) |
      ∀ t : HorizonTime h, l ≤ (t : ℝ) → ∀ i ∈ S, α ≤ mindActivity (x t) i} := by
    rw [show {x : C(HorizonTime h, MindState (Fin N) n T Λ) |
        ∀ t : HorizonTime h, l ≤ (t : ℝ) → ∀ i ∈ S, α ≤ mindActivity (x t) i} =
      ⋂ (t : HorizonTime h) (_ : l ≤ (t : ℝ)) (i : Fin N) (_ : i ∈ S),
        {x | α ≤ mindActivity (x t) i} by ext; simp]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (by unfold mindActivity; fun_prop)
  exact hc.measurableSet.preimage (stateWindow_measurable E c h)

theorem holding_of_within (E : StateExperiment Ω N n T Λ J) (c h l α : ℝ)
    (y : C(HorizonTime h, MindState (Fin N) n T Λ)) (R : ℝ) (S : Finset (Fin N))
    (high : ∀ t : HorizonTime h, l ≤ (t : ℝ) → ∀ i ∈ S,
      α + R ≤ mindActivity (y t) i) :
    within E c h y R ⊆ holding E c h l α S := by
  intro ω hω t ht i hi
  have hh := abs_le.mp (within_activity E c h y R hω t i)
  have hr := high t ht i hi
  linarith

end
end MindFormal.AstraCarried
