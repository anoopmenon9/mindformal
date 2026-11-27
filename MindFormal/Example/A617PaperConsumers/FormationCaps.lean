import MindFormal.Example.A617PaperConsumers.FormationNoise
import MindFormal.Run.A595Carried.Trace
import MindFormal.Run.RestartedBounds
import MindFormal.Tools.A617PaperConsumers.Contraction

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    (ε noise : ℝ) (hε : 0 < ε) (hs : 0 < noise)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (W : ConstructedWorld (mind ε noise) B) (ω : Ω)
local notation "E" => experimentWorld ε noise hε hs B hB horizon W
local notation "G" => StateExperiment.supportHistory
  (experimentWorld ε noise hε hs B hB horizon W) ω

theorem physical_constants :
    (G).data.activity.ν = 100 ∧ (G).data.activity.σ = 1 ∧
    (G).data.activity.g = 1 / 10 ∧ (G).data.rate () = 10 ∧ (G).data.β = 99 / 100 := by
  have hd : (G).data = canonicalPresenceData (mind ε noise).drift := rfl
  rw [hd]
  norm_num [canonicalPresenceData, mind, base, RationalMind.toInstance, EquationInstance.drift]

theorem initial_x (i : Fin 6) : mindActivity ((G).state 0) i = 0 := by
  rw [physicalGlobal_state_zero]
  change ((0 : ℚ) : ℝ) = 0
  norm_num

theorem initial_r (i : Fin 6) : mindTrace ((G).state 0) i () = 0 := by
  rw [physicalGlobal_state_zero]
  change ((0 : ℚ) : ℝ) = 0
  norm_num

theorem initial_v (i : Fin 6) (b : Fin 2) : mindValue ((G).state 0) i b () = 0 := by
  rw [physicalGlobal_state_zero]
  change ((0 : ℚ) : ℝ) = 0
  norm_num

theorem initial_W (i j : Fin 6) :
    mindRelation ((G).state 0) i j = (initialRelation i j : ℝ) := by
  rw [physicalGlobal_state_zero]
  rfl

theorem actual_gain_bounds (t : ℝ) :
    1 / 100 ≤ (G).gain t ∧ (G).gain t ≤ (1 + ε) / 100 := by
  exact gain_bounds hε.le _ (fun _ _ ↦ abs_nonneg _)

/-- The universal target ceiling bounds every actual activity and D4 trace,
without assuming any enclosure on the signed relation and value writers. -/
theorem activity_trace_caps {t b X : ℝ} (hb : 0 ≤ b)
    (hX : 9 / 10 + 2 * b ≤ X)
    (hnoise : ∀ r ∈ Icc 0 t, ∀ i,
      |(G).driver r.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ r ∈ Icc 0 t, ∀ i,
      (0 ≤ mindActivity ((G).state r) i ∧ mindActivity ((G).state r) i ≤ X) ∧
      (0 ≤ mindTrace ((G).state r) i () ∧ mindTrace ((G).state r) i () ≤ X) := by
  have hX0 : 0 ≤ X := by linarith
  have hx : ∀ r ∈ Icc 0 t, ∀ i, mindActivity ((G).state r) i ≤ X := by
    intro r hr i
    have hn := (G).activity_near_targetConv i (fun s hsr ↦ hnoise s hsr i) r hr
    have hc := (G).targetConv_le i hr.1
    rw [(physical_constants ε noise hε hs B hB W ω).2.2.1,
      initial_x ε noise hε hs B hB W ω i] at hc
    norm_num at hc
    linarith [(abs_le.mp hn).2]
  intro r hr i
  exact ⟨⟨((G).realPath r).property.1 i, hx r hr i⟩,
    ⟨((G).realPath r).property.2 i (), (G).trace_le hr.1 le_rfl
      (fun j l ↦ by cases l; rw [initial_r ε noise hε hs B hB W ω j]; exact hX0)
      (fun s hsr ↦ hx s ⟨hsr.1, hsr.2.trans hr.2⟩) i ()⟩⟩

end
end MindFormal.A617PaperConsumers.Formation
