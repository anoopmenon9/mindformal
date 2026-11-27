import MindFormal.Example.A617PaperConsumers.FormationNativeEvents

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

theorem received_C_return (ε td : ℝ) (stage : Fin 3) (w : Word)
    (t : ℝ) (h : FiniteActionHistory (Fin 6)) (hc : CReturn t h) :
    received ε td stage w (t, h) 2 = ε := by
  have hn : ¬ presented w t 2 := by
    intro hh
    have := presented_only_letters w t 2 hh
    norm_num at this
  norm_num [received, preparation, wordInput, hn, port, hc]

variable {Ω : Type*} [MeasurableSpace Ω]
    {B : EquationGround Ω Coord} {hB : CompletedEquationGround B}
    {stage : Fin 3} {w : Word} {ω : Ω} (Q : Tube B hB stage w ω)
local notation "G" => fixedPath B hB stage w ω
include Q

theorem native_act_returns {k : ℕ} {s t : ℝ} {i : Fin 6}
    (he : (((G).native horizon false).search k).event = some (s, i))
    (ht : t ∈ Icc (0 : ℝ) horizon) (hret : s ∈ Ioo (t - 1 / 20) t) :
    (G).input t 2 = deliveryAmplitude := by
  rw [Q.input t ht]
  apply received_C_return
  have hk : (actionPast t (nativeActionHistory ((G).native horizon false))).val k =
      (s, Sum.inl i) := by
    simp [actionPast, nativeActionHistory, he, hret.2]
  refine ⟨k, ⟨i, ?_⟩, ?_⟩
  · rw [hk]
  · simpa only [hk] using hret

theorem aperture_return (j : Fin w.1.val) :
    ∃ k s i t, s ∈ Icc (aperture j.val + 1 / 20) (aperture j.val + 1 / 4) ∧
      (((G).native horizon false).search k).event = some (s, i) ∧
      t ∈ Ioo s (aperture j.val + 3 / 10) ∧
      s ∈ Ioo (t - 1 / 20) t ∧ (G).input t 2 = deliveryAmplitude := by
  obtain ⟨k, s, i, hs, he⟩ := aperture_native_events Q j false
  have hab := aperture_bounds w j
  let t := s + 1 / 100
  have ht : t ∈ Ioo s (aperture j.val + 3 / 10) := by
    dsimp [t]
    constructor <;> linarith only [hs.2]
  have hret : s ∈ Ioo (t - 1 / 20) t := by
    dsimp [t]
    constructor <;> linarith
  refine ⟨k, s, i, t, hs, he, ht, hret, native_act_returns Q he ?_ hret⟩
  constructor
  · have ha : 0 ≤ aperture j.val :=
      (by norm_num [ready] : (0 : ℝ) ≤ ready).trans hab.1
    linarith only [ht.1, hs.1, ha]
  · exact ht.2.le.trans hab.2

end
end MindFormal.A617PaperConsumers.Formation
