import MindFormal.Example.TaskPreparations.SourceFields
import MindFormal.Example.ReasoningPreparations.OddPool
import MindFormal.Example.TaskPreparations.ActivityTransfer
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ReasoningPreparations
noncomputable section
open Set MeasureTheory MindFormal.TaskPreparations
open scoped BigOperators NNReal

/-- Native activity and complete signed read estimates on the odd-number
bank's one-unit calendar. Every bank and all returned input remain moving. -/
theorem odd_activity_path {core : ℕ} (hN : core + 2 ≤ 15)
    (W : Fin (core + 2) → Fin (core + 2) → ℚ) (x r : Fin (core + 2) → ℚ)
    (bar pause : ℚ) (outputs : Fin (core + 2) → Bool)
    (hD : (data core W 0 x r tinyQ (2 * tinyQ) bar pause outputs).Admissible)
    {Ω : Type*} [MeasurableSpace Ω]
    (E : StateExperiment Ω (core + 2) 2 Unit Unit (Coord (core + 2)))
    (hmind : E.mind = mind (data core W 0 x r tinyQ (2 * tinyQ) bar pause outputs) hD)
    (ω : Ω) (hω : E.own.data.toPhysicalNoiseData.Good ω)
    (hstart : (E.start.state ω).val =
      fun c ↦ ((data core W 0 x r tinyQ (2 * tinyQ) bar pause outputs).start c : ℝ))
    (hcaps : ∀ t ∈ Icc (0 : ℝ) 1,
      InCorridorBox (E.start.state ω).val 2 2 (10000 * tiny) (401 * tiny)
        ((E.supportHistory ω).state t))
    (hξ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, |(E.supportHistory ω).driver t.toNNReal c| ≤ tiny)
    (U : Fin (core + 2) → ℝ) (X T : ℝ → Fin (core + 2) → ℝ)
    (hU : ∑ i, U i = 90) (hcolumns : ∀ j, ∑ i, (W i j : ℝ) = 0)
    (hrows : ∀ i, ∑ j, |(W i j : ℝ)| ≤ 350)
    (hcX : Continuous X) (hcT : Continuous T)
    (hX0 : ∀ i, X 0 i = (x i : ℝ))
    (hODE : ∀ i t, HasDerivAt (fun s ↦ X s i) (T t i - X t i) t)
    (hbranch : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      (U i = 0 ∧ ∀ j, (W i j : ℝ) = 0) ∨ 1 ≤ U i + ∑ j, (W i j : ℝ) * X t j)
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      referenceTarget U (fun i j ↦ (W i j : ℝ)) (X t) i = T t i)
    (hworld : ∀ h, ChronologicalHistory h → ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i, strictPastInput E.world.world t h ω i ∈ Icc (0 : ℝ) 100) ∧
      (∀ i, |strictPastInput E.world.world t h ω i - U i| ≤ 2 * tiny)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mindActivity ((E.supportHistory ω).state t) - X t‖ < 1 / 10 ^ 55 ∧
      ∀ i, |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i - X t i| <
        1 / 10 ^ 50 := by
  let G := E.supportHistory ω
  have hx0 : mindActivity (G.state 0) = X 0 := by
    have hs0 : G.state 0 = (E.start.state ω).val := physicalGlobal_state_zero G
    rw [hs0, hstart]
    funext i
    exact (hX0 i).symm
  have hν : G.data.activity.ν = 1 := by
    change E.mind.drift.activity.ν = 1
    rw [hmind]
    norm_num [mind, EquationInstance.drift, RationalMind.toInstance, data]
  have ha := activity_transfer_until G X T hcX hcT hODE hx0 hν (H:=1) (by norm_num)
    (fun t ht i ↦ hξ t ht (.inr (.inl i))) (by
      intro t ht htube i
      have hi := actual_input_property E hω ht.1
        (fun u ↦ (∀ j, u j ∈ Icc (0 : ℝ) 100) ∧ (∀ j, |u j - U j| ≤ 2 * tiny))
        (fun h hh ↦ hworld h hh t ht)
      have hb := hcaps t ht
      have hw (j k) : |mindRelation (G.state t) j k - (W j k : ℝ)| ≤ 10000 * tiny := by
        have hh := hb.2.2.1 j k
        rw [hstart] at hh
        exact hh
      have he := odd_target_in_tube hN U (G.input t) (G.pulse t) (mindActivity (G.state t))
        (X t) (fun j ↦ mindTrace (G.state t) j ()) (mindValue (G.state t))
        (mindRelation (G.state t)) (fun j k ↦ (W j k : ℝ)) hi.1 (G.pulse_mem t)
        (fun j ↦ by rw [abs_of_nonneg (hb.1 j).1]; exact (hb.1 j).2)
        (fun j ↦ by rw [abs_of_nonneg (hb.2.1 j ()).1]; exact (hb.2.1 j ()).2)
        hi.2 hw hU hcolumns hrows htube (hbranch t ht) i
      rw [hT t ht] at he
      change |normalizedTarget E.mind.drift.activity.σ E.mind.drift.activity.g
        (assembledInputs E.mind.drift (G.input t) (G.pulse t) (G.state t)) i - T t i| ≤ _
      rw [hmind, table_target]
      exact he)
  intro t ht
  refine ⟨ha t ht, fun i ↦ ?_⟩
  have hx : |mindActivity (G.state t) i - X t i| < 1 / 10 ^ 55 :=
    (norm_le_pi_norm (mindActivity (G.state t) - X t) i).trans_lt (ha t ht)
  have hv (b : Fin 2) : |mindValue (G.state t) i b ()| ≤ 401 * tiny := by
    have hh := (hcaps t ht).2.2.2 i b ()
    rw [hstart] at hh
    simpa [data, mindValue] using hh
  have heq : G.reads.scores false (G.realPath t) i =
      mindActivity (G.state t) i + mindValue (G.state t) i 0 () - mindValue (G.state t) i 1 () := by
    change E.mind.reads.scores false (G.realPath t) i = _
    rw [hmind, table_output]
    rfl
  rw [heq]
  have he := abs_add_le (mindActivity (G.state t) i - X t i)
    (mindValue (G.state t) i 0 () - mindValue (G.state t) i 1 ())
  have hv' := (abs_sub _ _).trans (add_le_add (hv 0) (hv 1))
  have hb : (1/10^55:ℝ)+2*(401*tiny)<1/10^50 := by norm_num [tiny]
  have hid : mindActivity (G.state t) i + mindValue (G.state t) i 0 () -
      mindValue (G.state t) i 1 () - X t i =
      (mindActivity (G.state t) i - X t i) +
        (mindValue (G.state t) i 0 () - mindValue (G.state t) i 1 ()) := by ring
  rw [hid]
  linarith

end
end MindFormal.ReasoningPreparations
