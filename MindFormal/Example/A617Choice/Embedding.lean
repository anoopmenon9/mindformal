import MindFormal.Example.A617Choice.Calibration
import MindFormal.Run.A617Choice.ShortContinuation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem initial_supports {N : ℕ} (P : Parameters N) (convex activityOnly : Bool)
    (X : PhysicalState N 2 Unit Unit) (u q z : Fin N → ℝ)
    (hW : ∀ i j, mindRelation X.val i j = 0) (hz : ∀ i, 0 < z i)
    (hcal : ∀ i, drive P.a (u i) (q i) (mindValue X.val i) +
      P.a * mindTrace X.val i () = z i) :
    assembledInputs (mind P convex activityOnly).drift u q X.val = z := by
  funext i
  simp only [assembledInputs, rawInput, EquationInstance.drift, mind, hW,
    zero_mul, Finset.sum_const_zero, add_zero]
  change max (drive P.a (u i) (q i) (mindValue X.val i) +
    P.a * mindTrace X.val i ()) 0 = z i
  rw [hcal i, max_eq_left (hz i).le]

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- The DW1.9 received-input construction realizes every finite positive
complete support vector at the specified native initial focus mode. Both
initial native events, their causal return and the entire continuing path
are constructed. Only the finite initial guard/score tests are premises.
Those tests contain no probability, path enclosure, writer balance or
native answer. Epsilon can be smaller than any specified positive limit. -/
theorem source_embedding (hN : 2 ≤ N) (activity : ActivityParameters)
    (z : Fin N → ℝ) (hz : ∀ i, 0 < z i) (X : PhysicalState N 2 Unit Unit)
    (hW : ∀ i j, mindRelation X.val i j = 0) (convex activityOnly : Bool)
    (focus act : Fin N)
    (hf : NativeWinner
      ((mind (parameters N hN (show (0 : ℝ) < 1 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)) convex activityOnly).reads.guards true X)
      ((mind (parameters N hN (show (0 : ℝ) < 1 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)) convex activityOnly).reads.scores true X) focus)
    (ha : NativeWinner
      ((mind (parameters N hN (show (0 : ℝ) < 1 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)) convex activityOnly).reads.guards false X)
      ((mind (parameters N hN (show (0 : ℝ) < 1 by norm_num)
        (show (0 : ℝ) < 1 by norm_num)) convex activityOnly).reads.scores false X) act)
    {s limit : ℝ} (hs : 0 < s) (hlimit : 0 < limit)
    (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G) :
    ∃ e : ℝ, ∃ he : 0 < e, e < limit ∧ ∃ u : Fin N → ℝ, ∃ hu : 0 ≤ u,
      (∀ i, 0 < u i) ∧
      let P := {parameters N hN he hs with activity := activity}
      let E := experiment P convex activityOnly X u hu G hG
      (∀ᵐ ω ∂G.μ, (E.supportHistory ω).J 0 = z) ∧
      (∀ ω (H : ℝ≥0),
        (((E.supportHistory ω).native H true).search 0).event = some (0, focus) ∧
        (((E.supportHistory ω).native H false).search 0).event = some (0, act)) ∧
      (∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        (E.supportHistory ω).input t act = u act + e) ∧
      (∀ {r ε : ℝ}, 0 < r → 0 < ε →
        ∃ H : ℝ≥0, 0 < H ∧ H ≤ 1 ∧ ∃ good : Set Ω,
          MeasurableSet good ∧ 1 - ε ≤ G.μ.real good ∧
          ∀ ω ∈ good, ∀ t : ℝ≥0, t ≤ H → ‖(E.supportHistory ω).state t - X.val‖ < r) := by
  have hr : 0 ≤ fun i ↦ mindTrace X.val i () := fun i ↦ X.property.2 i ()
  have hq (i : Fin N) : heldMode (some focus) i ∈ ({0, 1} : Set ℝ) := by
    by_cases hi : focus = i <;> simp [heldMode, hi]
  obtain ⟨e, he, helimit, u, hu, hcal⟩ := finite_received_calibration z _ hz hr
    (mindValue X.val) (heldMode (some focus)) hq hlimit
  have hu' : 0 ≤ u := fun i ↦ (hu i).le
  let P := {parameters N hN he hs with activity := activity}
  let E := experiment P convex activityOnly X u hu' G hG
  have hf' : NativeWinner ((mind P convex activityOnly).reads.guards true X)
      ((mind P convex activityOnly).reads.scores true X) focus := hf
  have ha' : NativeWinner ((mind P convex activityOnly).reads.guards false X)
      ((mind P convex activityOnly).reads.scores false X) act := ha
  refine ⟨e, he, helimit, u, hu', hu, ?_, ?_, ?_, ?_⟩
  · filter_upwards [physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hg
    have hin := initial_supports P convex activityOnly X u (heldMode (some focus)) z hW hz hcal
    change assembledInputs _ _ _ _ = z
    rw [own_input_zero P convex activityOnly X u hu' G hG ω hg,
      own_initial_pulse P convex activityOnly X u hu' G hG focus hf' ω,
      own_start P convex activityOnly X u hu' G hG ω]
    exact hin
  · intro ω H
    exact ⟨own_initial_event P convex activityOnly X u hu' G hG true focus hf' ω H,
      own_initial_event P convex activityOnly X u hu' G hG false act ha' ω H⟩
  · filter_upwards [own_return_changes P convex activityOnly X u hu' G hG act ha']
      with ω h t ht hT
    exact h t ht hT hT
  · intro r ε hr hε
    exact native_short_continuation E X.val
      (own_start P convex activityOnly X u hu' G hG) hr hε

end
end MindFormal.A617Choice.DescriptionFamily
