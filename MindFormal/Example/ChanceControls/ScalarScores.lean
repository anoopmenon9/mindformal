import MindFormal.Example.ChanceControls.QueryScores
import MindFormal.Tools.ChanceControls.Scalar
set_option linter.style.header false

/-! Calibration of the separately prepared additive route from its
actual input and entering relations, followed by the same native score
comparison. The other activities and banks remain in the run. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal

theorem scalar_input (p : Plan) (j : Trial) (s : MindState Content 2 Unit Unit) :
    idealInputs 3 (support p j true) s = referenceInputs 3 p j 0 := by
  ext i
  simp [idealInputs, referenceInputs, chi, chiQ]

theorem scalar_calibration (p : Plan) (j : Trial) (q : Fin 3)
    (hq : pair p j = q.castAdd 7) (s : MindState Content 2 Unit Unit) (i : Fin 2) :
    normalizedTarget (3/5) (1/10) (idealInputs 3 (support p j true) s)
      (command (position (side p j) i)) = Arithmetic.scalarTarget q i := by
  rw [scalar_input, reference_targets, hq, (critical_table q).2.1,
    (critical_table q).2.2.1, (critical_table q).2.2.2]
  norm_num [chi, chiQ, Arithmetic.scalarTarget, Arithmetic.controlPool]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG 3 p) ω

theorem scalar_query_target (hω : GoodRun G hG 3 p ω)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j) (queryStart j + 1)) (i : Fin 2) :
    |(R).target (command (position (side p j) i)) t-Arithmetic.scalarTarget q i| ≤ 1/10^12 := by
  have he := target_error G hG 3 p ω hω
    (trial_horizon j ⟨by dsimp [queryStart] at *; linarith [ht.1], ht.2⟩)
    (command (position (side p j) i))
  rw [displayed_query p j ht, scalar_calibration p j q hq _ i] at he
  exact he

theorem scalar_query_score (hω : GoodRun G hG 3 p ω)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) {t : ℝ}
    (ht : t ∈ Icc (queryStart j) (queryStart j + 1)) (i : Fin 2) :
    |(R).reads.scores false ((R).realPath t) (command (position (side p j) i))-
      referenceActivity 1 (Arithmetic.scalarTarget q i) 0 (t-queryStart j)| ≤
      Arithmetic.scoreAllowance := by
  have haH := trial_horizon j (t := queryStart j)
    ⟨by dsimp [queryStart]; linarith, by linarith⟩
  have htH := trial_horizon j ⟨by dsimp [queryStart] at *; linarith [ht.1], ht.2⟩
  have hi := query_initial G hG 3 p ω hω j (position (side p j) i)
  have hx0 := ((R).realPath (queryStart j)).property.1 (command (position (side p j) i))
  change 0 ≤ mindActivity ((R).state (queryStart j)) (command (position (side p j) i)) at hx0
  have herr := ContractCompletion.reflected_error (R) (command (position (side p j) i))
    (x₀ := 0) (c := Arithmetic.scalarTarget q i) haH.1 ht.1
    (by linarith [(Arithmetic.scalar_bounds q i).1]) (by norm_num : (0 : ℝ) ≤ 1/10^10)
    (by norm_num : (0 : ℝ) ≤ 1/10^12) (by norm_num [allowance] : 0 ≤ 2*allowance)
    (by simpa only [sub_zero, abs_of_nonneg hx0] using hi)
    (fun s hs ↦ scalar_query_target G hG p ω hω j q hq ⟨hs.1, hs.2.trans ht.2⟩ i)
    (fun s hs ↦ noise_increment G hG 3 p ω hω haH
      (trial_horizon j ⟨by dsimp [queryStart] at *; linarith [hs.1], hs.2.trans ht.2⟩) _)
  rw [nu_eq] at herr
  have hr := read_error G hG 3 p ω hω htH (command (position (side p j) i))
  have htri := abs_sub_le ((R).reads.scores false ((R).realPath t)
    (command (position (side p j) i)))
    (mindActivity ((R).state t) (command (position (side p j) i)))
    (referenceActivity 1 (Arithmetic.scalarTarget q i) 0 (t-queryStart j))
  norm_num [allowance, Arithmetic.scoreAllowance] at *
  linarith

end
end MindFormal.ChanceControls.Native
