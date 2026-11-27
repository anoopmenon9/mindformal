import MindFormal.Example.ChanceControls.Contrast
set_option linter.style.header false

/-! Full-pool reference inputs and the resulting native score allowance.
The reference state is used only in the estimate; the constructed run,
values, focus, traces and returns continue. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal BigOperators

def referenceInputs (z : Preparation) (p : Plan) (j : Trial) (c : ℝ) (i : Content) : ℝ :=
  support p j true i + if i = command (position (side p j) 1) then chi z*c else 0

theorem reference_pool (z : Preparation) (p : Plan) (j : Trial) (c : ℝ) :
    MindFormal.pool (3/5) (referenceInputs z p j c) = Protocol.pool (pair p j)+chi z*c := by
  cases hs : side p j <;>
    norm_num [MindFormal.pool, referenceInputs, support, gamble, position,
      command, contrastContent, hs, Content, Fin.sum_univ_succ, Protocol.pool] <;> ring

theorem reference_nonnegative (z : Preparation) (p : Plan) (j : Trial) {c : ℝ}
    (hc : 0 ≤ c) (i : Content) : 0 ≤ referenceInputs z p j c i := by
  exact add_nonneg (support_bounds p j true i).1 (by
    split_ifs <;> first | exact mul_nonneg (chi_bounds z).1 hc | norm_num)

theorem reference_targets (z : Preparation) (p : Plan) (j : Trial) (c : ℝ) (i : Fin 2) :
    normalizedTarget (3/5) (1/10) (referenceInputs z p j c)
      (command (position (side p j) i)) =
      Arithmetic.responseTargets (1/5) (1/100) (chi z) (1/10)
        (Protocol.pool (pair p j)+chi z*c) (prize (high (pair p j)))
          (prize (low (pair p j))) c i := by
  unfold normalizedTarget
  rw [reference_pool]
  cases hs : side p j <;> fin_cases i <;>
    norm_num [referenceInputs, support, gamble, position, command, contrastContent,
      hs, Arithmetic.responseTargets]
  all_goals (congr 2; ring)

theorem reference_critical (z : Preparation) (hz : z ≠ 3) (p : Plan) (j : Trial)
    (q : Fin 3) (hq : pair p j = q.castAdd 7) (i : Fin 2) :
    normalizedTarget (3/5) (1/10) (referenceInputs z p j (referenceContrast z q))
      (command (position (side p j) i)) = Arithmetic.target (control z) q i := by
  rw [reference_targets, hq, (critical_table q).2.1,
    (critical_table q).2.2.1, (critical_table q).2.2.2, chi_control z hz]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω

theorem ideal_reference_error (hω : GoodRun G hG z p ω) (hz : z ≠ 3)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j) (queryStart j + 1)) (i : Content) :
    |idealInputs z (displayed p t) ((R).state t) i -
      referenceInputs z p j (referenceContrast z q) i| ≤ 1/10^7 := by
  have ha := query_contrast G hG z p ω hω hz j q hq ⟨ht.1.le, ht.2⟩
  have hb := inactive_activity G hG z p ω hω j
    ⟨by dsimp [prepStart, queryStart] at *; linarith [ht.1], ht.2⟩
  have hb0 := ((R).realPath t).property.1 (oppositeContrast (side p j))
  change 0 ≤ mindActivity ((R).state t) (oppositeContrast (side p j)) at hb0
  have hc := chi_bounds z
  rw [displayed_query p j ht]
  have hprod := mul_le_mul_of_nonneg_left ha hc.1
  have hprod' := mul_le_mul_of_nonneg_left hb hc.1
  have hprod0 := mul_nonneg hc.1 hb0
  cases hs : side p j <;> fin_cases i <;>
    norm_num [idealInputs, referenceInputs, command, position, contrastContent,
      oppositeContrast, hs] at ha hb hb0 hprod hprod' hprod0 ⊢
  all_goals
    first
    | rw [← mul_sub, abs_mul, abs_of_nonneg hc.1]
      nlinarith
    | simp only [abs_of_nonneg hc.1, abs_of_nonneg hb0]
      nlinarith

theorem query_target_error (hω : GoodRun G hG z p ω) (hz : z ≠ 3)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) {t : ℝ}
    (ht : t ∈ Ioc (queryStart j) (queryStart j + 1)) (i : Fin 2) :
    |(R).target (command (position (side p j) i)) t - Arithmetic.target (control z) q i| ≤
      2/10^6 := by
  have htH := trial_horizon j ⟨by dsimp [queryStart] at ht; linarith [ht.1], ht.2⟩
  have he := target_error G hG z p ω hω htH (command (position (side p j) i))
  have hl := normalizedTarget_lipschitz (g := 1/10) (by norm_num : (0 : ℝ) < 3/5)
    (idealInputs z (displayed p t) ((R).state t))
    (referenceInputs z p j (referenceContrast z q))
    (ideal_nonnegative z _ _ (fun k ↦ (displayed_bounds p t k).1) ((R).realPath t).property)
    (reference_nonnegative z p j (referenceContrast_bounds z q).1)
    (command (position (side p j) i))
  rw [reference_critical z hz p j q hq i] at hl
  have hsum : (∑ k : Content, |idealInputs z (displayed p t) ((R).state t) k -
      referenceInputs z p j (referenceContrast z q) k|) ≤ 8/10^7 := by
    calc
      _ ≤ ∑ _ : Content, (1/(10^7 : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ ideal_reference_error G hG z p ω hω hz j q hq ht k
      _ = _ := by norm_num [Content]
  have htri := abs_sub_le ((R).target (command (position (side p j) i)) t)
    (normalizedTarget (3/5) (1/10) (idealInputs z (displayed p t) ((R).state t))
      (command (position (side p j) i))) (Arithmetic.target (control z) q i)
  nlinarith

theorem query_score (hω : GoodRun G hG z p ω) (hz : z ≠ 3)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) {t : ℝ}
    (ht : t ∈ Icc (queryStart j) (queryStart j + 1)) (i : Fin 2) :
    |(R).reads.scores false ((R).realPath t) (command (position (side p j) i)) -
      referenceActivity 1 (Arithmetic.target (control z) q i) 0 (t-queryStart j)| ≤
      Arithmetic.scoreAllowance := by
  have haH := trial_horizon j (t := queryStart j)
    ⟨by dsimp [queryStart]; linarith, by linarith⟩
  have htH := trial_horizon j ⟨by dsimp [queryStart] at *; linarith [ht.1], ht.2⟩
  have hi := query_initial G hG z p ω hω j (position (side p j) i)
  have hx0 := ((R).realPath (queryStart j)).property.1 (command (position (side p j) i))
  change 0 ≤ mindActivity ((R).state (queryStart j)) (command (position (side p j) i)) at hx0
  have herr := ContractCompletion.reflected_error (R) (command (position (side p j) i))
    (x₀ := 0) (c := Arithmetic.target (control z) q i)
    haH.1 ht.1 (by linarith [(Arithmetic.target_bounds (control z) q i).1])
    (by norm_num : (0 : ℝ) ≤ 1/10^10)
    (by norm_num : (0 : ℝ) ≤ 2/10^6) (by norm_num [allowance] : 0 ≤ 2*allowance)
    (by simpa only [sub_zero, abs_of_nonneg hx0] using hi)
    (fun s hs ↦ query_target_error G hG z p ω hω hz j q hq ⟨hs.1, hs.2.trans ht.2⟩ i)
    (fun s hs ↦ noise_increment G hG z p ω hω haH
      (trial_horizon j ⟨by dsimp [queryStart] at *; linarith [hs.1], hs.2.trans ht.2⟩) _)
  rw [nu_eq] at herr
  have hr := read_error G hG z p ω hω htH (command (position (side p j) i))
  have htri := abs_sub_le ((R).reads.scores false ((R).realPath t)
    (command (position (side p j) i)))
    (mindActivity ((R).state t) (command (position (side p j) i)))
    (referenceActivity 1 (Arithmetic.target (control z) q i) 0 (t-queryStart j))
  norm_num [allowance, Arithmetic.scoreAllowance] at *
  linarith

end
end MindFormal.ChanceControls.Native
