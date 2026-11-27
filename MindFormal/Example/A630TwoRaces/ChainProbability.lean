import MindFormal.Example.A630TwoRaces.ChainNative
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
  CountableScopeRepair
open scoped NNReal BigOperators Topology

def chainA0 (a : ℚ) : ℝ := 3 / 100 * ((a : ℝ) + 3 * (76 / 5 * (a : ℝ)))
def chainFailure (noise : ℝ) : ℝ :=
  min 1 (36 * Real.exp (-(1 / 1000000 : ℝ)^2 / (2 * (noise^2 / 100))))

/-- D4's actual numerical margins, with a fixed positive coefficient.
All learning allowances are independent of the shrinking noise amplitude. -/
theorem chain_d4 (a : ℚ) (ha : 0 < a) (hs : (a : ℝ) ≤ 1 / 100000000) :
    (76 / 5 * (a : ℝ)) * (1 / 100) ≤ 1 / 2 ∧
      (6 * (a : ℝ)) * (1 / 100) ≤ 1 / 2 ∧
      chainA0 a < (1 / 8000 : ℝ) * Real.exp (-(6 / 100)) ∧
      (0 : ℝ) < 1 / 1000000 ∧
      (1 / 1000000 : ℝ) ≤ min ((1 / 10) / 4)
        (min (1 / 4) (((1 / 8000) * Real.exp (-(6 / 100)) - chainA0 a) / (2 * 11))) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have he : Real.exp (6 / 100 : ℝ) ≤ 3 :=
    ((Real.exp_le_exp.mpr (by norm_num : (6 / 100 : ℝ) ≤ 1)).trans_lt
      Real.exp_one_lt_three).le
  have hm : Real.exp (6 / 100 : ℝ) * Real.exp (-(6 / 100 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hn := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(6 / 100 : ℝ))).le
  rw [hm] at hn
  dsimp [chainA0]
  refine ⟨by linarith,by linarith,by linarith,by norm_num,?_⟩
  apply le_min (by norm_num)
  apply le_min (by norm_num)
  linarith

theorem chain_failure_tendsto :
    Tendsto (fun noise : ℝ ↦ 1 - chainFailure noise) (𝓝[>] 0) (𝓝 1) := by
  have hi : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hsq := hi.atTop_mul_atTop₀ hi
  have he := Real.tendsto_exp_atBot.comp
    (hsq.const_mul_atTop_of_neg (by norm_num : -(1 / 1000000 : ℝ)^2 * 50 < 0))
  change Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 1000000 : ℝ)^2 * 50 * (x⁻¹ * x⁻¹)))
    (𝓝[>] 0) (𝓝 0) at he
  have hp : Tendsto (fun noise : ℝ ↦
      36 * Real.exp (-(1 / 1000000 : ℝ)^2 / (2 * (noise^2 / 100))))
      (𝓝[>] 0) (𝓝 0) := by
    convert he.const_mul 36 using 1
    · ext x
      congr 1
      by_cases hx : x = 0
      · simp [hx]
      · field_simp
        ring_nf
    · norm_num
  have hm : Tendsto (fun noise : ℝ ↦ min (1 : ℝ)
      (36 * Real.exp (-(1 / 1000000 : ℝ)^2 / (2 * (noise^2 / 100)))))
      (𝓝[>] 0) (𝓝 (min (1 : ℝ) 0)) := tendsto_const_nhds.min hp
  convert (tendsto_const_nhds.sub hm :
    Tendsto (fun noise ↦ 1 - min (1 : ℝ)
      (36 * Real.exp (-(1 / 1000000 : ℝ)^2 / (2 * (noise^2 / 100)))))
      (𝓝[>] 0) (𝓝 (1 - min (1 : ℝ) 0))) using 1 <;> norm_num [chainFailure]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  [ℱ.IsRightContinuous] {B : RaceCoord → ℝ≥0 → Ω → ℝ}
  (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
  (a : ℚ) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100000000)
  {noise : ℝ} (hn : 0 < noise)

theorem chainNoise_failure :
    (chainNoise hB hnull a ha haSmall hn).failure = chainFailure noise := by
  change min 1 (0 + ∑ _k : A595Finite.Innovation 3 2 Unit,
    rowPrice (1 / 1000000) (noise ^ 2 / 100)) = _
  have hp : noise^2 / 100 ≠ 0 := ne_of_gt (by positivity)
  simp only [Finset.sum_const,Finset.card_univ,zero_add,rowPrice,hp,ite_false]
  norm_num [A595Finite.Innovation,nsmul_eq_mul,chainFailure]
  congr 1
  ring

include haSmall in
theorem chain_good : ∃ good : Set Ω, MeasurableSet good ∧
    1 - chainFailure noise ≤ μ.real good ∧ ∀ ω ∈ good,
      (firstSearch (chainExperiment hB hnull a ha hn).observed
        (1 / 100) ω () true rfl).event = none ∧
      ∃ T, 0 < T ∧ T ≤ 1 / 100 ∧
        (firstSearch (chainExperiment hB hnull a ha hn).observed
          (1 / 100) ω () false rfl).event = some (T,0) := by
  obtain ⟨good,hm,_,hp,hg⟩ := FiniteData.event (chainNoise hB hnull a ha haSmall hn)
  rw [chainNoise_failure] at hp
  refine ⟨good,hm,hp,?_⟩
  intro ω hω
  let G := Classical.choice (hg ω hω)
  exact ⟨chain_no_focus G,chain_native G⟩

end
end MindFormal.A630TwoRaces
