import MindFormal.Example.A617PaperConsumers.BankQueryCalendar
set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hnoise_pos : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld noise hnoise_pos B hB H W) ω

/-- On a prefix without a new address return, the acquired command matrix
persists. The bound integrates both writers, all predictions and all losses;
it does not freeze the acquired matrix during the test. -/
theorem query_prefix_matrix (reverse : Bool) (q : Fin 11) {t : ℝ}
    (ht : 23 < t) (ht25 : t ≤ 25)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ i,
      |(G).input s i - stepSignal queryCut (queryInput reverse q) s i| ≤ ε)
    (hnoise : ∀ s ∈ Icc 0 t, ∀ i,
      |(G).driver s.toNNReal (.inr (.inl i))| ≤ noiseBudget)
    (hw : ∀ s ∈ Icc 0 t, ∀ i j,
      |(G).driver s.toNNReal (.inl (i, j))| ≤ noiseBudget)
    (hcap : ∀ s ∈ Icc 0 t, ∀ i j,
      |mindRelation ((G).state s) i j| ≤ relationCap) (c : Fin 6) (j : Fin 32) :
    |mindRelation ((G).state t) (command reverse c) j -
      firstOrderMatrix reverse (command reverse c) j| < acquisitionError := by
  have ht0 : 0 ≤ t := by linarith
  have he := role_link_enclosure_prefix noise hnoise_pos B hB H W ω
    queryCut (queryInput reverse q) (queryTarget reverse q) query_cut_nonneg
    ht0 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num [noiseBudget])
    (by norm_num [relationCap]) (by norm_num [g, noiseBudget] : 1 - g + 2 * noiseBudget ≤ 1)
    (fun s _ i ↦ query_input_bounds reverse q s i)
    (fun s _ i ↦ congrFun (query_model reverse q s) i)
    hreturn hnoise (hw t ⟨ht0, le_rfl⟩) hcap (command reverse c) j
  have hd := dose_constant_comparison noise hnoise_pos B hB H W ω
    queryCut (queryInput reverse q) (queryTarget reverse q) query_cut_nonneg ht0
    (fun s _ i ↦ query_input_bounds reverse q s i)
    (fun s _ i ↦ congrFun (query_model reverse q s) i) (command reverse c) j
  rw [query_first_order reverse q c j ht] at hd
  have hv := query_variation reverse q t
  have hm := (role_budgets_mono (U := 1) (X := 1) (Kw := relationCap)
    (bx := noiseBudget) (bw := noiseBudget) (a := t) (t := 25)
    (V' := 25) (by norm_num) (by norm_num) (by norm_num [relationCap])
    (by norm_num [noiseBudget]) hv ht25).2.1
  have hdiv := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv m_pos.le) (by norm_num : 0 ≤ traceRate)
  have htime := mul_le_mul_of_nonneg_right ht25
    (mul_nonneg m_pos.le ε_pos.le)
  have hd' : |roleDose noise hnoise_pos B hB H W ω queryCut
      (queryInput reverse q) (queryTarget reverse q) (command reverse c) j t -
        firstOrderMatrix reverse (command reverse c) j| ≤ 25 * m * ε + m * 25 / traceRate := by
    exact hd.trans (by nlinarith only [hdiv, htime])
  have hbudget : roleLinkError 1 1 relationCap 25 noiseBudget noiseBudget 25 +
      25 * m * ε + m * 25 / traceRate < acquisitionError := by
    norm_num [roleLinkError, roleActivityError, roleTargetError, roleRawError, roleLoss,
      relationCap, noiseBudget, m, ε, β, ν, traceRate, acquisitionError]
  exact (abs_sub_le _ (roleDose noise hnoise_pos B hB H W ω queryCut
    (queryInput reverse q) (queryTarget reverse q) (command reverse c) j t) _).trans_lt
      ((add_le_add (he.trans hm) hd').trans_lt (by linarith only [hbudget]))

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
