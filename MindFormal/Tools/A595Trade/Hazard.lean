import MindFormal.Tools.A595Trade.Endpoint
import MindFormal.Tools.A595Trade.Waiting
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
set_option linter.style.header false

namespace MindFormal.A595Trade
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

def activeTrials {Ω : Type*} (N K : ℕ) (h : ℕ → Ω → Finset ℕ)
    (failed : ℕ → Set Ω) (m : ℕ) : Set Ω :=
  {ω | h m ω ≠ top N K ∧ ω ∉ failed m} ∩ terminatedTrials N K h failed m

theorem protected_trial_budget {Ω : Type*} {N K : ℕ}
    (h : ℕ → Ω → Finset ℕ) (failed : ℕ → Set Ω) (hf : Monotone failed)
    (hr : ∀ m ω, ω ∉ failed m → RankPrefix N K (fun j ↦ h j ω) m)
    (T : ℕ) (ω : Ω) :
    trialCount (activeTrials N K h failed) T ω ≤ deficit N K (h 0 ω) + 1 := by
  have hb (m : ℕ) : trialCount (activeTrials N K h failed) m ω +
      (if ω ∈ failed m then 0 else deficit N K (h m ω)) ≤
        deficit N K (h 0 ω) + (if ω ∈ failed m then 1 else 0) := by
    induction m with
    | zero =>
      simp only [trialCount, Finset.range_zero, Finset.sum_empty, zero_add]
      split_ifs <;> omega
    | succ m ih =>
      rw [trialCount, Finset.sum_range_succ]
      change trialCount (activeTrials N K h failed) m ω +
        (if ω ∈ activeTrials N K h failed m then 1 else 0) + _ ≤ _
      by_cases hfm : ω ∈ failed m
      · have hfn := hf (Nat.le_succ m) hfm
        have hn : ω ∉ activeTrials N K h failed m := fun hh ↦ hh.1.2 hfm
        simpa only [hfm, hfn, hn, ite_false, ite_true, add_zero] using ih
      · by_cases hfn : ω ∈ failed (m+1)
        · simp only [hfm, hfn, ite_false, ite_true, add_zero] at ih ⊢
          split_ifs <;> omega
        · have hs := (hr (m+1) ω hfn).2 m (Nat.lt_succ_self _)
          simp only [hfm, hfn, ite_false, add_zero] at ih ⊢
          by_cases he : h (m+1) ω = h m ω
          · have hn : ω ∉ activeTrials N K h failed m := by
              rintro ⟨⟨ht,_⟩, hs⟩
              rcases hs with hs | hs | hs
              · exact ht hs
              · exact hfn hs
              · exact hs he
            simpa only [hn, ite_false, he, add_zero] using ih
          · have hd := hs.resolve_left he
            change deficit N K (h (m+1) ω) + 1 ≤ deficit N K (h m ω) at hd
            split_ifs <;> omega
  have hh := hb T
  split_ifs at hh <;> omega

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem probability_budget (P : ℕ → Set Ω) (hm : ∀ j, MeasurableSet (P j))
    {L : ℕ} (hb : ∀ᵐ ω ∂μ, ∀ m, trialCount P m ω ≤ L) (m : ℕ) :
    (∑ j ∈ Finset.range m, μ.real (P j)) ≤ (L:ℝ) := by
  have hi (j : ℕ) : Integrable ((P j).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hm j)
  have he : (∫ ω, ∑ j ∈ Finset.range m, (P j).indicator (1 : Ω → ℝ) ω ∂μ) =
      ∑ j ∈ Finset.range m, μ.real (P j) := by
    rw [integral_finsetSum _ (fun j _ ↦ hi j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator (hm j)]
    simp
  rw [← he]
  have hb' : (∫ ω, ∑ j ∈ Finset.range m, (P j).indicator (1 : Ω → ℝ) ω ∂μ) ≤
      ∫ _ : Ω, (L:ℝ) ∂μ := by
    apply integral_mono_ae (integrable_finsetSum _ (fun j _ ↦ hi j)) (integrable_const _)
    filter_upwards [hb] with ω hbω
    have heq : (∑ j ∈ Finset.range m, (P j).indicator (1 : Ω → ℝ) ω) =
        (trialCount P m ω : ℝ) := by
      simp only [trialCount, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hh : ω ∈ P j <;> simp [hh]
    rw [heq]
    exact_mod_cast hbω m
  simpa using hb'

/-- Predictable lower hazards on still-certified incoming histories have
finite accumulated mass almost surely when the actual active successes
have a finite pathwise budget. This permits random rates with no positive
common lower bound. -/
theorem predictable_hazard_finite (U S : ℕ → Set Ω)
    (past : ℕ → MeasurableSpace Ω) (hsub : ∀ j, past j ≤ mΩ)
    (hu : ∀ j, MeasurableSet[past j] (U j)) (hs : ∀ j, MeasurableSet (S j))
    (p : ℕ → Ω → ℝ) (hp : ∀ j, Measurable[past j] (p j))
    (hp01 : ∀ j ω, 0 ≤ p j ω ∧ p j ω ≤ 1)
    (hl : ∀ j, ∀ᵐ ω ∂μ, ω ∈ U j → p j ω ≤
      μ[(S j).indicator (1 : Ω → ℝ) | past j] ω)
    {L : ℕ} (hb : ∀ᵐ ω ∂μ, ∀ m, trialCount (fun j ↦ U j ∩ S j) m ω ≤ L) :
    ∀ᵐ ω ∂μ, (∑' j, ENNReal.ofReal ((U j).indicator (p j) ω)) < ⊤ := by
  let f := fun j ↦ (U j).indicator (p j)
  have hf (j : ℕ) : Measurable (f j) :=
    (hp j |>.mono (hsub j) le_rfl).indicator (hsub j _ (hu j))
  have hn (j : ℕ) (ω : Ω) : 0 ≤ f j ω := indicator_nonneg (fun ω _ ↦ (hp01 j ω).1) _
  have hi (j : ℕ) : Integrable (f j) μ := Integrable.of_bound (hf j).aestronglyMeasurable 1
    (.of_forall fun ω ↦ by
      change ‖(U j).indicator (p j) ω‖ ≤ 1
      by_cases hω : ω ∈ U j
      · rw [indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (hp01 j ω).1]
        exact (hp01 j ω).2
      · rw [indicator_of_notMem hω]
        norm_num)
  have hm (j : ℕ) : MeasurableSet (U j ∩ S j) := (hsub j _ (hu j)).inter (hs j)
  have hmean (j : ℕ) : (∫ ω, f j ω ∂μ) ≤ μ.real (U j ∩ S j) := by
    rw [show (∫ ω, f j ω ∂μ) = ∫ ω in U j, p j ω ∂μ from
      integral_indicator (hsub j _ (hu j))]
    calc
      _ ≤ ∫ ω in U j, μ[(S j).indicator (1 : Ω → ℝ) | past j] ω ∂μ := by
        apply integral_mono_ae
          (by
            change IntegrableOn (p j) (U j) μ
            exact (integrable_indicator_iff (hsub j _ (hu j))).mp (hi j))
          integrable_condExp.integrableOn
        exact (ae_restrict_iff' (hsub j _ (hu j))).mpr (hl j)
      _ = _ := by
        rw [setIntegral_condExp (hsub j) ((integrable_const _).indicator (hs j)) (hu j),
          setIntegral_indicator (hs j)]
        simp
  have htotal : (∫⁻ ω, ∑' j, ENNReal.ofReal (f j ω) ∂μ) ≤ ENNReal.ofReal (L:ℝ) := by
    rw [lintegral_tsum (fun j ↦ (hf j).ennreal_ofReal.aemeasurable)]
    apply ENNReal.tsum_le_of_sum_range_le
    intro m
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall (hn _))]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ integral_nonneg (hn j))]
    exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum (fun j _ ↦ hmean j)).trans
      (probability_budget (fun j ↦ U j ∩ S j) hm hb m))
  exact ae_lt_top (Measurable.tsum (fun j ↦ (hf j).ennreal_ofReal))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htotal)

end
end MindFormal.A595Trade
