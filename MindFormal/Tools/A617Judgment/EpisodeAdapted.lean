import MindFormal.Tools.A617Judgment.EpisodeStabilize
import LevyStochCalc.Brownian.AugmentedFiltration
import LevyStochCalc.Probability.ProgressiveCadlag
set_option linter.style.header false

/-! The actual finite-horizon episode world is adapted to an augmented
right-continuous Poisson filtration. Null-set modification makes every
path a finite càdlàg episode path. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open LevyStochCalc.Poisson LevyStochCalc.Brownian LevyStochCalc.Probability
open scoped NNReal ENNReal Topology

section Filtration
variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure M} [SigmaFinite ν]

theorem poisson_aug {N : PoissonRandomMeasure P ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    (h : IsPoissonFiltration N ℱ) : IsPoissonFiltration N (augFiltration ℱ P) where
  measurable _ _ hB hBm := (h.measurable hB hBm).mono (le_augFiltration ℱ P _) le_rfl
  indep_future s hs := by
    change Indep (aug (ℱ (max s 0)) ‹MeasurableSpace Ω› P) _ P
    rw [max_eq_left hs]
    exact indep_aug P (h.indep_future hs)
end Filtration

universe u

section ClockFiltration
variable {M : Type u} [MeasurableSpace M]

def filtration (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] :
    Filtration ℝ (inferInstance : MeasurableSpace (Space M)) :=
  augFiltration (naturalFiltration (randomMeasure.{u,0} q ρ)).rightCont (law q ρ)

instance filtration_rightContinuous (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] :
    Filtration.IsRightContinuous (filtration q ρ) := inferInstanceAs
      (Filtration.IsRightContinuous
        (augFiltration (naturalFiltration (randomMeasure.{u,0} q ρ)).rightCont (law q ρ)))

theorem poisson_filtration (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] :
    IsPoissonFiltration (randomMeasure.{u,0} q ρ) (filtration q ρ) :=
  poisson_aug (isPoissonFiltration_natural (randomMeasure.{u,0} q ρ)).rightCont

theorem measurable_time (n j : ℕ) :
    Measurable (fun ω : Space M ↦ (point ω n j).1) := by
  unfold point
  fun_prop

theorem measurableSet_simple : MeasurableSet {ω : Space M | Simple ω} := by
  have hg : MeasurableSet {ω : Space M | Good ω} := by
    simp only [Good,Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun j ↦
      (measurable_time (M := M) n j) measurableSet_Ico
  have hp : MeasurableSet {ω : Space M | ∀ n j, 0 < (point ω n j).1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun j ↦
      measurableSet_Ioi.preimage (measurable_time (M := M) n j)
  have hi : MeasurableSet {ω : Space M |
      Function.Injective (fun p : ℕ × ℕ ↦ (point ω p.1 p.2).1)} := by
    simp only [Function.Injective,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro p
    apply MeasurableSet.iInter
    intro r
    by_cases hpr : p = r
    · simp [hpr]
    · have he : {ω : Space M | (point ω p.1 p.2).1 = (point ω r.1 r.2).1 → p = r} =
          {ω : Space M | (point ω p.1 p.2).1 = (point ω r.1 r.2).1}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,hpr,imp_false]
      rw [he]
      exact (measurableSet_eq_fun (measurable_time (M := M) p.1 p.2)
        (measurable_time (M := M) r.1 r.2)).compl
  exact hg.inter (hp.inter hi)

theorem simple_past (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] (t : ℝ) :
    MeasurableSet[filtration q ρ t] {ω : Space M | Simple ω} := by
  have hz : law q ρ {ω : Space M | ¬Simple ω} = 0 := ae_iff.mp (simple_ae q ρ)
  unfold filtration
  have hn : MeasurableSet[aug
      ((naturalFiltration (randomMeasure.{u,0} q ρ)).rightCont (max t 0))
      (inferInstance : MeasurableSpace (Space M)) (law q ρ)] {ω | ¬Simple ω} :=
    measurableSet_aug_of_null (measurableSet_simple (M := M)).compl hz
  have he : {ω : Space M | Simple ω} = {ω : Space M | ¬Simple ω}ᶜ := by
    ext ω
    simp
  rw [he]
  exact hn.compl
end ClockFiltration

variable {I : Type u}

open Classical in
def stoppedWorld (K : ℕ) (H : ℝ) (initial : I) (t : ℝ) (ω : Space (I → I)) : I :=
  if Simple ω then FiniteJumps.through initial
    ((schedule ω K).filter fun e ↦ decide (e.1 ≤ H)) t else initial

theorem stoppedWorld_nonpos (K : ℕ) (H : ℝ) (initial : I) {t : ℝ} (ht : t ≤ 0) :
    stoppedWorld K H initial t = fun _ ↦ initial := by
  classical
  funext ω
  by_cases hω : Simple ω
  · simp only [stoppedWorld,ite_eq_left hω]
    apply FiniteJumps.through_none
    intro e he
    exact ht.trans_lt (schedule_positive ω hω K e (List.mem_filter.1 he).1)
  · exact ite_eq_right hω

theorem stoppedWorld_cadlag [TopologicalSpace I] (K : ℕ) (H : ℝ) (initial : I)
    (ω : Space (I → I)) : IsCadlag (fun t ↦ stoppedWorld K H initial t ω) := by
  classical
  by_cases hω : Simple ω
  · simpa only [stoppedWorld,ite_eq_left hω] using
      FiniteJumps.through_cadlag initial ((schedule ω K).filter fun e ↦ decide (e.1 ≤ H))
  · simpa only [stoppedWorld,ite_eq_right hω] using (IsCadlag.const (c := initial))

variable [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]

open Classical in
theorem stoppedWorld_native (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    {K : ℕ} {H t : ℝ} (hH : 0 < H) (hHK : H < K) (ht : 0 < t) (initial : I) :
    stoppedWorld K H initial t = fun ω ↦
      if Simple ω then nativeWorld (randomMeasure.{u,0} q ρ) initial (min t H) ω else initial := by
  classical
  funext ω
  by_cases hω : Simple ω
  · simp only [stoppedWorld,ite_eq_left hω]
    rw [nativeWorld_eq q ρ ω hω initial (lt_min ht hH) ((min_le_right t H).trans_lt hHK)]
    by_cases htH : t ≤ H
    · rw [min_eq_left htH]
      exact FiniteJumps.through_filter initial (schedule ω K) htH
    · rw [min_eq_right (not_le.mp htH).le]
      rw [FiniteJumps.through_all initial _ t (fun e he ↦
        (of_decide_eq_true (List.mem_filter.1 he).2).trans (not_le.mp htH).le)]
      exact FiniteJumps.evolve_filter initial (schedule ω K) H
  · simp only [stoppedWorld,ite_eq_right hω]

omit [Fintype I] [DecidableEq I] in
theorem stoppedWorld_adapted [Finite I] (q : ℝ≥0) (ρ : Measure (I → I)) [IsProbabilityMeasure ρ]
    {K : ℕ} {H : ℝ} (hH : 0 < H) (hHK : H < K) (initial : I) (t : ℝ) :
    Measurable[filtration q ρ t] (stoppedWorld K H initial t) := by
  classical
  let := Fintype.ofFinite I
  by_cases ht : t ≤ 0
  · rw [stoppedWorld_nonpos K H initial ht]
    exact measurable_const
  · rw [stoppedWorld_native q ρ hH hHK (not_le.mp ht) initial]
    exact Measurable.piecewise (simple_past q ρ t)
      ((nativeWorld_adapted (randomMeasure.{u,0} q ρ) (poisson_filtration q ρ) initial
        (min t H)).mono
        ((filtration q ρ).mono (min_le_left t H)) le_rfl) measurable_const

end
end MindFormal.A617Judgment.Episodes.Clock
