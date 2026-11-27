import MindFormal.Tools.A617Judgment.EpisodeAtoms
set_option linter.style.header false

/-! The constructed episode clock has positive, distinct atom times on
one common event of probability one. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory ProbabilityTheory Set
open LevyStochCalc.Poisson
open scoped NNReal ENNReal
variable {M : Type*} [MeasurableSpace M]

instance timeLaw_nullSingleton (n : ℕ) : NullSingletonClass (timeLaw n) :=
  inferInstanceAs (NullSingletonClass (volume.restrict (cell n)))

theorem hasLaw_time (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] (n j : ℕ) :
    HasLaw (fun ω : Space M ↦ (point ω n j).1) (timeLaw n) (law q ρ) := by
  have hf : HasLaw (Prod.fst : ℝ × M → ℝ) (timeLaw n) (cellLaw ρ n) := by
    constructor
    · exact measurable_fst.aemeasurable
    · change ((timeLaw n).prod ρ).map Prod.fst = timeLaw n
      simp [Measure.map_fst_prod]
  exact hf.comp (hasLaw_pieceMark (fun _ : ℕ ↦ q) (cellLaw ρ) n j)

theorem time_ne (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] (n j : ℕ) (t : ℝ) :
    ∀ᵐ ω ∂law q ρ, (point ω n j).1 ≠ t := by
  exact ((hasLaw_time q ρ n j).ae_iff (by fun_prop)).mpr ((timeLaw n).ae_ne t)

theorem time_pair_ne (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ]
    (n j k : ℕ) (hjk : j ≠ k) :
    ∀ᵐ ω ∂law q ρ, (point ω n j).1 ≠ (point ω n k).1 := by
  have hi := ((iIndepFun_pieceMark (fun _ : ℕ ↦ q) (cellLaw ρ) n).indepFun hjk).comp
    measurable_fst measurable_fst
  have hl : HasLaw (fun ω : Space M ↦ ((point ω n j).1, (point ω n k).1))
      ((timeLaw n).prod (timeLaw n)) (law q ρ) := by
    exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_time q ρ n j)
      (hasLaw_time q ρ n k)).mp hi
  apply (hl.ae_iff (p := fun z : ℝ × ℝ ↦ z.1 ≠ z.2) (by fun_prop)).mpr
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact Filter.Eventually.of_forall fun t ↦ ((timeLaw n).ae_ne t).mono fun _ h ↦ h.symm

def Simple (ω : Space M) : Prop :=
  Good ω ∧ (∀ n j, 0 < (point ω n j).1) ∧
    Function.Injective (fun ij : ℕ × ℕ ↦ (point ω ij.1 ij.2).1)

theorem simple_ae (q : ℝ≥0) (ρ : Measure M) [IsProbabilityMeasure ρ] :
    ∀ᵐ ω ∂law q ρ, Simple ω := by
  have hn : ∀ᵐ ω ∂law q ρ, ∀ n j, (point ω n j).1 ≠ 0 :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun j ↦ time_ne q ρ n j 0
  have hp : ∀ᵐ ω ∂law q ρ, ∀ n j k, j ≠ k →
      (point ω n j).1 ≠ (point ω n k).1 := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro k
    by_cases h : j = k
    · exact Filter.Eventually.of_forall fun _ hk ↦ (hk h).elim
    · exact (time_pair_ne q ρ n j k h).mono fun _ hh _ ↦ hh
  filter_upwards [good_ae q ρ,hn,hp] with ω hgood hzero hpair
  refine ⟨hgood,fun n j ↦ lt_of_le_of_ne ?_ (Ne.symm (hzero n j)),?_⟩
  · exact (Nat.cast_nonneg n).trans (hgood n j).1
  · rintro ⟨n,j⟩ ⟨m,k⟩ he
    have hnm : n = m := by
      by_contra h
      have hem : (point ω n j).1 ∈ cell m := by
        change (point ω n j).1 = (point ω m k).1 at he
        rw [he]
        exact hgood m k
      exact Set.disjoint_left.1 (cell_disjoint h) (hgood n j) hem
    subst m
    have hjk : j = k := by
      by_contra h
      exact hpair n j k h he
    subst k
    rfl

end
end MindFormal.A617Judgment.Episodes.Clock
