import MindFormal.Tools.A699Shared.IndependentRace
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.MeasureTheory.Measure.Real
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Independent extended hitting times cannot coincide at a finite level
where one marginal has no atom. Infinity remains a possible joint atom. -/
theorem independent_finite_tie_null {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hi : IndepFun f g μ)
    (H : ℝ≥0∞) (ha : ∀ t ≤ H, (μ.map g) {t} = 0) :
    μ {ω | f ω ≤ H ∧ f ω = g ω} = 0 := by
  let S : Set (ℝ≥0∞ × ℝ≥0∞) := {p | p.1 ≤ H ∧ p.1 = p.2}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_fst measurable_snd)
  calc
    _ = (μ.map (fun ω ↦ (f ω, g ω))) S := by
      rw [Measure.map_apply (hf.prodMk hg) hS]
      rfl
    _ = ((μ.map f).prod (μ.map g)) S := by
      rw [hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    _ = 0 := by
      apply Measure.measure_prod_null_of_ae_null hS
      apply Eventually.of_forall
      intro t
      change (μ.map g) (Prod.mk t ⁻¹' S) = 0
      by_cases ht : t ≤ H
      · have he : Prod.mk t ⁻¹' S = {t} := by ext s; simp [S, ht, eq_comm]
        rw [he]
        exact ha t ht
      · have he : Prod.mk t ⁻¹' S = ∅ := by ext s; simp [S, ht]
        rw [he, measure_empty]

def strictFirst {I : Type*} (τ : I → Ω → ℝ≥0∞) (i : I) (H : ℝ≥0∞) : Set Ω :=
  {ω | τ i ω ≤ H ∧ ∀ j, j ≠ i → τ i ω < τ j ω}

omit [MeasurableSpace Ω] in
theorem strictFirst_raceEvent {n : ℕ} (τ : Fin (n + 1) → Ω → ℝ≥0∞)
    (i : Fin (n + 1)) (H : ℝ≥0∞) :
    strictFirst τ i H = raceEvent τ τ i H (fun _ ↦ true) := by
  ext ω
  constructor
  · rintro ⟨hH, hi⟩
    exact ⟨hH, fun j ↦ hi _ (Fin.succAbove_ne i j)⟩
  · rintro ⟨hH, hi⟩
    refine ⟨hH, fun j hj ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact hi k

theorem strictFirst_measurable {n : ℕ} (τ : Fin (n + 1) → Ω → ℝ≥0∞)
    (hm : ∀ j, Measurable (τ j)) (i : Fin (n + 1)) (H : ℝ≥0∞) :
    MeasurableSet (strictFirst τ i H) := by
  rw [strictFirst_raceEvent]
  exact raceEvent_measurable τ τ hm hm i H _

omit [MeasurableSpace Ω] in
theorem strictFirst_disjoint {I : Type*} (τ : I → Ω → ℝ≥0∞) (H : ℝ≥0∞) :
    Pairwise (Disjoint on fun i ↦ strictFirst τ i H) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  exact (hi.2 j hij.symm).not_ge (hj.2 i hij).le

/-- Identically distributed independent extended passage times have equal
strict first-label masses on every closed horizon, even when there is a
no-hit atom at infinity. This is derived from the Stieltjes product. -/
theorem strictFirst_mass_eq {n : ℕ} (τ : Fin (n + 1) → Ω → ℝ≥0∞)
    (hm : ∀ j, Measurable (τ j)) (hi : iIndepFun τ μ)
    (he : ∀ i j, μ.map (τ i) = μ.map (τ j)) (i j : Fin (n + 1)) (H : ℝ≥0∞) :
    μ (strictFirst τ i H) = μ (strictFirst τ j H) := by
  rw [strictFirst_raceEvent, strictFirst_raceEvent]
  unfold raceEvent
  rw [independent_race_mass τ hm hi i H (fun _ ↦ true),
    independent_race_mass τ hm hi j H (fun _ ↦ true)]
  simp_rw [he i j, he (i.succAbove _) j, he (j.succAbove _) j]

/-- Equal independent continuous finite passage laws split the probability
of any arrival equally among labels. No-arrival mass is retained rather
than silently assigning a winner at infinity. The finite atom condition
is to be derived from the constructed scalar process by a consumer. -/
theorem symmetric_first_mass {n : ℕ} (τ : Fin (n + 1) → Ω → ℝ≥0∞)
    (hm : ∀ j, Measurable (τ j)) (hi : iIndepFun τ μ)
    (he : ∀ i j, μ.map (τ i) = μ.map (τ j)) (H : ℝ≥0∞)
    (ha : ∀ j t, t ≤ H → (μ.map (τ j)) {t} = 0) (i : Fin (n + 1)) :
    μ.real (strictFirst τ i H) = μ.real {ω | ∃ j, τ j ω ≤ H} / (n + 1) := by
  classical
  have hnt : ∀ᵐ ω ∂μ, ∀ j k, τ j ω ≤ H → τ j ω = τ k ω → j = k := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro k
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ _ _ ↦ hjk
    · have hz := independent_finite_tie_null (hm j) (hm k) (hi.indepFun hjk) H (ha k)
      have hh : ∀ᵐ ω ∂μ, ¬ (τ j ω ≤ H ∧ τ j ω = τ k ω) :=
        ae_iff.mpr (by simpa only [not_not] using hz)
      filter_upwards [hh] with ω hω hH heq
      exact (hω ⟨hH, heq⟩).elim
  have hu : (⋃ j, strictFirst τ j H) =ᵐ[μ] {ω | ∃ j, τ j ω ≤ H} := by
    filter_upwards [hnt] with ω hω
    apply propext
    constructor
    · intro hh
      obtain ⟨j, hj⟩ := mem_iUnion.mp hh
      exact ⟨j, hj.1⟩
    · rintro ⟨j, hj⟩
      obtain ⟨k, _, hk⟩ := Set.exists_min_image (univ : Set (Fin (n + 1)))
        (fun k ↦ τ k ω) (Set.toFinite _) ⟨j, mem_univ j⟩
      have hkH : τ k ω ≤ H := (hk j (mem_univ j)).trans hj
      apply mem_iUnion.mpr
      refine ⟨k, hkH, fun l hl ↦ ?_⟩
      exact lt_of_le_of_ne (hk l (mem_univ l)) (fun heq ↦ hl (hω k l hkH heq).symm)
  have hu' : μ.real {ω | ∃ j, τ j ω ≤ H} = ∑ j, μ.real (strictFirst τ j H) := by
    exact (congrArg ENNReal.toReal (measure_congr hu)).symm.trans
      (measureReal_iUnion_fintype (strictFirst_disjoint τ H)
        (fun j ↦ strictFirst_measurable τ hm j H))
  have hm' j : μ.real (strictFirst τ j H) = μ.real (strictFirst τ i H) :=
    congrArg ENNReal.toReal (strictFirst_mass_eq τ hm hi he j i H)
  simp_rw [hm'] at hu'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hu'
  apply (eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)).mpr
  linarith

end
end MindFormal.A699Shared
