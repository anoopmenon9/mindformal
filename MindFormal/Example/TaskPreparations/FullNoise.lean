import MindFormal.Example.TaskPreparations.Noise
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The exponential Q in MT18.1.5, retaining its complete innovation count.
The simpler rational estimate is used only to verify Q < 10⁻⁶. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.decEq Classical.propDecidable

def fullFailure (N : ℕ) : ℝ := 2 * (N ^ 2 + 3 * N) * Real.exp (-(1 / (222 * tiny ^ 2)))

theorem fullFailure_nonneg (N : ℕ) : 0 ≤ fullFailure N := by unfold fullFailure; positivity

theorem fullFailure_le (N : ℕ) : fullFailure N ≤ errorBudget N := by
  have he := tiny_pos
  have hh := exp_neg_le_inverse (show 0 < 1 / (222 * tiny ^ 2) by positivity)
  have hi : 1 / (1 / (222 * tiny ^ 2)) = 222 * tiny ^ 2 := by field_simp
  rw [hi] at hh
  have hn : 0 ≤ 2 * ((N : ℝ) ^ 2 + 3 * N) := by positivity
  have hm := mul_le_mul_of_nonneg_left hh hn
  unfold fullFailure errorBudget
  nlinarith

theorem fullFailure_small {N : ℕ} (hN : N ≤ 10) : fullFailure N < 1 / 1000000 :=
  (fullFailure_le N).trans_lt (errorBudget_small hN)

theorem full_bill (N : ℕ) {H : ℝ} (hH : 0 < H) (hH111 : H ≤ 111) :
    (∑ c ∈ Finset.univ.filter (fun c : Coord N ↦ innovationLoading c ≠ 0),
      2 * Real.exp (-(tiny ^ 2 / (2 * (innovationLoading c) ^ 2 * H)))) ≤ fullFailure N := by
  have he := tiny_pos
  have hf : 1 / (222 * tiny ^ 2) ≤ tiny ^ 2 / (2 * (tiny ^ 2) ^ 2 * H) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left hH111 (sq_nonneg (tiny ^ 2))
    nlinarith
  have hexp := Real.exp_le_exp.mpr (neg_le_neg hf)
  rw [innovation_bill]
  have hn : 0 ≤ (N : ℝ) ^ 2 + 3 * N := by positivity
  have hm := mul_le_mul_of_nonneg_left hexp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hn)
  unfold fullFailure
  nlinarith

theorem certified_event {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {E : StateExperiment Ω N 2 Unit Unit (Coord N)} (B : OwnBox E 10)
    (hH : 10 ≤ E.horizon) (hf : B.failure = 0)
    (ha : B.allowance = fun _ ↦ tiny) (hl : B.loading = innovationLoading) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1 - fullFailure N ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0 : ℝ) 10,
          InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t) ∧
          ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < tiny := by
  obtain ⟨good, hgm, hsub, hmass, hg⟩ := B.event hH
  have hb : B.errorProbability ≤ fullFailure N := by
    unfold OwnBox.errorProbability
    rw [hf, ha, hl, zero_add]
    exact (min_le_right _ _).trans (full_bill N (by norm_num) (by norm_num))
  refine ⟨good, hgm, hsub, by linarith, fun ω hω ↦ ?_⟩
  simpa [ha] using hg ω hω

/-- For the specified constant diagonal loading the own-loading restriction
holds on every state. This event is therefore available before any value cap. -/
theorem constant_event {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : StateExperiment Ω N 2 Unit Unit (Coord N)) {H : ℝ≥0}
    (hH : H ≤ E.horizon) (hpos : 0 < H) (h111 : H ≤ 111)
    (hload : ∀ z c, ∑ j, (E.mind.amplitude z c j) ^ 2 ≤ (innovationLoading c) ^ 2) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - fullFailure N ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ≤ H, ∀ c, |(E.supportHistory ω).driver t c| < tiny := by
  have hmass : 1 - (0 : ℝ) ≤ E.ground.μ.real Set.univ := by
    let := E.ground.probability
    simp
  obtain ⟨good, hm, _, hg, hp, hn⟩ := E.own_allowance_event hH (fun _ ↦ tiny)
    innovationLoading (fun _ ↦ tiny_pos) Set.univ MeasurableSet.univ hmass
  have hb := full_bill N (show (0 : ℝ) < H by exact_mod_cast hpos)
    (show (H : ℝ) ≤ 111 by exact_mod_cast h111)
  refine ⟨good, hm, ?_, fun ω hω ↦ ⟨hg ω hω, ?_⟩⟩
  · have hh : min 1 (0 + ∑ c ∈ Finset.univ.filter (fun c : Coord N ↦ innovationLoading c ≠ 0),
        2 * Real.exp (-(tiny ^ 2 / (2 * innovationLoading c ^ 2 * H)))) ≤ fullFailure N :=
      (min_le_right _ _).trans (by simpa using hb)
    linarith
  · exact hn ω hω H le_rfl (Filter.Eventually.of_forall fun s _ c ↦ hload _ c)

end
end MindFormal.TaskPreparations
