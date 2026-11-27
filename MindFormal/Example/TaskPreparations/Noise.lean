import MindFormal.Example.TaskPreparations.OrdinaryBox
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! MT18.1.5's complete finite error bill. Trace coordinates have zero
loading; all N²+3N scalar W/x/v innovations remain in the union bound. -/
namespace MindFormal.TaskPreparations
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def errorBudget (N : ℕ) : ℝ := 444*(N^2+3*N)*tiny^2

theorem exp_neg_le_inverse {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1/x := by
  rw [Real.exp_neg, one_div]
  apply (inv_le_inv₀ (Real.exp_pos x) hx).mpr
  linarith [Real.add_one_le_exp x]

theorem innovation_bill (N : ℕ) (H : ℝ) :
    (∑ c ∈ Finset.univ.filter (fun c : Coord N ↦ innovationLoading c ≠ 0),
      2*Real.exp (-(tiny^2/(2*(innovationLoading c)^2*H)))) =
      (N^2+3*N)* (2*Real.exp (-(tiny^2/(2*(tiny^2)^2*H)))) := by
  have he : tiny^2 ≠ 0 := ne_of_gt (sq_pos_of_pos tiny_pos)
  simp [innovationLoading, Finset.sum_filter, he]
  ring

/-- The maximal-innovation sum is charged for every positive horizon up to
111, exactly the source's observation horizon envelope. -/
theorem innovation_bill_le (N : ℕ) {H : ℝ} (hH : 0 < H) (hH111 : H ≤ 111) :
    (∑ c ∈ Finset.univ.filter (fun c : Coord N ↦ innovationLoading c ≠ 0),
      2*Real.exp (-(tiny^2/(2*(innovationLoading c)^2*H)))) ≤ errorBudget N := by
  have he := tiny_pos
  have hw : 0 < tiny^2/(2*(tiny^2)^2*H) := by positivity
  have hb := exp_neg_le_inverse hw
  have hinv : 1/(tiny^2/(2*(tiny^2)^2*H)) = 2*tiny^2*H := by
    field_simp
  rw [hinv] at hb
  rw [innovation_bill]
  have hterm : 2*Real.exp (-(tiny^2/(2*(tiny^2)^2*H))) ≤ 444*tiny^2 := by
    nlinarith
  have hn : 0 ≤ (N:ℝ)^2+3*N := by positivity
  have hh := mul_le_mul_of_nonneg_left hterm hn
  unfold errorBudget
  nlinarith

theorem errorBudget_nonneg (N : ℕ) : 0 ≤ errorBudget N := by
  unfold errorBudget
  positivity

theorem errorBudget_small {N : ℕ} (hN : N ≤ 10) : errorBudget N < 1/1000000 := by
  have hn : (N:ℝ) ≤ 10 := by exact_mod_cast hN
  have h0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (N:ℝ)^2+3*N ≤ 130 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hd (sq_nonneg tiny)
  have he : 444*130*tiny^2 < 1/1000000 := by norm_num [tiny]
  unfold errorBudget
  nlinarith

theorem hundred_histories_small {N : ℕ} (hN : N ≤ 10) :
    100*errorBudget N < 1/1000000 := by
  have hn : (N:ℝ) ≤ 10 := by exact_mod_cast hN
  have h0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (N:ℝ)^2+3*N ≤ 130 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hd (sq_nonneg tiny)
  have he : 100*444*130*tiny^2 < 1/1000000 := by norm_num [tiny]
  unfold errorBudget
  nlinarith

/-- All state and innovation bounds follow on the same measurable event.
This adapter merely identifies the already-constructed OwnBox's numerical fields. -/
theorem ordinary_event {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {E : StateExperiment Ω N 2 Unit Unit (Coord N)} (B : OwnBox E 10)
    (hH : 10 ≤ E.horizon) (hf : B.failure = 0)
    (ha : B.allowance = fun _ ↦ tiny) (hl : B.loading = innovationLoading) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-errorBudget N ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t ∈ Icc (0:ℝ) 10,
          InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv ((E.supportHistory ω).state t) ∧
          ∀ c, |(E.supportHistory ω).driver t.toNNReal c| < tiny := by
  obtain ⟨good, hgm, hsub, hmass, hg⟩ := B.event hH
  have hb : B.errorProbability ≤ errorBudget N := by
    unfold OwnBox.errorProbability
    rw [hf, ha, hl, zero_add]
    exact (min_le_right _ _).trans (innovation_bill_le N (by norm_num) (by norm_num))
  refine ⟨good,hgm,hsub,by linarith,fun ω hω ↦ ?_⟩
  simpa [ha] using hg ω hω

end
end MindFormal.TaskPreparations
