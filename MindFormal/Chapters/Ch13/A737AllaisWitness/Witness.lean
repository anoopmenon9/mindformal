import MindFormal.Chapters.Ch13.A737AllaisWitness.Native

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! For each `0 < Q < 1`: strictly positive rates and original noise for which
the prepared moving mind makes both original choices on one run with
probability at least `1 − Q`. -/
namespace MindFormal.A737AllaisWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A617Choice A630TwoRaces
  CountableContinuationRepair
open scoped NNReal ENNReal

variable {c : Cal}

/-- The tracking error is linear in a common rate and allowance. -/
def Ctrack (c : Cal) : ℝ :=
  (2 + 32 * (5 + 16 * ((4 * dd + 12) * KW c + 1)) + 2 * Wtot c * 32) *
    Real.exp (2 * Wtot c * (4 * dd + 12)) + 32

theorem Etrack_eq (δ : ℝ) : Etrack c δ δ = δ * Ctrack c := by
  unfold Etrack EW Ctrack; ring

theorem Ctrack_nonneg : 0 ≤ Ctrack c := by
  have hW : 0 ≤ Wtot c := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have := KW_nonneg (c := c); have := dd_pos
  unfold Ctrack; positivity

/-- A common small rate and allowance closing the box and the tracking error. -/
theorem choose_small (F : Facts c) : ∃ δ : ℝ, 0 < δ ∧ Small c δ δ ∧ Etrack c δ δ ≤ 1 / 10 ^ 6 := by
  have hC := Ctrack_nonneg (c := c)
  have hKW := KW_nonneg (c := c)
  have hKv := Kv_nonneg (c := c)
  have hd := dd_pos
  have hg := F.g_low
  set M : ℝ := 10 ^ 6 * Ctrack c + (4 * dd + 12) * (KW c + Kv c) + 2 / c.g + 4
  have hgpos : 0 < c.g := by linarith
  have hM : 4 ≤ M := by
    have : 0 ≤ 2 / c.g := by positivity
    have : 0 ≤ (4 * dd + 12) * (KW c + Kv c) := by positivity
    simp only [M]; nlinarith
  have hMp : 0 < M := by linarith
  refine ⟨1 / M, by positivity, ⟨by positivity, ?_, by positivity, ?_, ?_, ?_⟩, ?_⟩
  · rw [div_le_div_iff₀ hMp (by norm_num)]; linarith
  · rw [show (4 * dd + 12) * (1 / M * KW c) + 1 / M = ((4 * dd + 12) * KW c + 1) / M by
      field_simp]
    rw [div_lt_one hMp]
    have : 0 ≤ (4 * dd + 12) * Kv c := by positivity
    have : 0 ≤ 2 / c.g := by positivity
    simp only [M]; nlinarith
  · rw [show (4 * dd + 12) * (1 / M * Kv c) + 1 / M = ((4 * dd + 12) * Kv c + 1) / M by
      field_simp]
    rw [div_lt_one hMp]
    have : 0 ≤ (4 * dd + 12) * KW c := by positivity
    have : 0 ≤ 2 / c.g := by positivity
    simp only [M]; nlinarith
  · rw [show 2 * (1 / M) = 2 / M by ring, div_lt_iff₀ hMp]
    have h2 : 2 / c.g * c.g = 2 := by field_simp
    have : 0 ≤ 10 ^ 6 * Ctrack c + (4 * dd + 12) * (KW c + Kv c) := by positivity
    have : 2 < c.g * M := by
      simp only [M]; nlinarith
    linarith
  · rw [Etrack_eq, show 1 / M * Ctrack c = Ctrack c / M by ring, div_le_iff₀ hMp]
    have : 0 ≤ (4 * dd + 12) * (KW c + Kv c) := by positivity
    have : 0 ≤ 2 / c.g := by positivity
    simp only [M]; nlinarith

/-- The original noise amplitude meeting a probability target `Q`. -/
theorem choose_noise {Q b : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (hb : 0 < b) :
    ∃ ς : ℝ, 0 < ς ∧ price ς b ≤ Q := by
  have hd := dd_pos
  have hH : 0 < 4 * dd + 12 := by linarith
  have hL : 0 < Real.log (608 / Q) := Real.log_pos (by rw [lt_div_iff₀ hQ0]; linarith)
  set ς := b / Real.sqrt (2 * (4 * dd + 12) * Real.log (608 / Q))
  have hsq : 0 < Real.sqrt (2 * (4 * dd + 12) * Real.log (608 / Q)) := by positivity
  have hς : 0 < ς := div_pos hb hsq
  refine ⟨ς, hς, ?_⟩
  have hs2 : ς ^ 2 = b ^ 2 / (2 * (4 * dd + 12) * Real.log (608 / Q)) := by
    simp only [ς, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (4 * dd + 12) *
      Real.log (608 / Q))]
  have hexp : -b ^ 2 / (2 * (ς ^ 2 * (4 * dd + 12))) = -Real.log (608 / Q) := by
    rw [hs2]; field_simp
  unfold price
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
  refine (min_le_right _ _).trans_eq ?_
  field_simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : PageFamily.Coord 16 → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)

/-- The moving witness: for every `0 < Q < 1` there are strictly positive rates
`ε` (learning `ε, 2ε`, gain `ε(1 + ·)`, drive and residue `ε`) and original noise
`ς` on every innovation for which, with probability at least `1 − Q`, the first
act is A_o in the first response window and the next act is D_o in the second. -/
theorem witness (F : Facts c) {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) :
    ∃ ε ς : ℝ, ∃ he : 0 < ε, ∃ hs : 0 < ς,
      ∃ good : Set Ω, MeasurableSet good ∧ 1 - Q ≤ μ.real good ∧ ∀ ω ∈ good,
        (∃ t ∈ Icc (2 * dd + Real.log F.K) (2 * dd + 1),
          ((experiment hB hnull F he hs).observed.records Hall ω () false).val.val 0 =
            (t, Sum.inl 12)) ∧
        (∃ t ∈ Icc (4 * dd + 11 + Real.log F.K) (4 * dd + 12),
          ((experiment hB hnull F he hs).observed.records Hall ω () false).val.val 1 =
            (t, Sum.inl 15)) := by
  obtain ⟨δ, hδ, S, hE⟩ := choose_small F
  obtain ⟨ς, hς, hp⟩ := choose_noise hQ0 hQ1 hδ
  obtain ⟨good, hm, hmass, hrun⟩ := box_event hB hnull F hς S
  refine ⟨δ, ς, S.ε_pos, hς, good, hm, by linarith, fun ω hω ↦ ?_⟩
  obtain ⟨G⟩ := hrun ω hω
  exact run_choices F hς S G hE

end
end MindFormal.A737AllaisWitness
