/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A1029AttentionTiming.ScheduleSelect
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Paper 2, attention timing, (26): the corridor event has probability at least
`1 − 2N e^{−h_x²/(2G_x²H)} − 4N e^{−h_v²/(2G_v²H)}`, `h_x = 1/4`, `h_v = 1/(64 L_Y)`, by the
exponential excursion bound for each loaded source row and a finite union; and sufficiently small
positive amplitudes meet any failure allowance `ε ∈ (0, 1)`. -/

namespace MindFormal.A1029AttentionTiming
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

namespace Schedule

variable (S : Schedule) {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω (PageReductions.NativeBit.Coord (S.k + 2)))
  (hG : CompletedEquationGround G)

/-- The corridor's coordinates: every activity and every value element. -/
def corridorCoord : Fin (S.k + 2) ⊕ (Fin (S.k + 2) × Fin 2) →
    PageReductions.NativeBit.Coord (S.k + 2)
  | .inl i => .inr (.inl i)
  | .inr (i, d) => .inr (.inr (.inl (i, d, ())))

/-- Their half-widths. -/
def corridorWidth : Fin (S.k + 2) ⊕ (Fin (S.k + 2) × Fin 2) → ℝ
  | .inl _ => 1 / 4
  | .inr _ => S.hv

/-- Their amplitudes. -/
def corridorAmp : Fin (S.k + 2) ⊕ (Fin (S.k + 2) × Fin 2) → ℝ
  | .inl _ => S.Gx
  | .inr _ => S.Gv

theorem row_norm (d : Fin (S.k + 2) ⊕ (Fin (S.k + 2) × Fin 2)) :
    Real.sqrt (loadNormSq (S.noise.matrix (S.corridorCoord d))) ≤ S.corridorAmp d := by
  have hrow : ∀ j, S.noise.matrix (S.corridorCoord d) j =
      if j = S.corridorCoord d then S.corridorAmp d else 0 := by
    intro j
    rcases d with i | ⟨i, e⟩ <;> rfl
  have hpos : 0 < S.corridorAmp d := by rcases d with _ | _; exacts [S.Gx_pos, S.Gv_pos]
  have h : loadNormSq (S.noise.matrix (S.corridorCoord d)) = S.corridorAmp d ^ 2 := by
    unfold loadNormSq
    simp only [hrow]
    rw [Finset.sum_eq_single (S.corridorCoord d) (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [h, Real.sqrt_sq hpos.le]

/-- **(26).** The corridor event's probability. -/
theorem corridor_probability :
    1 - (2 * S.count * Real.exp (-((1 / 4) ^ 2 / (2 * S.Gx ^ 2 * S.horizon))) +
        4 * S.count * Real.exp (-(S.hv ^ 2 / (2 * S.Gv ^ 2 * S.horizon)))) ≤
      G.μ.real {ω | S.Corridor G hG ω} := by
  have hprob := G.probability
  set E := S.experiment G hG
  set Hn : ℝ≥0 := ⟨S.horizon, S.horizon_pos.le⟩
  have hHn : 0 < Hn := S.horizon_pos
  set M := fun d ↦ S.noise.matrix (S.corridorCoord d)
  have hb : ∀ d, 0 < S.corridorWidth d := by
    intro d; rcases d with _ | _
    · change (0 : ℝ) < 1 / 4; norm_num
    · exact S.hv_pos
  have hbad := loaded_excursion_union G.isBrownian G.joint_independent M Hn hHn
    S.corridorWidth S.corridorAmp hb S.row_norm
  set bad := {z | ∃ d, ∃ t ≤ Hn, S.corridorWidth d ≤ |loadedSum (M d) G.brownian t z|}
  have hsum : ∑ d ∈ Finset.univ.filter (fun d ↦ M d ≠ 0),
      2 * Real.exp (-(S.corridorWidth d ^ 2 / (2 * S.corridorAmp d ^ 2 * Hn))) ≤
      2 * S.count * Real.exp (-((1 / 4) ^ 2 / (2 * S.Gx ^ 2 * S.horizon))) +
        4 * S.count * Real.exp (-(S.hv ^ 2 / (2 * S.Gv ^ 2 * S.horizon))) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ by positivity)).trans (le_of_eq ?_)
    rw [Fintype.sum_sum_type]
    simp only [corridorWidth, corridorAmp, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    unfold count
    push_cast
    change (S.k + 2 : ℝ) * (2 * Real.exp (-((1 / 4) ^ 2 / (2 * S.Gx ^ 2 * S.horizon)))) +
      (S.k + 2) * 2 * (2 * Real.exp (-(S.hv ^ 2 / (2 * S.Gv ^ 2 * S.horizon)))) = _
    ring
  have hnull : G.μ {ω | ¬ E.data.toPhysicalNoiseData.Good ω} = 0 :=
    ae_iff.mp (physicalBrownian_good_ae E.data.toPhysicalNoiseData)
  have hcover : {ω | S.Corridor G hG ω}ᶜ ⊆ bad ∪ {ω | ¬ E.data.toPhysicalNoiseData.Good ω} := by
    intro ω hω
    by_cases hg : E.data.toPhysicalNoiseData.Good ω
    · left
      have hdrv (r : ℝ) (c : PageReductions.NativeBit.Coord (S.k + 2)) :
          (S.run G hG ω).driver r.toNNReal c = loadedSum (S.noise.matrix c) G.brownian
            r.toNNReal ω := admitted_driver E hg r.toNNReal c
      simp only [mem_compl_iff, mem_ofPred_eq, Corridor, not_and_or, not_forall, not_le] at hω
      rcases hω with ⟨i, r, hr, hlt⟩ | ⟨i, d, r, hr, hlt⟩
      · refine ⟨.inl i, r.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hr.2, ?_⟩
        have : innov (S.run G hG ω) i 0 r = loadedSum (M (.inl i)) G.brownian r.toNNReal ω := by
          unfold innov
          rw [zero_add, Real.toNNReal_zero, (S.run G hG ω).driver_zero]
          simp only [Pi.zero_apply, sub_zero]
          exact hdrv r _
        rw [this] at hlt
        exact hlt.le
      · refine ⟨.inr (i, d), r.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hr.2, ?_⟩
        have : S.vξ G hG ω i d r = loadedSum (M (.inr (i, d))) G.brownian r.toNNReal ω :=
          hdrv r _
        rw [this] at hlt
        exact hlt.le
    · right; exact hg
  have hmeas : G.μ.real {ω | S.Corridor G hG ω}ᶜ ≤
      2 * S.count * Real.exp (-((1 / 4) ^ 2 / (2 * S.Gx ^ 2 * S.horizon))) +
        4 * S.count * Real.exp (-(S.hv ^ 2 / (2 * S.Gv ^ 2 * S.horizon))) := by
    calc G.μ.real {ω | S.Corridor G hG ω}ᶜ
        ≤ G.μ.real (bad ∪ {ω | ¬ E.data.toPhysicalNoiseData.Good ω}) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ G.μ.real bad + G.μ.real {ω | ¬ E.data.toPhysicalNoiseData.Good ω} :=
          measureReal_union_le _ _
      _ ≤ _ := by
          have hn' : G.μ.real {ω | ¬ E.data.toPhysicalNoiseData.Good ω} = 0 := by
            rw [measureReal_def, hnull, ENNReal.toReal_zero]
          rw [hn', add_zero]
          exact hbad.trans hsum
  have hsplit : 1 ≤ G.μ.real {ω | S.Corridor G hG ω} + G.μ.real {ω | S.Corridor G hG ω}ᶜ := by
    rw [← probReal_univ (μ := G.μ), ← union_compl_self {ω | S.Corridor G hG ω}]
    exact measureReal_union_le _ _
  linarith

/-- The schedule with amplitudes `G_x = h_x/√(2H log(6N/ε))` and `G_v = h_v/√(2H log(6N/ε))`. -/
def tuned (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : Schedule :=
  { S with
    Gx := (1 / 4) / Real.sqrt (2 * S.horizon * Real.log (6 * S.count / ε))
    Gv := S.hv / Real.sqrt (2 * S.horizon * Real.log (6 * S.count / ε))
    Gx_pos := by
      have : 0 < Real.log (6 * S.count / ε) :=
        Real.log_pos (by rw [one_lt_div hε]; linarith [S.count_ge])
      have := S.horizon_pos
      positivity
    Gv_pos := by
      have : 0 < Real.log (6 * S.count / ε) :=
        Real.log_pos (by rw [one_lt_div hε]; linarith [S.count_ge])
      have := S.horizon_pos
      have := S.hv_pos
      positivity }

/-- **Any failure allowance is met.** With the tuned positive amplitudes the corridor event, on
which IV follows the prescribed schedule, has probability at least `1 − ε`. -/
theorem tuned_probability {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    1 - ε ≤ G.μ.real {ω | (S.tuned ε hε hε1).Corridor G hG ω} := by
  set T := S.tuned ε hε hε1
  have h := T.corridor_probability G hG
  set L := Real.log (6 * S.count / ε)
  have hL : 0 < L := Real.log_pos (by rw [one_lt_div hε]; linarith [S.count_ge])
  have hH := S.horizon_pos
  have hT1 : T.horizon = S.horizon := rfl
  have hT2 : T.count = S.count := rfl
  have hT3 : T.hv = S.hv := rfl
  have hs : Real.sqrt (2 * S.horizon * L) ^ 2 = 2 * S.horizon * L :=
    Real.sq_sqrt (by positivity)
  have hx : (1 / 4 : ℝ) ^ 2 / (2 * T.Gx ^ 2 * T.horizon) = L := by
    change (1 / 4 : ℝ) ^ 2 / (2 * ((1 / 4) / Real.sqrt (2 * S.horizon * L)) ^ 2 * S.horizon) = L
    rw [div_pow (1 / 4 : ℝ) (Real.sqrt (2 * S.horizon * L)), hs]
    field_simp
  have hvv : T.hv ^ 2 / (2 * T.Gv ^ 2 * T.horizon) = L := by
    have := S.hv_pos
    change S.hv ^ 2 / (2 * (S.hv / Real.sqrt (2 * S.horizon * L)) ^ 2 * S.horizon) = L
    rw [div_pow S.hv (Real.sqrt (2 * S.horizon * L)), hs]
    field_simp
  have hexp : Real.exp (-L) = ε / (6 * S.count) := by
    rw [Real.exp_neg, Real.exp_log (by have := S.count_ge; positivity), inv_div]
  rw [hx, hvv, hexp, hT2] at h
  have hc := S.count_ge
  have : 2 * S.count * (ε / (6 * S.count)) + 4 * S.count * (ε / (6 * S.count)) = ε := by
    field_simp; ring
  linarith

end Schedule

end
end MindFormal.A1029AttentionTiming
