/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Run.A1647OwnNoiseCover.Pathwise
import MindFormal.Run.A1647OwnNoiseCover.Moment
import MindFormal.Tools.A699Shared.CutBrownian
import MindFormal.Tools.A695LearningValue.SourceWindowIndependence
import MindFormal.Tools.A695LearningValue.SourceWindowLaw

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A1647OwnNoiseCover

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open A1043LongRunAttention A1046GeneralNoiseAttention A699Shared A695LearningValue
open scoped NNReal ENNReal

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω]
  {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : Run hB N n T Λ) (floor : FloorOnly E) {G : Fin N → ℝ}
  {W : Fin N → ℝ≥0 → Ω → ℝ} (D : ActivityNoise E G W)
variable (clocks : CarriedClocks E)

include floor D clocks in
/-- Given the full stopped history and a small entering activity moment,
the actual native window covers all contents at the printed price. -/
theorem native_block_chance
    (hN : 0 < N)
    (F : (Fin n → T → ℝ) → ℝ) {Jb h b : ℝ}
    (hY : ∀ z, (mind E).reads.attention z = z.val.1 + F z.val.2)
    (hF : ∀ v, |F v| ≤ Jb) (hh : 0 < h)
    (hbX : Real.sqrt (2 * momentStar E G) < b)
    (hbT : 2 * (1 - (mind E).activity.g) < b)
    (hbB : 4 / 3 * (4 * h + max (mind E).reads.awarenessBar
      (max ((mind E).reads.attentionBar + Jb) (4 * h + 2 * Jb))) < b)
    {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hX : ∀ ω ∈ A, actMoment E (τ ω) ω ≤ 2 * momentStar E G) :
    ENNReal.ofReal (blockPrice E G h b) * μ A ≤
      μ (A ∩ coveredWithin E τ (blockLen E)) := by
  let L := blockLen E
  have hG := D.positive
  let hB := D.brownian
  let hC := cut_brownian_ground hB hτ
  let Z := sourceWindow hC 0 L
  let U := coverTube E G h b
  have hU : MeasurableSet U := coverTube_measurable E G h b
  have hprice : ENNReal.ofReal (blockPrice E G h b) ≤ μ (Z ⁻¹' U) := by
    rw [(sourceWindow_identDistrib hC 0 L).measure_mem_eq hU]
    exact coverTube_price E hC hN G hG hh
  have hi : @IndepFun Ω Ω (Fin N → C(Icc (0 : ℝ≥0) L, ℝ)) mΩ
      (cutFiltration hτ 0) inferInstance id Z μ :=
    @sourceWindow_independent Ω (Fin N) Ω mΩ (cutFiltration hτ 0) μ
      (cutFiltration hτ) _ inferInstance hC 0 L id measurable_id
  have hi' : Indep hτ.measurableSpace (MeasurableSpace.comap Z inferInstance) μ := by
    rw [← cutFiltration_zero hτ]
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hi
  have hm := (hi'.indepSet_of_measurableSet hA
    ((MeasurableSpace.measurableSet_comap.mpr ⟨U, hU, rfl⟩) :
      MeasurableSet[MeasurableSpace.comap Z inferInstance] (Z ⁻¹' U))).measure_inter_eq_mul
  calc
    _ ≤ μ A * μ (Z ⁻¹' U) := by
      rw [mul_comm]
      gcongr
    _ = μ (A ∩ Z ⁻¹' U) := hm.symm
    _ ≤ _ := by
      apply measure_mono_ae
      filter_upwards [sourceWindow_original hC 0 L, cutBrownian_original hB τ,
        cover_pathwise E floor clocks D F hh hY hF hbT hbB] with ω hW hcut hpath hω
      obtain ⟨hωA, hωW⟩ := hω
      refine ⟨hωA, ?_⟩
      have hstart (i : Fin N) : act E i (τ ω) ω ≤ b := by
        have hs := (activity_sq_le_moment E i (τ ω) ω).trans (hX ω hωA)
        exact (Real.le_sqrt_of_sq_le hs).trans hbX.le
      have hPt (i : Fin N) (t : Icc (0 : ℝ≥0) L) :
          Z ω i t = W i (τ ω + t) ω - W i (τ ω) ω := by
        have he := hW i t
        change Z ω i t = cutBrownian W τ i (0 + t) ω -
          cutBrownian W τ i 0 ω at he
        simpa only [zero_add, hcut, add_zero, sub_self, sub_zero] using he
      have htube : ∀ i : Fin N, ∀ t ∈ Icc (τ ω : ℝ) ((τ ω : ℝ) + (L : ℝ)),
          |G i * W i t.toNNReal ω -
            G i * W i (τ ω) ω -
              coverPath (mind E).activity.ν ((mind E).pause true) b N i (t - (τ ω : ℝ))| ≤ h := by
        intro i t ht
        let u : Icc (0 : ℝ≥0) L := ⟨(t - (τ ω : ℝ)).toNNReal, bot_le,
          Real.toNNReal_le_iff_le_coe.mpr (by linarith [ht.2])⟩
        have hu : ((u : ℝ≥0) : ℝ) = t - (τ ω : ℝ) :=
          Real.coe_toNNReal _ (sub_nonneg.mpr ht.1)
        have hs : τ ω + (u : ℝ≥0) = t.toNNReal := by
          apply NNReal.eq
          rw [NNReal.coe_add, hu, Real.coe_toNNReal _ ((τ ω).coe_nonneg.trans ht.1)]
          ring
        let w := coverPath (mind E).activity.ν ((mind E).pause true) b N i (t - (τ ω : ℝ))
        have he : |Z ω i u - w / G i| < h / G i := by
          have he := (coverTube_pointwise E G hG hh).mp hωW i u
          rwa [hu] at he
        have hd : G i * W i t.toNNReal ω -
            G i * W i (τ ω) ω = G i * Z ω i u := by
          rw [← hs, hPt i u]
          ring
        change |G i * W i t.toNNReal ω - G i * W i (τ ω) ω - w| ≤ h
        rw [hd, show G i * Z ω i u - w = G i * (Z ω i u - w / G i) by
          field_simp [(hG i).ne'], abs_mul, abs_of_pos (hG i)]
        exact (mul_lt_mul_of_pos_left he (hG i)).le.trans_eq (by field_simp [(hG i).ne'])
      exact hpath (τ ω) hstart htube

end
end MindFormal.A1647OwnNoiseCover
