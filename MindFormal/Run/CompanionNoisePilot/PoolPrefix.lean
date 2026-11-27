import MindFormal.Run.CompanionNoisePilot.PoolMonitor
import MindFormal.Tools.CompanionNoisePilot.FilterBounds
set_option linter.style.header false

namespace MindFormal.CompanionNoisePilot
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {G : PhysicalGlobalData 2 2 Unit Unit} {a : ℝ}

/-- Native full-pool and full-II estimates improve every common closed
prefix to the strict first-exit walls. Reflection at the receiver's zero
start is included in the two-innovation activity error. -/
theorem PoolSetup.prefix_estimates (P : PoolSetup G a) (hξ : PoolTube G)
    {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1)
    (hb : ∀ j s, s ∈ Icc (0 : ℝ) T → poolMonitor G a j s ≤ 1) :
    (∀ s ∈ Icc (0 : ℝ) T, 18 / 25 ≤ mindActivity (G.state s) 0) ∧
    (∀ s ∈ Icc (0 : ℝ) T, mindActivity (G.state s) 1 ≤ 1 / 500) ∧
    (∀ j, |mindRelation (G.state T) 0 j| < a / 100) ∧
    (∀ j, |mindRelation (G.state T) 1 j - (if j = 0 then 1 else 0)| < 1 / 500) ∧
    (∀ s ∈ Icc (0 : ℝ) T, G.target 1 s = 0 ∧ 361 / 500 ≤ G.target 0 s) := by
  have hbox := P.monitor_box hξ hT.2 hb
  have hq := P.focus_prefix hT.2 hbox.1 hbox.2.1
  have htargets (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      G.target 1 s = 0 ∧ 361 / 500 ≤ G.target 0 s := by
    have hh := (hbox.2.2 s hs).targets P.gain (G.pulse s) (hq s hs).1 (hq s hs).2
      (P.monitor_trace hbox.2.1 hs)
    simpa only [PhysicalGlobalData.target, P.data, P.input] using hh
  have hxi (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      18 / 25 ≤ mindActivity (G.state s) 0 := by
    have hn := G.activity_near_targetConv 0 (fun u hu ↦ hξ.1 u hu 0) s
      ⟨hs.1, hs.2.trans hT.2⟩
    have hl : 361 / 500 ≤ G.targetConv 0 s := by
      unfold PhysicalGlobalData.targetConv
      have hx0 : (361 / 500 : ℝ) ≤ mindActivity (G.state 0) 0 := by
        rw [P.start]; norm_num [poolStart, mindActivity]
      exact expConv_lower G.data.activity.ν_pos hs.1 hx0 (G.target_integrable 0 hs.1)
        (fun u hu ↦ (htargets u ⟨hu.1, hu.2.trans hs.2⟩).2)
    linarith [(abs_le.mp hn).1]
  have hxj (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
      mindActivity (G.state s) 1 ≤ 1 / 500 := by
    have hn := G.activity_near_targetConv 1 (fun u hu ↦ hξ.1 u hu 1) s
      ⟨hs.1, hs.2.trans hT.2⟩
    have hz : G.targetConv 1 s = 0 := by
      unfold PhysicalGlobalData.targetConv
      have hx0 : mindActivity (G.state 0) 1 = 0 := by
        rw [P.start]; norm_num [poolStart, mindActivity]
      rw [hx0]
      exact expConv_zero_target hs.1 (fun u hu ↦ (htargets u ⟨hu.1, hu.2.trans hs.2⟩).1)
    rw [hz] at hn
    linarith [(abs_le.mp hn).2]
  have hw (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :=
    (hbox.2.2 s hs).writers P.gain (G.pulse s) (hq s hs).1 (hq s hs).2
  refine ⟨hxi, hxj, ?_, ?_, htargets⟩
  · intro j
    have he := G.coord_bound (.inl (0,j)) rfl hT.1 (K :=
      (1 / 1000000 : ℝ) * (47 / 100 * a + 41 / 100)) (by
        intro s hs
        rw [P.data, P.input]
        exact (hw s ⟨hs.1.le, hs.2.le⟩).1 j)
    have hz : mindRelation (G.state 0) 0 j = 0 := by
      rw [P.start]; fin_cases j <;> norm_num [poolStart, mindRelation]
    change |mindRelation (G.state T) 0 j - mindRelation (G.state 0) 0 j| ≤ _ at he
    rw [hz, sub_zero] at he
    have hK : 0 ≤ (1 / 1000000 : ℝ) * (47 / 100 * a + 41 / 100) := by
      have := P.gain
      positivity
    have hm := mul_le_mul_of_nonneg_left hT.2 hK
    have hn := hξ.2.1 T hT 0 j
    nlinarith [P.gain]
  · intro j
    have he := G.coord_bound (.inl (1,j)) rfl hT.1 (K := (42 / 100000000 : ℝ)) (by
      intro s hs
      rw [P.data, P.input]
      exact (hw s ⟨hs.1.le, hs.2.le⟩).2 j)
    have hz : mindRelation (G.state 0) 1 j = (if j = 0 then 1 else 0) := by
      rw [P.start]; fin_cases j <;> norm_num [poolStart, mindRelation]
    change |mindRelation (G.state T) 1 j - mindRelation (G.state 0) 1 j| ≤ _ at he
    rw [hz] at he
    have hn := hξ.2.1 T hT 1 j
    linarith [hT.2]

end
end MindFormal.CompanionNoisePilot
