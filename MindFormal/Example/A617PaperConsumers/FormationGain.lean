import MindFormal.Example.A617PaperConsumers.FormationEarlyValues
import MindFormal.Example.A617PaperConsumers.FormationDeliveries

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- A delivery step changes actual gain when the complete, continuous III
feedback is small at the step. No conclusion about gain is supplied. -/
theorem gain_delivery_step {ε d H : ℝ} (hε : 0 < ε) (hd : d < H)
    (C : ℝ → Fin 2 → ℝ) (hc : Continuous C)
    (hb : ∀ k, |C d k| ≤ ε / 2) :
    ∃ t ∈ Ioc d H,
      gain ε (fun _ k ↦ |ε + C d k|) <
        gain ε (fun _ k ↦ |2 * ε + C t k|) := by
  have hn : {t : ℝ | ∀ k : Fin 2, C d k - ε / 4 < C t k} ∈ 𝓝 d := by
    apply Filter.eventually_all.mpr
    intro k
    exact (isOpen_lt continuous_const ((continuous_apply k).comp hc)).mem_nhds
      (by change C d k - ε / 4 < C d k; linarith only [hε])
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let t : ℝ := d + min (δ / 2) ((H - d) / 2)
  have htd : d < t := by
    dsimp [t]
    exact lt_add_of_pos_right d (lt_min (by linarith) (by linarith))
  have htH : t ≤ H := by have := min_le_right (δ / 2) ((H - d) / 2); dsimp [t]; linarith
  have htδ : t - d < δ := by have := min_le_left (δ / 2) ((H - d) / 2); dsimp [t]; linarith
  have hCt : ∀ k : Fin 2, C d k - ε / 4 < C t k := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htd)]; exact htδ)
  have hpos k : 0 < ε + C d k := by have := (abs_le.mp (hb k)).1; linarith only [this, hε]
  have hinc k : ε + C d k < 2 * ε + C t k := by linarith only [hCt k, hε]
  have hpos' k : 0 < 2 * ε + C t k := (hpos k).trans (hinc k)
  refine ⟨t, ⟨htd, htH⟩, ?_⟩
  dsimp only [gain]
  simp only [abs_of_pos (hpos _), abs_of_pos (hpos' _)]
  have hr := Saturation.ratio_strictMono
    (add_nonneg (hpos 0).le (hpos 1).le)
    (add_nonneg (hpos' 0).le (hpos' 1).le)
    (add_lt_add (hinc 0) (hinc 1))
  exact div_lt_div_of_pos_right (add_lt_add_right (mul_lt_mul_of_pos_left hr hε) 1)
    (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω]
    (ε noise : ℝ) (hε : 0 < ε) (hs : 0 < noise)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (stage : Fin 3) (w : Word) (ω : Ω)
local notation "E" => experiment ε noise hε hs B hB (1 / 10000) stage w
local notation "G" => StateExperiment.supportHistory
  (experiment ε noise hε hs B hB (1 / 10000) stage w) ω

/-- The original positive-noise tube controls every value coordinate during
the initial delivery. Its full III feedback then proves actual gain movement,
for each of the forty-five preparations, on the continuing native run. -/
theorem actual_gain_step {b : ℝ}
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (hb : 0 ≤ b) (hbx : b ≤ 1 / 2000) (hbv : b ≤ ε / 10 ^ 12)
    (hξ : ∀ r ∈ Icc (0 : ℝ) horizon, ∀ d : Billed,
      |(G).driver r.toNNReal (billedRow d)| ≤ b) :
    ∃ t ∈ Ioc (1 / 10000 : ℝ) horizon,
      (G).gain (1 / 10000) < (G).gain t := by
  let C : ℝ → Fin 2 → ℝ := fun t k ↦ valueCorrection ((G).state t) k
  have hc : Continuous C := by
    unfold C valueCorrection mindActivity mindTrace mindValue
    fun_prop
  have hin r (hr : r ∈ Icc (0 : ℝ) horizon) k :
      (G).input r (port k) = if r ≤ 1 / 10000 then ε else 2 * ε := by
    rw [input_from_record ε noise hε hs B hB (1 / 10000) stage w ω hω r hr]
    exact received_primary ε (1 / 10000) stage w _ k
  have hxh r (hr : r ∈ Icc (0 : ℝ) (1 / 10000)) i :
      |(G).driver r.toNNReal (.inr (.inl i))| ≤ b :=
    hξ r ⟨hr.1, hr.2.trans (by norm_num [horizon])⟩ (.inr (.inl i))
  have hv := early_value_caps ε noise hε hs B hB
    (world ε hε.le noise B (1 / 10000) stage w) ω
    (show (1 / 10000 : ℝ) ∈ Icc (0 : ℝ) (1 / 10000) by constructor <;> norm_num)
    hb hbx hbv
    (by
      intro r hr k
      change |(G).input r (port k)| ≤ 2 * ε
      rw [hin r ⟨hr.1.le, hr.2.trans (by norm_num [horizon])⟩ k]
      rw [ite_eq_left hr.2, abs_of_pos hε]
      linarith only [hε])
    hxh (fun r hr a ↦ hξ r ⟨hr.1, hr.2.trans (by norm_num [horizon])⟩ (.inr (.inr a)))
  have hcaps := activity_trace_caps ε noise hε hs B hB
    (world ε hε.le noise B (1 / 10000) stage w) ω hb
    (X := 901 / 1000) (by linarith) hxh
  have hbC k : |C (1 / 10000) k| ≤ ε / 2 := by
    have hh := correction_bound ((G).state (1 / 10000)) (by positivity : 0 ≤ ε / 10 ^ 6)
      (fun i ↦ (hcaps (1 / 10000) ⟨by norm_num, le_rfl⟩ i).1)
      (fun i ↦ (hcaps (1 / 10000) ⟨by norm_num, le_rfl⟩ i).2) hv k
    change |C (1 / 10000) k| ≤ _ at hh
    linarith only [hh, hε]
  obtain ⟨t, ht, hgain⟩ := gain_delivery_step hε
    (by norm_num [horizon] : (1 / 10000 : ℝ) < horizon) C hc hbC
  have hg r (hr : r ∈ Icc (0 : ℝ) horizon) :
      (G).gain r = gain ε (fun _ k ↦ |(if r ≤ 1 / 10000 then ε else 2 * ε) + C r k|) := by
    change gain ε (fun _ k ↦
      |assembledResidual (canonicalPresenceData (mind ε noise).drift)
        ((G).input r) ((G).state r) () k|) = _
    congr 1
    funext a k
    rw [residual_eq ε noise ((G).input r) ((G).state r) ((G).realPath r).property, hin r hr k]
  refine ⟨t, ht, ?_⟩
  rw [hg (1 / 10000) ⟨by norm_num, by norm_num [horizon]⟩,
    hg t ⟨(by norm_num : (0 : ℝ) ≤ 1 / 10000).trans ht.1.le, ht.2⟩]
  simpa only [le_refl, ite_true, ite_eq_right (not_le.mpr ht.1)] using hgain

end
end MindFormal.A617PaperConsumers.Formation
