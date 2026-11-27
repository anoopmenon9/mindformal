import MindFormal.Example.A617PaperConsumers.FormationAlgebra
import MindFormal.Run.A617PaperConsumers.FormationBarriers

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]
    (ε noise : ℝ) (hε : 0 < ε) (hs : 0 < noise)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (W : ConstructedWorld (mind ε noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld ε noise hε hs B hB horizon W) ω

/-- The outside focus restriction is derived from the actual native IV
record on the prefix. It is never an imposed focus schedule. -/
theorem outside_pulse_zero {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → (G).x s i ≤ 1 / 100)
    {s : ℝ} (hs' : s ∈ Icc 0 t) (i : Fin 6) (hi : 2 ≤ i.val) :
    (G).pulse s i = 0 := by
  apply actual_focus_excluded (G) (H := ⟨t, ht⟩) (fun i ↦ 2 ≤ i.val) ?_ hs' i hi
  intro r hr j hj
  have hh := hx r hr j hj
  have hα : (G).reads.awarenessBar = (1 / 20 : ℝ) := by
    change (mind ε noise).reads.awarenessBar = _
    norm_num [mind, base, RationalMind.toInstance]
  rw [hα]
  linarith only [hh]

/-- On the provisional outside-row face, the full pool clips every
outside target. This yields a much smaller activity/trace bound and closes
the native awareness restriction used above. -/
theorem outside_caps {t b : ℝ} (ht : t ∈ Icc (0 : ℝ) horizon)
    (hε1 : ε ≤ 1 / 10 ^ 12) (hb : 0 ≤ b) (hbx : b ≤ 1 / 2000)
    (hξ : ∀ r ∈ Icc 0 t, ∀ i, |(G).driver r.toNNReal (.inr (.inl i))| ≤ b)
    (hvalues : ∀ r ∈ Icc 0 t, ∀ i k, |(G).v r i k ()| ≤ ε)
    (hinput : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → (G).input r i ≤ 2 * ε)
    (hquiet : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → (G).x r i ≤ 1 / 100)
    (hW : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → ∀ j,
      (G).W r i j ≤ 1 / 10 ^ 6) :
    (∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val → (G).target i r = 0) ∧
      ∀ r ∈ Icc 0 t, ∀ i : Fin 6, 2 ≤ i.val →
        (G).x r i ≤ 2 * b ∧ (G).r r i () ≤ 2 * b := by
  have hcaps := activity_trace_caps ε noise hε hs B hB W ω hb
    (X := 901 / 1000) (by linarith) hξ
  have htarget r (hr : r ∈ Icc 0 t) i (hi : 2 ≤ i.val) : (G).target i r = 0 := by
    have hq := outside_pulse_zero ε noise hε hs B hB W ω ht.1 hquiet hr i hi
    have hd := drive_small_values hε.le ((G).input_nonneg r i)
      ((G).pulse_mem r i) ((G).v r i) (hvalues r hr i)
    have hpred := prediction_upper ((G).W r i) ((G).x r)
      (fun j ↦ (hcaps r hr j).1) (hW r hr i hi) (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 6)
    have hraw : (G).J r i ≤ 1 / 10 := by
      rw [raw_formula ε noise hε hs B hB W ω]
      apply max_le ?_ (by norm_num)
      rw [hq] at hd ⊢
      have hr' : (G).r r i () ≤ 901 / 1000 := (hcaps r hr i).2.2
      nlinarith only [hd.2, hinput r hr i hi, hpred, hr', hε1]
    change normalizedTarget (G).data.activity.σ (G).data.activity.g ((G).J r) i = 0
    rw [(physical_constants ε noise hε hs B hB W ω).2.1,
      (physical_constants ε noise hε hs B hB W ω).2.2.1]
    exact outside_target_zero ((G).J r) (fun j ↦ (G).data.transform.nonneg _) i hraw
  have hx r (hr : r ∈ Icc 0 t) i (hi : 2 ≤ i.val) : (G).x r i ≤ 2 * b := by
    have hh := (G).activity_from_bounds i le_rfl hr.1 le_rfl le_rfl le_rfl hb
      (fun s hs ↦ by rw [htarget s ⟨hs.1.le, hs.2.trans hr.2⟩ i hi]; exact ⟨le_rfl, le_rfl⟩)
      (by
        intro s hs
        simpa only [Real.toNNReal_zero, (G).driver_zero, Pi.zero_apply, sub_zero]
          using hξ s ⟨hs.1, hs.2.trans hr.2⟩ i)
    rw [initial_x ε noise hε hs B hB W ω] at hh
    change mindActivity ((G).state r) i ≤ 2 * b
    simpa only [referenceActivity, sub_zero, zero_mul, zero_add] using hh.2
  refine ⟨htarget, ?_⟩
  intro r hr i hi
  refine ⟨hx r hr i hi, ?_⟩
  apply single_trace_cap (G) i () le_rfl hr.1 ?_
    (fun s hs ↦ hx s ⟨hs.1, hs.2.trans hr.2⟩ i hi)
  rw [initial_r ε noise hε hs B hB W ω]
  positivity

end
end MindFormal.A617PaperConsumers.Formation
