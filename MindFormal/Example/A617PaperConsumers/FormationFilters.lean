import MindFormal.Example.A617PaperConsumers.FormationStrongTargets
import MindFormal.Example.ChoicePreparations.CycleCalculus
import MindFormal.Example.PageBankArithmetic

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Formation
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- A numerical exponential bound proved from the installed rational bound. -/
theorem exp_neg_eight : Real.exp (-8) < (1 / 2000 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le PageBank.exp_neg_one_bound.le 8
  have he : Real.exp (-8) = Real.exp (-1) ^ 8 := by rw [ ← Real.exp_nat_mul]; norm_num
  rw [he]
  exact h.trans_lt (by norm_num)

theorem exp_neg_seven : Real.exp (-7) < (1 / 1000 : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (-1)).le PageBank.exp_neg_one_bound.le 7
  have he : Real.exp (-7) = Real.exp (-1) ^ 7 := by rw [ ← Real.exp_nat_mul]; norm_num
  rw [he]
  exact h.trans_lt (by norm_num)

/-- The trace is the complete D4 convolution of the actual activity.
The phase-start trace is retained by the restart identity. -/
theorem trace_lower_from {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (G : PhysicalGlobalData N n T Λ) (i : Fin N) (l : Λ)
    {a t c : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (hl : 0 < G.data.rate l)
    (hx : ∀ s ∈ Icc a t, c ≤ mindActivity (G.state s) i) :
    c + (mindTrace (G.state a) i l - c) * Real.exp (-G.data.rate l * (t - a)) ≤
      mindTrace (G.state t) i l := by
  have hc : Continuous (fun s ↦ mindActivity (G.state s) i) := by
    unfold mindActivity
    fun_prop
  have he s (hs : 0 ≤ s) : mindTrace (G.state s) i l =
      expConv (G.data.rate l) (mindTrace (G.state 0) i l)
        (fun r ↦ mindActivity (G.state r) i) s := by
    rw [A595Carried.actual_trace_convolution G i l hs, expConv_eq]
  have hh := ChoicePreparations.Cycle.convolution_lower (x0 := mindTrace (G.state 0) i l) hl ha hat
    (hc.intervalIntegrable 0 t) hx
  rw [ ← he a ha, ← he t (ha.trans hat)] at hh
  exact hh

variable {Ω : Type*} [MeasurableSpace Ω]
    (ε noise : ℝ) (hε : 0 < ε) (hs : 0 < noise)
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (W : ConstructedWorld (mind ε noise) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld ε noise hε hs B hB horizon W) ω

/-- Full native activity and trace startup after a bounded strong target.
The original activity innovation, including its zero endpoint, is retained. -/
theorem strong_filter_startup {t b : ℝ} (ht : 1 ≤ t)
    (hb : 0 ≤ b) (hb1 : b ≤ 1 / 10 ^ 12)
    (hξ : ∀ r ∈ Icc 0 t, ∀ i, |(G).driver r.toNNReal (.inr (.inl i))| ≤ b)
    (hT : ∀ r ∈ Icc 0 t, ∀ i : Fin 6, i.val < 2 →
      379 / 1000 ≤ (G).target i r ∧ (G).target i r ≤ 416 / 1000) :
    ∀ i : Fin 6, i.val < 2 →
      378 / 1000 ≤ (G).x t i ∧ 378 / 1000 ≤ (G).r t i () := by
  have hν := (physical_constants ε noise hε hs B hB W ω).1
  have hrate := (physical_constants ε noise hε hs B hB W ω).2.2.2.1
  have hx r (hr : r ∈ Icc (1 / 5 : ℝ) t) i (hi : i.val < 2) :
      3789 / 10000 ≤ mindActivity ((G).state r) i := by
    have hh := (G).activity_from_bounds i le_rfl (by linarith only [hr.1])
      (by norm_num : (0 : ℝ) ≤ 379 / 1000) (by norm_num : (0 : ℝ) ≤ 416 / 1000)
      (by norm_num : (379 / 1000 : ℝ) ≤ 416 / 1000) hb
      (fun s hs' ↦ hT s ⟨hs'.1.le, hs'.2.trans hr.2⟩ i hi)
      (by
        intro s hs'
        simpa only [Real.toNNReal_zero, (G).driver_zero, Pi.zero_apply, sub_zero]
          using hξ s ⟨hs'.1, hs'.2.trans hr.2⟩ i)
    rw [initial_x ε noise hε hs B hB W ω i, hν] at hh
    have he : Real.exp (-(100 : ℝ) * (r - 0)) ≤ 1 / 20000 :=
      (Real.exp_le_exp.mpr (by linarith only [hr.1])).trans PageBank.exp_neg_ten_bound.le
    dsimp only [referenceActivity] at hh
    nlinarith only [hh.1, he, hb1]
  intro i hi
  have hxt := hx t ⟨by linarith only [ht], le_rfl⟩ i hi
  refine ⟨by change _ ≤ mindActivity ((G).state t) i; linarith only [hxt], ?_⟩
  have hh := trace_lower_from (G) i () (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by linarith only [ht] : (1 / 5 : ℝ) ≤ t) (by rw [hrate]; norm_num)
    (fun s hs' ↦ hx s hs' i hi)
  rw [hrate] at hh
  have he : Real.exp (-(10 : ℝ) * (t - 1 / 5)) ≤ 1 / 2000 :=
    (Real.exp_le_exp.mpr (by linarith only [ht])).trans exp_neg_eight.le
  have hr0 : 0 ≤ mindTrace ((G).state (1 / 5)) i () := ((G).realPath (1 / 5)).property.2 i ()
  have he0 : 0 ≤ Real.exp (-(10 : ℝ) * (t - 1 / 5)) := (Real.exp_pos _).le
  change (378 / 1000 : ℝ) ≤ mindTrace ((G).state t) i ()
  nlinarith only [hh, he, hr0, he0]

end
end MindFormal.A617PaperConsumers.Formation
