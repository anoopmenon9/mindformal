import MindFormal.Example.A617PaperConsumers.BankReturn

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Filter Topology Page
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def valueCorrection (z : MindState (Fin 32) 2 (Fin 2) Unit) (a b : Fin 2) : ℝ :=
  ∑ j, (traceRate * (mindActivity z j - mindTrace z j ()) -
    mindTrace z j () / (if a = 0 then 1 else 2)) * mindValue z j b a

theorem residual_eq (noise : ℝ) (u : Fin 32 → ℝ)
    (z : MindState (Fin 32) 2 (Fin 2) Unit) (hz : PhysicalMindState z) (a b : Fin 2) :
    assembledResidual (canonicalPresenceData (mind noise).drift) u z a b =
      u (port b) + valueCorrection z a b := by
  have hg (j : Fin 32) : canonicalPresenceGradient (mind noise).presence
      (mindTrace z j) () = 1 := by
    change (base.drift base_admissible).presenceDerivative (mindTrace z j) () = 1
    simpa only [base, Rat.cast_one] using
      base.presenceDerivative_eq base_admissible (mindTrace z j) (hz.2 j) ()
  have hr : (mind noise).drift.reward u b = u (port b) := by
    change (∑ i : {i // i ∈ base.primary}, (base.delivery b i.val : ℝ) * u i.val) = _
    rw [Finset.sum_coe_sort base.primary (fun i ↦ (base.delivery b i : ℝ) * u i)]
    fin_cases b <;> norm_num [base, port]
  change (mind noise).drift.reward u b + _ = _
  rw [hr]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hrate : (mind noise).rate () = traceRate := by
    norm_num [mind, RationalMind.toInstance, base]
  have hτ : (mind noise).τ a = (if a = 0 then (1 : ℝ) else 2) := by
    fin_cases a <;> norm_num [mind, RationalMind.toInstance, base]
  have hp : (mind noise).presence (mindTrace z j) = mindTrace z j () := by
    simp [mind, RationalMind.toInstance, base]
  simp only [assembledPresenceRate, canonicalPresenceData, EquationInstance.drift,
    Finset.univ_unique, Finset.sum_singleton, hg, one_mul, hrate, hτ, hp]

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0)
  (reverse : Bool) (q : Fin 11) (f : Occupants) (hf : OccupantsAllowed f) (ω : Ω)
local notation "W" => world noise B reverse q f hf
local notation "E" => experimentWorld noise hs B hB H (world noise B reverse q f hf)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld noise hs B hB H (world noise B reverse q f hf)) ω

theorem initial_input_zero (hω : (E).own.data.toPhysicalNoiseData.Good ω) :
    (G).input 0 = 0 := by
  have hteach : teachingDisplay reverse 0 = 0 := by
    apply pulse_zero teachingStart teachingEnd (teachingVector reverse) teaching_order
    intro k hk
    have hh : 0 ≤ teachingStart k := by dsimp [teachingStart]; positivity
    exact (not_lt_of_ge hh) hk.1
  funext i
  rw [input_from_record noise hs B hB H reverse q f hf ω hω 0 (by norm_num)]
  norm_num [received, hteach, ready]

theorem primary_input_positive (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 25) : ε / 4 ≤ (G).input t (port 0) := by
  rw [input_from_record noise hs B hB H reverse q f hf ω hω t ⟨ht.1.le, ht.2⟩]
  let hist := actionPast t (nativeActionHistory ((G).native 25 false))
  have hb : 0 ≤ if t ≤ ready then teachingDisplay reverse t (port 0)
      else queryVector q (port 0) := by
    split_ifs
    · exact (teaching_display_bounds reverse t (port 0)).1
    · unfold queryVector; split_ifs <;> norm_num
  have hret : 0 ≤ if (ready : ℝ) < t ∧ returned f hist (port 0) then (1 : ℝ) else 0 := by
    split_ifs <;> norm_num
  have hp : ε / 4 ≤ feedback hist (port 0) := by
    simp only [feedback, ↓reduceIte]
    have hh : 0 ≤ primaryParity hist := by dsimp [primaryParity]; positivity
    have hε := ε_pos
    nlinarith
  change ε / 4 ≤ (if t ≤ ready then teachingDisplay reverse t (port 0)
    else queryVector q (port 0)) +
    (if (ready : ℝ) < t ∧ returned f hist (port 0) then 1 else 0) +
    (if 0 < t then feedback hist (port 0) else 0)
  rw [ite_eq_left ht.1]
  linarith only [hb, hret, hp]

/-- The complete III correction is continuous from the zero state. Positive
received primary input therefore makes the actual gain exceed its initial
value on the original run, even with all signed value innovations present. -/
theorem actual_gain_moves (hω : (E).own.data.toPhysicalNoiseData.Good ω) :
    actualGain G 0 = m ∧ ∃ t ∈ Ioc (0 : ℝ) 25, m < actualGain G t := by
  have hz : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hres0 a b : assembledResidual (G).data ((G).input 0) ((G).state 0) a b = 0 := by
    change assembledResidual (canonicalPresenceData (mind noise).drift)
      ((G).input 0) ((G).state 0) a b = 0
    rw [residual_eq noise ((G).input 0) ((G).state 0) ((G).realPath 0).property,
      initial_input_zero noise hs B hB H reverse q f hf ω hω, hz]
    simp [valueCorrection, mindActivity, mindTrace, mindValue]
  have hgain0 : actualGain G 0 = m := by
    change gain m ε (fun a b ↦ |assembledResidual (G).data ((G).input 0)
      ((G).state 0) a b|) = m
    simp [hres0, gain, magnitude, mean, Saturation.magnitude, Saturation.ratio]
  refine ⟨hgain0, ?_⟩
  let C : ℝ → ℝ := fun t ↦ valueCorrection ((G).state t) 0 0
  have hC : Continuous C := by unfold C valueCorrection mindActivity mindTrace mindValue; fun_prop
  have hC0 : C 0 = 0 := by simp [C, valueCorrection, hz, mindActivity, mindTrace, mindValue]
  have hn : {t : ℝ | - (ε / 8) < C t} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const hC).mem_nhds (by
      change - (ε / 8) < C 0
      rw [hC0]
      exact neg_neg_of_pos (div_pos ε_pos (by norm_num)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let t : ℝ := min (δ / 2) 1
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have ht25 : t ≤ 25 := (min_le_right _ _).trans (by norm_num)
  have hCt : -(ε / 8) < C t := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; exact htδ)
  have hres : 0 < assembledResidual (G).data ((G).input t) ((G).state t) 0 0 := by
    change 0 < assembledResidual (canonicalPresenceData (mind noise).drift)
      ((G).input t) ((G).state t) 0 0
    rw [residual_eq noise ((G).input t) ((G).state t) ((G).realPath t).property]
    change 0 < (G).input t (port 0) + C t
    have hh := primary_input_positive noise hs B hB H reverse q f hf ω hω ⟨ht, ht25⟩
    linarith [ε_pos]
  let z : Values := fun a b ↦ |assembledResidual (G).data ((G).input t) ((G).state t) a b|
  have hz00 : 0 < Saturation.magnitude (z 0 0) := by
    exact div_pos (abs_pos.mpr (abs_pos.mpr hres.ne').ne') (by positivity)
  have hz01 := (Saturation.ratio_bounds (abs_nonneg (z 0 1))).1
  have hz10 := (Saturation.ratio_bounds (abs_nonneg (z 1 0))).1
  have hz11 := (Saturation.ratio_bounds (abs_nonneg (z 1 1))).1
  have hmag : 0 < magnitude z := by
    dsimp only [magnitude, mean, Saturation.magnitude] at hz00 ⊢
    linarith only [hz00, hz01, hz10, hz11]
  refine ⟨t, ⟨ht, ht25⟩, ?_⟩
  change m < gain m ε z
  have hh := mul_pos m_pos (mul_pos ε_pos hmag)
  dsimp only [gain]
  nlinarith only [hh]

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
