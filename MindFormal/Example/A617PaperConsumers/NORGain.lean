import MindFormal.Example.A617PaperConsumers.NORReadbackResult
import MindFormal.Run.ActualWriting

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def valueCorrection {N : ℕ} (z : MindState (Fin N) 2 (Fin 2) Unit) (a b : Fin 2) : ℝ :=
  ∑ j, ((mindActivity z j - mindTrace z j ()) -
    mindTrace z j () / (if a = 0 then 1 else 2)) * mindValue z j b a

theorem residual_eq {N : ℕ} (hN : 5 ≤ N) (noise : ℝ) (u : Fin N → ℝ)
    (z : MindState (Fin N) 2 (Fin 2) Unit) (hz : PhysicalMindState z) (a b : Fin 2) :
    assembledResidual (canonicalPresenceData (mind hN noise).drift) u z a b =
      u (port hN b) + valueCorrection z a b := by
  have hg (j : Fin N) : canonicalPresenceGradient (mind hN noise).presence
      (mindTrace z j) () = 1 := by
    change ((base hN).drift (base_admissible hN)).presenceDerivative (mindTrace z j) () = 1
    simpa only [base, Rat.cast_one] using
      (base hN).presenceDerivative_eq (base_admissible hN) (mindTrace z j) (hz.2 j) ()
  have hr : (mind hN noise).drift.reward u b = u (port hN b) := by
    change (∑ i : {i // i ∈ (base hN).primary}, ((base hN).delivery b i.val : ℝ) * u i.val) = _
    rw [Finset.sum_coe_sort (base hN).primary (fun i ↦ ((base hN).delivery b i : ℝ) * u i)]
    fin_cases b <;> simp [base, port]
  change (mind hN noise).drift.reward u b + _ = _
  rw [hr]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hrate : (mind hN noise).rate () = 1 := by
    norm_num [mind, RationalMind.toInstance, base]
  have hτ : (mind hN noise).τ a = (if a = 0 then (1 : ℝ) else 2) := by
    fin_cases a <;> norm_num [mind, RationalMind.toInstance, base]
  have hp : (mind hN noise).presence (mindTrace z j) = mindTrace z j () := by
    simp [mind, RationalMind.toInstance, base]
  simp only [assembledPresenceRate, canonicalPresenceData, EquationInstance.drift,
    Finset.univ_unique, Finset.sum_singleton, hg, one_mul, hrate, hτ, hp]

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
    (hN : 5 ≤ N) (noise : ℝ) (hs : 0 < noise) (P : PageBank.Program M n)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B) (H : ℝ≥0) (ω : Ω)
local notation "E" => experiment hN noise hs P B hB H
local notation "G" => StateExperiment.supportHistory
  (experiment hN noise hs P B hB H) ω

theorem initial_input_zero (hω : (E).own.data.toPhysicalNoiseData.Good ω) :
    (G).input 0 = 0 := by
  rw [physicalGlobal_input_eq G H 0 (by simp)]
  unfold PhysicalWorld.input
  rw [max_eq_left le_rfl]
  change (if (E).own.data.toPhysicalNoiseData.Good ω then _ else 0) = 0
  rw [ite_eq_left hω]
  change (fun m : Bool × ReceivedMode n ↦ if m.1 then menu hN m.2 else 0)
    ((Fintype.equivFin (Bool × ReceivedMode n)).symm
      ((Fintype.equivFin (Bool × ReceivedMode n)) (decide (0 < (0 : ℝ)), _))) = 0
  simp only [Equiv.symm_apply_apply, lt_self_iff_false, decide_false, Bool.false_eq_true, ite_false]

theorem primary_input_positive (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) H) : 1 / 4 ≤ (G).input t (port hN 0) := by
  rw [input_from_record hN noise hs P B hB H ω hω H t ⟨ht.1.le, ht.2⟩ ht.1]
  let m := receivedMode P (actionPast t ((((G).toFinite H).coupledHistory false).val))
  have hp : port hN 0 ≠ port hN 1 := by norm_num [port, Fin.ext_iff]
  change 1 / 4 ≤ menu hN m (port hN 0)
  rcases m with ⟨_ | (_ | ⟨j, a, b⟩), v, c⟩ <;>
    simp only [menu, display_at_port, readback_at_port, ite_true,
      ite_eq_right hp, add_zero, zero_add] <;>
    cases v <;> cases c <;> norm_num [primaryLevel]

/-- The complete III correction is continuous from the zero state. Positive
received primary input therefore makes the actual gain exceed its initial
value on the original run, even with all signed value innovations present. -/
theorem actual_gain_moves (hH : (0 : ℝ) < H)
    (hω : (E).own.data.toPhysicalNoiseData.Good ω) :
    actualGain G 0 = (1 / 100 : ℝ) / (2 * N ^ 2) ∧
      ∃ t ∈ Ioc (0 : ℝ) H, (1 / 100 : ℝ) / (2 * N ^ 2) < actualGain G t := by
  let m : ℝ := (1 / 100 : ℝ) / (2 * N ^ 2)
  have hm : 0 < m := base_gain_pos hN
  have hz : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hres0 a b : assembledResidual (G).data ((G).input 0) ((G).state 0) a b = 0 := by
    change assembledResidual (canonicalPresenceData (mind hN noise).drift)
      ((G).input 0) ((G).state 0) a b = 0
    rw [residual_eq hN noise ((G).input 0) ((G).state 0) ((G).realPath 0).property,
      initial_input_zero hN noise hs P B hB H ω hω, hz]
    simp [valueCorrection, mindActivity, mindTrace, mindValue]
  have hgain0 : actualGain G 0 = m := by
    change gain m 1 (fun a b ↦ |assembledResidual (G).data ((G).input 0)
      ((G).state 0) a b|) = m
    simp [hres0, gain, magnitude, mean, Saturation.magnitude, Saturation.ratio]
  refine ⟨hgain0, ?_⟩
  let C : ℝ → ℝ := fun t ↦ valueCorrection ((G).state t) 0 0
  have hC : Continuous C := by unfold C valueCorrection mindActivity mindTrace mindValue; fun_prop
  have hC0 : C 0 = 0 := by simp [C, valueCorrection, hz, mindActivity, mindTrace, mindValue]
  have hn : {t : ℝ | - (1 / 8 : ℝ) < C t} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const hC).mem_nhds (by
      change - (1 / 8 : ℝ) < C 0
      rw [hC0]
      exact by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let t : ℝ := min (δ / 2) (H / 2)
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have htH : t ≤ H := (min_le_right _ _).trans (by linarith)
  have hCt : -(1 / 8 : ℝ) < C t := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]; exact htδ)
  have hres : 0 < assembledResidual (G).data ((G).input t) ((G).state t) 0 0 := by
    change 0 < assembledResidual (canonicalPresenceData (mind hN noise).drift)
      ((G).input t) ((G).state t) 0 0
    rw [residual_eq hN noise ((G).input t) ((G).state t) ((G).realPath t).property]
    change 0 < (G).input t (port hN 0) + C t
    have hh := primary_input_positive hN noise hs P B hB H ω hω ⟨ht, htH⟩
    linarith
  let z : Values := fun a b ↦ |assembledResidual (G).data ((G).input t) ((G).state t) a b|
  have hz00 : 0 < Saturation.magnitude (z 0 0) := by
    exact div_pos (abs_pos.mpr (abs_pos.mpr hres.ne').ne') (by positivity)
  have hz01 := (Saturation.ratio_bounds (abs_nonneg (z 0 1))).1
  have hz10 := (Saturation.ratio_bounds (abs_nonneg (z 1 0))).1
  have hz11 := (Saturation.ratio_bounds (abs_nonneg (z 1 1))).1
  have hmag : 0 < magnitude z := by
    dsimp only [magnitude, mean, Saturation.magnitude] at hz00 ⊢
    linarith only [hz00, hz01, hz10, hz11]
  refine ⟨t, ⟨ht, htH⟩, ?_⟩
  change m < gain m 1 z
  have hh := mul_pos hm hmag
  dsimp only [gain]
  nlinarith only [hh]


/-- Intersecting with the original full-measure construction event exposes
actual gain variation without charging an extra value-noise excursion. -/
theorem actual_gain_event {Q : Ω → Prop} {good : Set Ω} {error : ℝ}
    (hH : (0 : ℝ) < H) (hm : MeasurableSet good)
    (hb : B.μ.real goodᶜ < error) (hc : ∀ ω ∈ good, Q ω) :
    ∃ A : Set Ω, MeasurableSet A ∧ B.μ.real Aᶜ < error ∧
      ∀ ω ∈ A, Q ω ∧
        (actualGain ((experiment hN noise hs P B hB H).supportHistory ω) 0 =
          (1 / 100 : ℝ) / (2 * N ^ 2) ∧
          ∃ t ∈ Ioc (0 : ℝ) H,
            (1 / 100 : ℝ) / (2 * N ^ 2) <
              actualGain ((experiment hN noise hs P B hB H).supportHistory ω) t) := by
  let F := experiment hN noise hs P B hB H
  let A := good ∩ {ω | F.own.data.toPhysicalNoiseData.Good ω}
  have hA : MeasurableSet A := hm.inter ((B.filtration.le 0) _
    (physicalBrownian_good_measurable F.own.data.toPhysicalNoiseData))
  have he : Aᶜ =ᵐ[B.μ] goodᶜ := by
    filter_upwards [physicalBrownian_good_ae F.own.data.toPhysicalNoiseData] with ω hω
    simp only [A, mem_compl_iff, mem_inter_iff, mem_ofPred_eq, hω, and_true]
  refine ⟨A, hA, (measureReal_congr he).trans_lt hb, ?_⟩
  intro ω hω
  exact ⟨hc ω hω.1, actual_gain_moves hN noise hs P B hB H ω hH hω.2⟩


end
end MindFormal.A617PaperConsumers.Moving.NOR
