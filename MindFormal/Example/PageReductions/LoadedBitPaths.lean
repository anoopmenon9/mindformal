import MindFormal.Example.PageReductions.LoadedBit
import MindFormal.Run.TraceWindowBounds
import Mathlib.Analysis.Complex.ExponentialBounds
set_option linter.style.header false

/-! A7's full value-difference equation and its noise-independent first-second
presence plateau, derived from D4 on the actual path. -/
namespace MindFormal.PageReductions.NativeBit
noncomputable section
open Set MeasureTheory
open scoped NNReal

def loadedContrast (z : MindState (Fin 1) 2 Unit Unit) : ℝ :=
  mindValue z 0 0 () - mindValue z 0 1 ()

def loadedRate (z : MindState (Fin 1) 2 Unit Unit) : ℝ :=
  SmoothPresence.slope (mindTrace z 0 ()) * (mindActivity z 0 - mindTrace z 0 ())

theorem loaded_presence_rate (z : MindState (Fin 1) 2 Unit Unit)
    (hz : PhysicalMindState z) :
    assembledPresenceRate (canonicalPresenceData loadedMind.drift) z 0 = loadedRate z := by
  change (∑ l : Unit, canonicalPresenceGradient SmoothPresence.presence
    (mindTrace z 0) l * 1 * (mindActivity z 0 - mindTrace z 0 l)) = _
  simp only [Fintype.sum_unique, canonicalPresenceGradient]
  rw [SmoothPresence.presence_fderiv _ (hz.2 0)]
  simp [loadedRate]

theorem loaded_drift_contrast (u q : Fin 1 → ℝ) (z : MindState (Fin 1) 2 Unit Unit)
    (hz : PhysicalMindState z) :
    loadedContrast (assembledDrift (canonicalPresenceData loadedMind.drift) u q z) =
      SmoothPresence.presence (mindTrace z 0) *
        (u 0 + (loadedRate z - SmoothPresence.presence (mindTrace z 0)) * loadedContrast z) := by
  change _ * 1 * (firstDelivery u 0 + ∑ j : Fin 1, (_ - _ / 1) * mindValue z j 0 ()) -
    _ * 1 * (firstDelivery u 1 + ∑ j : Fin 1, (_ - _ / 1) * mindValue z j 1 ()) = _
  simp only [Fin.sum_univ_one, div_one, mul_one]
  change SmoothPresence.presence (mindTrace z 0) *
      (u 0 + (assembledPresenceRate (canonicalPresenceData loadedMind.drift) z 0 -
        SmoothPresence.presence (mindTrace z 0)) * mindValue z 0 0 ()) -
    SmoothPresence.presence (mindTrace z 0) *
      (0 + (assembledPresenceRate (canonicalPresenceData loadedMind.drift) z 0 -
        SmoothPresence.presence (mindTrace z 0)) * mindValue z 0 1 ()) = _
  rw [loaded_presence_rate z hz]
  dsimp [loadedContrast]
  ring

/-- D4's lower envelope retains the nonzero common initial trace; no
activity/noise tube is imposed. -/
theorem trace_lower (R : PhysicalGlobalData 1 2 Unit Unit) {t : ℝ} (ht : 0 ≤ t) :
    mindTrace (R.state 0) 0 () * Real.exp (-R.data.rate () * t) ≤
      mindTrace (R.state t) 0 () := by
  have hc : Continuous (fun s ↦ mindActivity (R.state s) 0) := by
    unfold mindActivity; fun_prop
  obtain ⟨X, hX⟩ := isCompact_Icc.bddAbove_image hc.continuousOn (K := Icc 0 t)
  have hh := (physical_trace_window R 0 () le_rfl ht
    (fun s hs ↦ hX ⟨s, hs, rfl⟩)).1
  simpa only [sub_zero] using hh

variable {Ω : Type*} [MeasurableSpace Ω]

theorem loaded_plateau (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (bit : Bool) (ω : Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    SmoothPresence.presence
      (mindTrace (((loadedExperiment G hG H bit).supportHistory ω).state t) 0) = 1 ∧
    loadedRate (((loadedExperiment G hG H bit).supportHistory ω).state t) = 0 := by
  let R := (loadedExperiment G hG H bit).supportHistory ω
  have hh := trace_lower R ht.1
  rw [physicalGlobal_state_zero] at hh
  change 3 * Real.exp (-1 * t) ≤ mindTrace (R.state t) 0 () at hh
  have hmin : 1 < 3 * Real.exp (-t) := by
    have hex : Real.exp t < 3 := (Real.exp_le_exp.mpr ht.2).trans_lt Real.exp_one_lt_three
    rw [Real.exp_neg]
    exact (lt_mul_inv_iff₀ (Real.exp_pos t)).mpr (by simpa using hex)
  have hr : 1 ≤ mindTrace (R.state t) 0 () := by simp only [neg_mul, one_mul] at hh; linarith
  refine ⟨SmoothPresence.scalar_saturated hr, ?_⟩
  have hclip : SmoothPresence.clip (mindTrace (R.state t) 0 ()) = 1 :=
    min_eq_right (hr.trans (le_max_left _ _))
  change loadedRate (R.state t) = 0
  simp [loadedRate, SmoothPresence.slope, hclip]

/-- Subtracting the two complete III equations cancels exactly their shared
innovations. This interval form also applies after the delivered pulse ends. -/
theorem loaded_contrast_increment (R : PhysicalGlobalData 1 2 Unit Unit)
    (hdata : R.data = canonicalPresenceData loadedMind.drift) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t)
    (hn : ∀ s ∈ ({a, t} : Set ℝ),
      R.driver s.toNNReal (.inr (.inr (.inl (0, 0, ())))) =
        R.driver s.toNNReal (.inr (.inr (.inl (0, 1, ()))))) :
    loadedContrast (R.state t) = loadedContrast (R.state a) +
      ∫ s in a..t, SmoothPresence.presence (mindTrace (R.state s) 0) *
        (R.input s 0 + (loadedRate (R.state s) -
          SmoothPresence.presence (mindTrace (R.state s) 0)) * loadedContrast (R.state s)) := by
  have h0 := physicalGlobal_increment R (.inr (.inr (.inl (0, 0, ())))) rfl ha hat
  have h1 := physicalGlobal_increment R (.inr (.inr (.inl (0, 1, ())))) rfl ha hat
  have hi := intervalIntegral.integral_sub
    (physicalGlobal_drift_coordinate_integrable R (.inr (.inr (.inl (0, 0, ())))) ha hat)
    (physicalGlobal_drift_coordinate_integrable R (.inr (.inr (.inl (0, 1, ())))) ha hat)
  have he : (fun s ↦ SmoothPresence.presence (mindTrace (R.state s) 0) *
      (R.input s 0 + (loadedRate (R.state s) - SmoothPresence.presence (mindTrace (R.state s) 0)) *
        loadedContrast (R.state s))) =
      fun s ↦ loadedContrast (assembledDrift R.data (R.input s) (R.pulse s) (R.state s)) := by
    funext s
    rw [hdata, loaded_drift_contrast (R.input s) (R.pulse s) (R.state s) (R.realPath s).property]
  rw [he]
  change loadedContrast (R.state t) = loadedContrast (R.state a) + ∫ s in a..t,
    assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inr (.inr (.inl (0, 0, ())))) -
    assembledDrift R.data (R.input s) (R.pulse s) (R.state s) (.inr (.inr (.inl (0, 1, ()))))
  rw [hi]
  rw [hn t (by simp), hn a (by simp)] at h0
  dsimp [loadedContrast, mindValue]
  linarith

end
end MindFormal.PageReductions.NativeBit
