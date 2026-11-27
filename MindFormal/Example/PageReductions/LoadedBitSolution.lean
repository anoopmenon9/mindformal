import MindFormal.Example.PageReductions.LoadedBitPaths
import MindFormal.Example.PageReductions.ScalarWindow
set_option linter.style.header false

/-! PAGE1 A7's two exact formulas, on the original own state with the common
start and the finite sensory pulse. -/
namespace MindFormal.PageReductions.NativeBit
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

theorem loaded_first_path (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (bit : Bool) (ω : Ω)
    (hω : (loadedExperiment G hG H bit).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ s ≤ H,
      ((loadedExperiment G hG H bit).supportHistory ω).driver s (.inr (.inr (.inl (0, 0, ())))) =
        ((loadedExperiment G hG H bit).supportHistory ω).driver s (.inr (.inr (.inl (0, 1, ())))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htH : t ≤ H) :
    loadedContrast (((loadedExperiment G hG H bit).supportHistory ω).state t) =
      (if bit then 4 else 0) - (1+(if bit then 4 else 0))*Real.exp (-t) := by
  let R := (loadedExperiment G hG H bit).supportHistory ω
  let w := fun s ↦ loadedContrast (R.state s)
  have hw : Continuous w := by unfold w loadedContrast mindValue; fun_prop
  have hw0 : w 0 = -1 := by
    rw [show w 0 = loadedContrast (R.state 0) from rfl, physicalGlobal_state_zero]
    change loadedContrast loadedStart.val = -1
    norm_num [loadedContrast, loadedStart, mindValue]
  have he (s : ℝ) (hs : s ∈ Icc 0 t) :
      w s = w 0 + ∫ u in (0 : ℝ)..s, (if bit then 4 else 0)-w u := by
    have hh := loaded_contrast_increment R rfl le_rfl hs.1 (by
      intro u hu
      rcases hu with hu | hu
      · subst u
        simpa only [Real.toNNReal_zero] using hn 0 (by exact bot_le)
      · have hu' : u = s := hu
        subst u
        exact hn s.toNNReal (by simpa using Real.toNNReal_le_toNNReal (hs.2.trans htH)))
    refine hh.trans ?_
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs.1] at hu
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans (hs.2.trans ht.2)⟩
    have hp := loaded_plateau G hG H bit ω hu1
    change SmoothPresence.presence (mindTrace (R.state u) 0) *
      (R.input u 0 + (loadedRate (R.state u)-
        SmoothPresence.presence (mindTrace (R.state u) 0))*w u) = _
    rw [hp.1, hp.2, loaded_input G hG H bit ω hω hu.1]
    cases bit <;> simp [hu1.2, w]
    ring
  have hh := constant_forcing_solution ht.1 hw he
  rw [hw0] at hh
  exact hh.trans (by ring)

theorem loaded_after_path (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (bit : Bool) (ω : Ω)
    (hω : (loadedExperiment G hG H bit).own.data.toPhysicalNoiseData.Good ω)
    (hn : ∀ s ≤ H,
      ((loadedExperiment G hG H bit).supportHistory ω).driver s (.inr (.inr (.inl (0, 0, ())))) =
        ((loadedExperiment G hG H bit).supportHistory ω).driver s (.inr (.inr (.inl (0, 1, ())))))
    {t : ℝ} (ht : 1 ≤ t) (htH : t ≤ H) :
    loadedContrast (((loadedExperiment G hG H bit).supportHistory ω).state t) =
      loadedContrast (((loadedExperiment G hG H bit).supportHistory ω).state 1) *
        Real.exp ((SmoothPresence.presence
          (mindTrace (((loadedExperiment G hG H bit).supportHistory ω).state t) 0)^2-1)/2-
          ∫ u in (1 : ℝ)..t, SmoothPresence.presence
            (mindTrace (((loadedExperiment G hG H bit).supportHistory ω).state u) 0)^2) := by
  let R := (loadedExperiment G hG H bit).supportHistory ω
  let w := fun s ↦ loadedContrast (R.state s)
  let C := fun s ↦ SmoothPresence.presence (mindTrace (R.state s) 0)
  let D := fun s ↦ loadedRate (R.state s)
  have hw : Continuous w := by unfold w loadedContrast mindValue; fun_prop
  have hC : Continuous C := SmoothPresence.presence_lipschitz.continuous.comp
    (by unfold mindTrace; fun_prop)
  have hD : Continuous D := by
    exact (SmoothPresence.slope_continuous.comp
      (show Continuous (fun s ↦ mindTrace (R.state s) 0 ()) by unfold mindTrace; fun_prop)).mul
      (show Continuous (fun s ↦ mindActivity (R.state s) 0-mindTrace (R.state s) 0 ()) by
        unfold mindActivity mindTrace; fun_prop)
  have he (s : ℝ) (hs : s ∈ Icc 1 t) :
      w s = w 1 + ∫ u in (1 : ℝ)..s, (C u*(D u-C u))*w u := by
    have hh := loaded_contrast_increment R rfl (by norm_num) hs.1 (by
      intro u hu
      have huH : u ≤ H := by
        rcases hu with rfl | hu
        · exact ht.trans htH
        · have hu' : u = s := hu
          rw [hu']
          exact hs.2.trans htH
      exact hn u.toNNReal (by simpa using Real.toNNReal_le_toNNReal huH))
    refine hh.trans ?_
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hs.1
    intro u hu
    have hpos : 0 ≤ u := by linarith [hu.1]
    have hin := loaded_input G hG H bit ω hω hpos
    rw [ite_eq_right (by intro hh; linarith [hh.1, hu.1])] at hin
    change C u*(R.input u 0+(D u-C u)*w u) = _
    rw [hin]
    ring
  have hd (s : ℝ) (hs : s ∈ Icc 1 t) : HasDerivWithinAt C (D s) (Ici 1) s := by
    have hc : ∀ r : Unit → ℝ, 0 ≤ r → HasFDerivWithinAt R.data.presence
        (presenceDifferential R.data r) {r | 0 ≤ r} r :=
      canonicalPresence_hasFDeriv _ loadedAdmission.presence_differentiable
    have hh := physicalGlobal_presence_derivative R hc s (by linarith [hs.1]) 0
    change HasDerivWithinAt C
      (assembledPresenceRate (canonicalPresenceData loadedMind.drift) (R.state s) 0) (Ici 0) s at hh
    rw [loaded_presence_rate (R.state s) (R.realPath s).property] at hh
    exact hh.mono (fun u hu ↦ le_trans (by norm_num : (0 : ℝ) ≤ 1) hu)
  have hh := contrast_solution_from ht hw (hC.mul (hD.sub hC)) he
  dsimp only [Pi.mul_apply, Pi.sub_apply] at hh
  rw [contrast_exponent_from ht hC hD hd] at hh
  have hc1 : C 1 = 1 := (loaded_plateau G hG H bit ω (by norm_num : (1 : ℝ) ∈ Icc 0 1)).1
  simpa only [hc1, one_pow] using hh

/-- Both printed formulas hold on each finite horizon of one admitted
common-start family. Input and covariance hypotheses have all been discharged. -/
theorem loaded_formulas (G : EquationGround Ω (Coord 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (bit : Bool) :
    ∀ᵐ ω ∂G.μ,
      (∀ t ∈ Icc (0 : ℝ) 1, t ≤ H →
        loadedContrast (((loadedExperiment G hG H bit).supportHistory ω).state t) =
          (if bit then 4 else 0)-(1+(if bit then 4 else 0))*Real.exp (-t)) ∧
      (∀ t : ℝ, 1 ≤ t → t ≤ H →
        loadedContrast (((loadedExperiment G hG H bit).supportHistory ω).state t) =
          loadedContrast (((loadedExperiment G hG H bit).supportHistory ω).state 1)*
          Real.exp ((SmoothPresence.presence
            (mindTrace (((loadedExperiment G hG H bit).supportHistory ω).state t) 0)^2-1)/2-
            ∫ u in (1 : ℝ)..t, SmoothPresence.presence
              (mindTrace (((loadedExperiment G hG H bit).supportHistory ω).state u) 0)^2)) := by
  filter_upwards [loaded_shared_driver G hG H bit,
    physicalBrownian_good_ae (loadedExperiment G hG H bit).own.data.toPhysicalNoiseData] with ω
      hn hω
  exact ⟨fun _ ht htH ↦ loaded_first_path G hG H bit ω hω hn ht htH,
    fun _ ht htH ↦ loaded_after_path G hG H bit ω hω hn ht htH⟩

end
end MindFormal.PageReductions.NativeBit
