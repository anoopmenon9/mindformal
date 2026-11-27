import MindFormal.Equations.CompanionSocial.HiddenMinds
import MindFormal.Run.ChapterBundles
import MindFormal.Run.PhysicalGlobalEquations
import MindFormal.Tools.CompanionSocial.Selection

set_option linter.style.header false

namespace MindFormal.CompanionSocial.HiddenMinds
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The declared common-port protocol family: ALL nonnegative jointly
measurable progressive input processes with one almost-sure local bound.
They may use the original world's randomness. Worlds ignore action history;
neither input nor the physical mind is held fixed by this definition. -/
structure PortProtocol (G : EquationGround Ω Unit) where
  input : ℝ → Ω → ℝ
  joint : Measurable (fun p : ℝ≥0 × Ω ↦ input p.1 p.2)
  progressive : ∀ H : ℝ≥0,
    Measurable[(inferInstance : MeasurableSpace (Iic H)).prod (G.filtration H)]
      (fun p : Iic H × Ω ↦ input (p.1 : ℝ≥0) p.2)
  nonnegative : ∀ t, 0 ≤ t → ∀ ω, 0 ≤ input t ω
  bounded : ∀ᵐ ω ∂G.μ, ∀ H : ℝ, 0 ≤ H →
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ Icc 0 H, |input t ω| ≤ U

def PortProtocol.zero (G : EquationGround Ω Unit) : PortProtocol G where
  input := fun _ _ ↦ 0
  joint := measurable_const
  progressive := fun _ ↦ measurable_const
  nonnegative := fun _ _ _ ↦ le_rfl
  bounded := Filter.Eventually.of_forall fun _ _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩

def world (k : ℕ) (G : EquationGround Ω Unit) (P : PortProtocol G) :
    ConstructedWorld (mind k) G where
  world := fun t _ ω i ↦ if i = 0 then P.input t ω else 0
  causal := {
    joint := by
      apply Measurable.of_eval
      intro i
      by_cases hi : i = 0
      · simp only [strictPastInput, hi, ↓reduceIte]
        exact P.joint.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      · simp only [strictPastInput, hi, ↓reduceIte]
        exact measurable_const
    history_progressive := by
      intro H
      have hprog := P.progressive H
      let : MeasurableSpace Ω := G.filtration H
      apply Measurable.of_eval
      intro i
      by_cases hi : i = 0
      · simp only [strictPastInput, hi, ↓reduceIte]
        exact hprog.comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      · simp only [strictPastInput, hi, ↓reduceIte]
        exact measurable_const
    common_bound := by
      filter_upwards [P.bounded] with ω hω
      intro h hh H hH
      obtain ⟨U, hU, hb⟩ := hω H hH
      refine ⟨U, hU, fun t ht ↦ ?_⟩
      apply (pi_norm_le_iff_of_nonneg hU).mpr
      intro i
      by_cases hi : i = 0
      · simpa only [strictPastInput, hi, ↓reduceIte, Real.norm_eq_abs] using hb t ht
      · simpa only [strictPastInput, hi, ↓reduceIte, norm_zero] using hU }
  nonnegative := by
    intro ω h hh t ht i
    change 0 ≤ if i = 0 then P.input t ω else 0
    by_cases hi : i = 0
    · simpa only [hi, ↓reduceIte] using P.nonnegative t ht ω
    · simp only [hi, ↓reduceIte, le_refl]
  off_sensed := by
    intro ω h hh t ht i hi
    have hn : i ≠ 0 := by simpa [mind, RationalMind.toInstance, rational] using hi
    simp only [strictPastInput, hn, ↓reduceIte]

/-- Physical nonzero activity/trace start, signed W/v, and distinct common
W_AA starts for the declared calibrated internal instrument. -/
def initial (k : ℕ) : PhysicalState (k + 1) 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inl (i, j) => if i = 0 ∧ j = 0 then k else 0
    | .inr (.inl _) => 1
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 1,
    ⟨fun _ ↦ by norm_num [mindActivity], fun _ _ ↦ by norm_num [mindTrace]⟩⟩

def start (k : ℕ) (G : EquationGround Ω Unit) : EquationStart G (k + 1) 2 Unit Unit :=
  ⟨fun _ ↦ initial k, measurable_const⟩

def experiment (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) : AdmittedExperiment Ω (k + 1) 2 Unit Unit Unit :=
  ⟨mind k, admission k, constant k, G, hG, world k G P, start k G⟩

def data (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) : ConstantAmplitudeData Ω (k + 1) 2 Unit Unit Unit :=
  admittedConstantData (mind k) (admission k) (constant k) G hG (world k G P) (start k G)

def run (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) (ω : Ω) : PhysicalGlobalData (k + 1) 2 Unit Unit :=
  (data k G hG P).toPhysicalNoiseData.globalData ω

theorem complete (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) : (data k G hG P).toPhysicalBrownianData.EvaluatedCompleteRun :=
  admitted_complete_run _ _ _ _ _ _ _

/-- Every actual V search on EVERY horizon is unqualified; native IV,
the focus pulse, all writers and the original innovations continue. -/
theorem action_none (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) (ω : Ω) (H : ℝ≥0) (j : ℕ) :
    (((run k G hG P ω).native H false).search j).event = none := by
  apply (native_none_iff _).mpr
  intro t ht i
  change output (physicalReadState i ((run k G hG P ω).realPath t)) - 2 < 0
  exact sub_neg.mpr (output_below _)

abbrev IORecord := (ℝ≥0 → ℝ) × (ℝ≥0 → ℕ → ActionSlot ℕ)

/-- Every sensed input time and every native V event slot is retained.
Labels are embedded into ℕ to compare different latent content counts. -/
def ioRecord (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) (ω : Ω) : IORecord :=
  (fun t ↦ (run k G hG P ω).input t 0,
    fun H j ↦ match (((run k G hG P ω).native H false).search j).event with
      | none => emptyActionSlot ℕ
      | some p => (p.1, Sum.inl p.2.val))

def commonRecord (G : EquationGround Ω Unit) (P : PortProtocol G) (ω : Ω) : IORecord :=
  (fun t ↦ P.input t ω, fun _ _ ↦ emptyActionSlot ℕ)

theorem commonRecord_measurable (G : EquationGround Ω Unit) (P : PortProtocol G) :
    Measurable (commonRecord G P) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro t
    exact P.joint.comp (measurable_const.prodMk measurable_id)
  · exact measurable_const

theorem ioRecord_common (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) : ioRecord k G hG P =ᵐ[G.μ] commonRecord G P := by
  filter_upwards [physicalBrownian_good_ae (data k G hG P).toPhysicalNoiseData] with ω hω
  apply Prod.ext
  · funext t
    change ((data k G hG P).toPhysicalNoiseData.globalData ω).input t 0 = P.input t ω
    rw [constructed_input_formula (data k G hG P).toPhysicalNoiseData]
    simp only [hω, ↓reduceIte]
    rfl
  · funext H j
    change (match (((run k G hG P ω).native H false).search j).event with
      | none => emptyActionSlot ℕ
      | some p => (p.1, Sum.inl p.2.val)) = emptyActionSlot ℕ
    rw [action_none]

theorem ioRecord_aemeasurable (k : ℕ) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (P : PortProtocol G) :
    AEMeasurable (ioRecord k G hG P) G.μ :=
  (commonRecord_measurable G P).aemeasurable.congr (ioRecord_common k G hG P).symm

theorem common_law (k l : ℕ) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (P : PortProtocol G) :
    G.μ.map (ioRecord k G hG P) = G.μ.map (ioRecord l G hG P) :=
  (Measure.map_congr (ioRecord_common k G hG P)).trans
    (Measure.map_congr (ioRecord_common l G hG P)).symm

def internalRead (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) (ω : Ω) : ℝ :=
  mindRelation ((run k G hG P ω).realPath 0).val 0 0

theorem internalRead_eq (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) (ω : Ω) : internalRead k G hG P ω = k := by
  have he : (run k G hG P ω).realPath 0 = initial k := by
    apply Subtype.ext
    exact physicalGlobal_state_zero _
  rw [internalRead, he]
  simp [mindRelation, initial]

theorem internalRead_measurable (k : ℕ) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (P : PortProtocol G) :
    Measurable (internalRead k G hG P) := by
  have he : internalRead k G hG P = fun _ ↦ (k : ℝ) :=
    funext (internalRead_eq k G hG P)
  rw [he]
  exact measurable_const

theorem internalRead_law (k : ℕ) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (P : PortProtocol G) :
    G.μ.map (internalRead k G hG P) = Measure.dirac (k : ℝ) := by
  let : IsProbabilityMeasure G.μ := G.probability
  have he : internalRead k G hG P = fun _ ↦ (k : ℝ) :=
    funext (internalRead_eq k G hG P)
  simp only [he, Measure.map_const, measure_univ, one_smul]

/-- The richer declared instrument retains the complete input/action record
and adds a calibrated read of the common W_AA coordinate at time zero. -/
def richRecord (k : ℕ) (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)
    (P : PortProtocol G) (ω : Ω) : IORecord × ℝ :=
  (ioRecord k G hG P ω, internalRead k G hG P ω)

theorem richRecord_aemeasurable (k : ℕ) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (P : PortProtocol G) :
    AEMeasurable (richRecord k G hG P) G.μ :=
  (ioRecord_aemeasurable k G hG P).prodMk
    (internalRead_measurable k G hG P).aemeasurable

theorem richRecord_retains (k : ℕ) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (P : PortProtocol G) :
    (G.μ.map (richRecord k G hG P)).map Prod.fst =
      G.μ.map (ioRecord k G hG P) :=
  AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (richRecord_aemeasurable k G hG P)

theorem richRecord_separates (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (P : PortProtocol G) :
    G.μ.map (richRecord 0 G hG P) ≠ G.μ.map (richRecord 1 G hG P) := by
  intro he
  have hs := congrArg (fun μ : Measure (IORecord × ℝ) ↦ μ.map Prod.snd) he
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (richRecord_aemeasurable 0 G hG P),
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (richRecord_aemeasurable 1 G hG P)] at hs
  change G.μ.map (internalRead 0 G hG P) = G.μ.map (internalRead 1 G hG P) at hs
  rw [internalRead_law, internalRead_law] at hs
  have hz := congrArg (fun μ : Measure ℝ ↦ μ {0}) hs
  norm_num at hz

/-- First native consumer of the checked record-selection export. -/
theorem native_selected_law (k l : ℕ) (G : EquationGround Ω Unit)
    (hG : CompletedEquationGround G) (P : PortProtocol G) (w : RecordWeight IORecord) :
    selected (G.μ.map (ioRecord k G hG P)) w =
      selected (G.μ.map (ioRecord l G hG P)) w :=
  selected_equal _ _ (common_law k l G hG P) w

end
end MindFormal.CompanionSocial.HiddenMinds
