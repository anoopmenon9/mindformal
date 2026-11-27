import MindFormal.Run.A617Choice.NativeValueIntegral
import MindFormal.Run.A617Choice.BankTransport

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration OwnNoiseToolkit
open scoped NNReal BigOperators

def extendedRelationFactor {N n : ℕ} {V Λ : Type*}
    (d : MindDriftData (Fin N) n V Λ) (i j : Fin N)
    (s : MindState (Fin N) n V Λ) : ℝ :=
  (1 - d.β) * (extendMindData d).presence (mindTrace s j) * mindActivity s j +
    d.β * mindActivity s i

theorem extendedRelationFactor_continuous {N n : ℕ} {V Λ : Type*}
    [Fintype V] [Fintype Λ] (d : MindDriftData (Fin N) n V Λ)
    (hd : PhysicalCoefficientRegularity d) (i j : Fin N) :
    Continuous (extendedRelationFactor d i j) := by
  have hp := (extendMindData_regular d hd).presence.continuous
  unfold extendedRelationFactor
  apply Continuous.add
  · exact (continuous_const.mul (hp.comp (by unfold mindTrace; fun_prop))).mul
      (by unfold mindActivity; fun_prop)
  · unfold mindActivity
    fun_prop

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def relationGain (a : A) (ω : Ω) (s : ℝ) : ℝ :=
  (E.observed.member a).gain (fun v b ↦
    |assembledResidual (E.observed.member a).drift
      (E.observed.input s.toNNReal ω a) (E.observed.path a s.toNNReal ω) v b|)

def relationLoss (a : A) (i j : Fin (N a)) (ω : Ω) (s : ℝ) : ℝ :=
  writerLoss (E.observed.member a).β (relationGain E a ω s)
    ((E.observed.member a).presence (mindTrace (E.observed.path a s.toNNReal ω) j))
    (mindActivity (E.observed.path a s.toNNReal ω) j)
    (mindActivity (E.observed.path a s.toNNReal ω) i)

def relationForce (a : A) (i j : Fin (N a)) (ω : Ω) (s : ℝ) : ℝ :=
  writerForcing (E.observed.member a).β (relationGain E a ω s)
    ((E.observed.member a).presence (mindTrace (E.observed.path a s.toNNReal ω) j))
    ((E.observed.member a).drift.drive (E.observed.input s.toNNReal ω a i)
      (E.observed.rawMode s.toNNReal ω a i) (mindValue (E.observed.path a s.toNNReal ω) i))
    (∑ l ∈ Finset.univ.erase j, mindRelation (E.observed.path a s.toNNReal ω) i l *
      mindActivity (E.observed.path a s.toNNReal ω) l)
    (mindActivity (E.observed.path a s.toNNReal ω) i)

def relationCurve (a : A) (i j : Fin (N a)) (ω : Ω) (s : ℝ) : ℝ :=
  mindRelation (E.observed.path a s.toNNReal ω) i j

theorem relation_drift_split (a : A) (i j : Fin (N a)) (ω : Ω) (s : ℝ) :
    GivenCompleteHistory.writer E a ω s.toNNReal (.inl (i, j)) =
      relationForce E a i j ω s - relationLoss E a i j ω s * relationCurve E a i j ω s :=
  assembled_writer_forcing_loss _ _ _ _ i j

/-- Everywhere regular version of the actual bounded changing gain. -/
def extendedRelationGain (a : A) (ω : Ω) (s : ℝ) : ℝ :=
  (extendMindData (E.observed.member a).drift).gain (fun v b ↦
    |assembledResidual (extendMindData (E.observed.member a).drift)
      (E.observed.input s.toNNReal ω a) (E.observed.path a s.toNNReal ω) v b|)

def relationForwardLoss (a : A) (i j : Fin (N a)) (H : ℝ≥0) : ForwardLoss ℱ H where
  coefficient := fun s ω ↦ extendedRelationGain E a ω s *
    extendedRelationFactor (E.observed.member a).drift i j (E.observed.path a s.toNNReal ω)
  progressive := by
    have hg := extended_gain_continuous (E.observed.member a).drift
      (E.admitted a).physical_regular
    have hf := extendedRelationFactor_continuous (E.observed.member a).drift
      (E.admitted a).physical_regular i j
    have hs := (E.observed.adapted a).isStronglyProgressive_of_continuous
      (E.observed.continuous a)
    have hu := progressive_group_apply E.observed.input_progressive a
    intro K
    have hp := (hg.comp_stronglyMeasurable ((hu K).prodMk (hs K))).mul
      (hf.comp_stronglyMeasurable (hs K))
    convert hp using 1
    funext p
    simp only [extendedRelationGain, Real.toNNReal_coe, Pi.mul_apply]
  integrable := by
    intro ω
    have hg := extended_gain_continuous (E.observed.member a).drift
      (E.admitted a).physical_regular
    have hf := (extendedRelationFactor_continuous (E.observed.member a).drift
      (E.admitted a).physical_regular i j).comp
        ((E.observed.continuous a ω).comp continuous_real_toNNReal)
    have hu : Measurable (fun s : ℝ ↦ E.observed.input s.toNNReal ω a) :=
      (measurable_pi_apply a).comp ((measurable_progressive_joint
        E.observed.input_progressive).comp (measurable_id.real_toNNReal.prodMk measurable_const))
    have hm : Measurable (fun s : ℝ ↦ extendedRelationGain E a ω s *
        extendedRelationFactor (E.observed.member a).drift i j
          (E.observed.path a s.toNNReal ω)) :=
      (hg.measurable.comp (hu.prodMk
        ((E.observed.continuous a ω).comp continuous_real_toNNReal).measurable)).mul hf.measurable
    obtain ⟨M, hM0, hM⟩ := (extendMindData_regular (E.observed.member a).drift
      (E.admitted a).physical_regular).gain_bound
    obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Icc (0 : ℝ) H))
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le H.coe_nonneg).mpr
    apply Integrable.of_bound hm.aestronglyMeasurable.restrict (M * G)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul (by rw [Real.norm_eq_abs]; exact hM _) (hG s hs) (norm_nonneg _) hM0

theorem relationForwardLoss_native (a : A) (i j : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ H s, (relationForwardLoss E a i j H).coefficient s ω =
      relationLoss E a i j ω s := by
  filter_upwards [E.observed.physical] with ω hp H s
  have hg := extendMindData_gain_eq (E.observed.member a).drift
    (E.observed.input s.toNNReal ω a) (E.observed.path a s.toNNReal ω)
    (E.observed.input_nonnegative _ _ a) (hp a s.toNNReal).2
  have ht : positiveVector (mindTrace (E.observed.path a s.toNNReal ω) j) =
      mindTrace (E.observed.path a s.toNNReal ω) j :=
    positiveVector_properties.2.2.2 _ ((hp a s.toNNReal).2 j)
  change extendedRelationGain E a ω s * extendedRelationFactor _ i j _ = _
  dsimp only [extendedRelationGain]
  rw [hg]
  simp only [relationLoss, writerLoss, relationGain, extendedRelationFactor,
    extendMindData, Function.comp_apply, ht]
  rfl

end
end MindFormal.A617Choice
