import MindFormal.Chapters.Ch02.MatchedSaving.IntegratedBracket
import MindFormal.Tools.StoppedNeighbourhood
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.MatchedSaving
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open ItoFiltration
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- M8's physical faces. D4's invariant trace bound is proved separately;
trace coordinates have no stochastic exit face. -/
def physicalGauge (X W V : ℝ) (s : MindState (Fin N) n T Λ) :
    CoordinateIndex (Fin N) n T Λ → ℝ
  | .inl ij => mindRelation s ij.1 ij.2 / W
  | .inr (.inl i) => mindActivity s i / X
  | .inr (.inr (.inl ibt)) => mindValue s ibt.1 ibt.2.1 ibt.2.2 / V
  | .inr (.inr (.inr _)) => 0

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem physicalGauge_continuous (X W V : ℝ) :
    Continuous (physicalGauge (N := N) (n := n) (T := T) (Λ := Λ) X W V) := by
  apply continuous_pi
  intro c
  rcases c with ij | i | ibt | il <;>
    simp only [physicalGauge,mindRelation,mindActivity,mindValue] <;> fun_prop

/-- The first physical compact boundary, on the original native run. -/
def stateExit (E : StateExperiment Ω N n T Λ J) (X W V : ℝ) : Ω → WithTop ℝ≥0 :=
  E.ownRangeExit (physicalGauge X W V) 1

theorem stateExit_stopping (E : StateExperiment Ω N n T Λ J) (X W V : ℝ) :
    IsStoppingTime E.ground.filtration (stateExit E X W V) :=
  E.isStoppingTime_ownRangeExit (physicalGauge_continuous X W V) 1

def scaledInnovation (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) (t : ℝ≥0) (ω : Ω) :=
  fun c ↦ (E.supportHistory ω).driver t c / b c

theorem scaledInnovation_continuous (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) (ω : Ω) :
    Continuous (fun t ↦ scaledInnovation E b t ω) := by
  unfold scaledInnovation
  fun_prop

theorem scaledInnovation_adapted (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) :
    StronglyAdapted E.ground.filtration (scaledInnovation E b) := by
  intro t
  have hm := physicalBrownian_good_measurable E.own.data.toPhysicalNoiseData
  have hm' : MeasurableSet[E.ground.filtration t]
      {ω | E.own.data.toPhysicalNoiseData.Good ω} := E.ground.filtration.mono bot_le _ hm
  have hc : ∀ c, Measurable[E.ground.filtration t] (fun ω ↦ scaledInnovation E b t ω c) := by
    intro c
    have hd := E.ownDriver.adapted c t
    have he : (fun ω ↦ scaledInnovation E b t ω c) = fun ω ↦
        (if E.own.data.toPhysicalNoiseData.Good ω then E.ownPath t ω c else 0) / b c := by
      funext ω
      simp only [scaledInnovation,StateExperiment.supportHistory,PhysicalNoiseData.globalData]
      split_ifs <;> rfl
    rw [he]
    let : MeasurableSpace Ω := E.ground.filtration t
    exact (hd.measurable.ite hm' measurable_const).div_const _
  let : MeasurableSpace Ω := E.ground.filtration t
  exact (measurable_pi_iff.mpr hc).stronglyMeasurable

def innovationExit (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) : Ω → WithTop ℝ≥0 :=
  exitTime (scaledInnovation E b) 1

theorem innovationExit_stopping (E : StateExperiment Ω N n T Λ J)
    (b : CoordinateIndex (Fin N) n T Λ → ℝ) :
    IsStoppingTime E.ground.filtration (innovationExit E b) :=
  isStoppingTime_exitTime (scaledInnovation_adapted E b) (scaledInnovation_continuous E b) 1

theorem coordinate_linear (E : StateExperiment Ω N n T Λ J)
    (c : CoordinateIndex (Fin N) n T Λ) :
    E.linearNoise (Pi.single c 1) = fun t ω ↦ E.ownPath t ω c := by
  funext t ω
  change (∑ c', (Pi.single c (1 : ℝ) : CoordinateIndex (Fin N) n T Λ → ℝ) c' * E.ownPath t ω c') = _
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hdc; simp [Pi.single_eq_of_ne hdc]
  · intro hc; exact (hc (Finset.mem_univ c)).elim

/-- M8's absolute physical box, including every value horizon/element. -/
def InIntegratedBox (X Xr W V : ℝ) (s : MindState (Fin N) n T Λ) : Prop :=
  (∀ i, 0 ≤ mindActivity s i ∧ mindActivity s i ≤ X) ∧
  (∀ i l, 0 ≤ mindTrace s i l ∧ mindTrace s i l ≤ Xr) ∧
  (∀ i j, |mindRelation s i j| ≤ W) ∧
  (∀ i b τ, |mindValue s i b τ| ≤ V)

/-- M8 data at its printed strength: coefficient tests on arbitrary
physical box states, all modes/histories, and only state-stopped integrated
brackets. No pointwise loading bound or desired event is a field. -/
structure IntegratedBox (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) where
  (X Xr W V KW Kv bx : ℝ)
  X_pos : 0 < X
  W_pos : 0 < W
  V_pos : 0 < V
  bx_nonneg : 0 ≤ bx
  KW_nonneg : 0 ≤ KW
  Kv_nonneg : 0 ≤ Kv
  inputs : Set (Fin N → ℝ)
  (allowance Q : CoordinateIndex (Fin N) n T Λ → ℝ)
  allowance_pos : ∀ c, 0 < allowance c
  allowance_x : ∀ i, allowance (.inr (.inl i)) ≤ bx
  trace_cap : X ≤ Xr
  stream : Set Ω
  stream_measurable : MeasurableSet stream
  failure : ℝ
  stream_mass : 1-failure ≤ E.ground.μ.real stream
  trace_start : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr
  world_mem : ∀ ω ∈ stream, ∀ h, ChronologicalHistory h → ∀ t ∈ Icc (0 : ℝ) H,
    strictPastInput E.world.world t h ω ∈ inputs
  relation_cap : ∀ s : PhysicalState N n T Λ, InIntegratedBox X Xr W V s.val →
    ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ inputs → (∀ i, q i ∈ ({0,1} : Set ℝ)) →
    ∀ i j, |assembledDrift E.mind.drift u q s.val (.inl (i,j))| ≤ KW
  value_cap : ∀ s : PhysicalState N n T Λ, InIntegratedBox X Xr W V s.val →
    ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ inputs → (∀ i, q i ∈ ({0,1} : Set ℝ)) →
    ∀ i b τ, |assembledDrift E.mind.drift u q s.val (.inr (.inr (.inl (i,b,τ))))| ≤ Kv
  close_x : ∀ ω ∈ stream, ∀ i,
    max (mindActivity (E.start.state ω).val i) (1-E.mind.activity.g) + 4*bx < X
  close_W : ∀ ω ∈ stream, ∀ i j,
    |mindRelation (E.start.state ω).val i j| + KW*H + allowance (.inl (i,j)) < W
  close_v : ∀ ω ∈ stream, ∀ i b τ,
    |mindValue (E.start.state ω).val i b τ| + Kv*H + allowance (.inr (.inr (.inl (i,b,τ)))) < V
  Q_nonneg : ∀ c, 0 ≤ Q c
  bracket_cap : ∀ ω ∈ stream, ∀ c,
    stoppedEnergy E (Pi.single c 1) (stateExit E X W V) H ω ≤ ENNReal.ofReal (Q c)

namespace IntegratedBox
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} (B : IntegratedBox E H)

def jointExit : Ω → WithTop ℝ≥0 := fun ω ↦
  min (stateExit E B.X B.W B.V ω) (innovationExit E B.allowance ω)

theorem jointExit_stopping : IsStoppingTime E.ground.filtration B.jointExit :=
  (stateExit_stopping E B.X B.W B.V).min (innovationExit_stopping E B.allowance)

theorem jointEnergy (ω : Ω) (hω : ω ∈ B.stream) (c : CoordinateIndex (Fin N) n T Λ) :
    stoppedEnergy E (Pi.single c 1) B.jointExit H ω ≤ ENNReal.ofReal (B.Q c) :=
  (stoppedEnergy_mono E _ (fun _ ↦ min_le_left _ _) H ω).trans (B.bracket_cap ω hω c)

theorem input_mem {ω : Ω} (hω : E.own.data.toPhysicalNoiseData.Good ω)
    (hstream : ω ∈ B.stream) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    (E.supportHistory ω).input t ∈ B.inputs := by
  have he := constructed_input_formula E.own.data.toPhysicalNoiseData t.toNNReal ω
  rw [ite_eq_left hω] at he
  change (E.supportHistory ω).input t.toNNReal = strictPastInput E.world.world t.toNNReal
    (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).val ω at he
  have hu := B.world_mem ω hstream _
    (((E.supportHistory ω).toFinite t.toNNReal).coupledHistory false).property t.toNNReal
    ⟨t.toNNReal.coe_nonneg, by simpa only [Real.coe_toNNReal t ht.1] using ht.2⟩
  rw [← he] at hu
  simpa only [Real.coe_toNNReal t ht.1] using hu

end IntegratedBox
end
end MindFormal.MatchedSaving
