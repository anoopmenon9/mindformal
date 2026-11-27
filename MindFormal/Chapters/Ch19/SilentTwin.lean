import MindFormal.Run.ProjectedHistory
import MindFormal.Run.OwnGaussian
import MindFormal.Tools.ExponentialDose
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SilentTwin
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
open ProjectedWriter
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The entry's explicit decaying translation of each initial relation row. -/
def delta (G : PhysicalGlobalData N n T Λ) (w : Fin N → Fin N → ℝ)
    (t : ℝ) (i j : Fin N) : ℝ := doseRetention (ProjectedHistory.loss G i) t * w i j

theorem delta_continuousOn (G : PhysicalGlobalData N n T Λ) (w : Fin N → Fin N → ℝ)
    (H : ℝ≥0) (i j : Fin N) : ContinuousOn (fun t ↦ delta G w t i j) (Icc 0 (H : ℝ)) := by
  have h := (doseRetention_ac (ProjectedHistory.loss_integrable G i H.coe_nonneg)).continuousOn
  simpa only [delta, uIcc_of_le H.coe_nonneg] using h.mul_const (w i j)

theorem delta_integrable (G : PhysicalGlobalData N n T Λ) (w : Fin N → Fin N → ℝ)
    (H : ℝ≥0) (i j : Fin N) :
    IntervalIntegrable (fun t ↦ -ProjectedHistory.loss G i t * delta G w t i j)
      volume 0 (H : ℝ) := by
  apply (ProjectedHistory.loss_integrable G i H.coe_nonneg).neg.mul_continuousOn
  convert delta_continuousOn G w H i j using 1
  rw [uIcc_of_le H.coe_nonneg]

theorem delta_equation (G : PhysicalGlobalData N n T Λ) (w : Fin N → Fin N → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    delta G w t i j = w i j +
      ∫ s in (0:ℝ)..t, -ProjectedHistory.loss G i s * delta G w s i j := by
  have h := congrArg (fun z : ℝ ↦ z * w i j)
    (doseRetention_integral (ProjectedHistory.loss_integrable G i ht))
  simp only [delta, add_mul, one_mul, ← intervalIntegral.integral_mul_const] at *
  convert h using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  ring

theorem finite_state (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (t : HorizonTime H) : ((G.toFinite H).coupledPath t).val = G.state t := by
  rw [physicalGlobal_state_eq G H t t.property]
  exact (Set.IccExtend_val H.coe_nonneg ((G.toFinite H).response
    (G.toFinite H).coupledHistory) t).symm

/-- The candidate is a continuous physical path in the existing run type;
only its relation coordinates are translated. -/
def candidate (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ) : C(HorizonTime H, PhysicalState N n T Λ) :=
  ⟨fun t ↦ ⟨shift ((G.toFinite H).coupledPath t).val (delta G w t),
    ((G.toFinite H).coupledPath t).property⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro c
    rcases c with ⟨i,j⟩ | k
    · exact ((continuous_apply _).comp
        (continuous_subtype_val.comp (G.toFinite H).coupledPath.continuous)).add
        ((delta_continuousOn G w H i j).comp_continuous continuous_subtype_val
          fun t ↦ t.property)
    · change Continuous (fun t : HorizonTime H ↦ ((G.toFinite H).coupledPath t).val (.inr k))
      exact (continuous_apply _).comp
        (continuous_subtype_val.comp (G.toFinite H).coupledPath.continuous)⟩

theorem candidate_extend (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) :
    (physicalPathValue (candidate G H w)).IccExtend H.coe_nonneg t =
      shift (G.state t) (delta G w t) := by
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg _ ht]
  change shift ((G.toFinite H).coupledPath ⟨t,ht⟩).val _ = _
  rw [finite_state]

/-- Physical preparation with the same activity, values and traces and the
specified additional relation rows. -/
def start (G : PhysicalGlobalData N n T Λ) (w : Fin N → Fin N → ℝ) :
    PhysicalState N n T Λ := ⟨shift G.start.val w, G.start.property⟩

theorem candidate_initial (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ) :
    candidate G H w ⟨0, le_rfl, H.coe_nonneg⟩ = start G w := by
  apply Subtype.ext
  change shift ((G.toFinite H).coupledPath ⟨0, le_rfl, H.coe_nonneg⟩).val _ = _
  rw [finite_state, physicalGlobal_state_zero]
  change shift G.start.val (delta G w 0) = shift G.start.val w
  congr 1
  funext i j
  simp [delta, doseRetention]

theorem delta_orthogonal (G : PhysicalGlobalData N n T Λ) (w : Fin N → Fin N → ℝ)
    (t : ℝ) (hw : ∀ i, ∑ j, w i j * G.x t j = 0) :
    ∀ i, ∑ j, delta G w t i j * mindActivity (G.state t) j = 0 := by
  intro i
  simp only [delta, mul_assoc, ← Finset.mul_sum]
  change doseRetention _ t * (∑ j, w i j * G.x t j) = 0
  rw [hw i, mul_zero]

/-- 23.10, PV20.1.7: the proposed path has precisely the full drift needed
for the silent twin. The row-activity orthogonality is the entry's subspace
hold; the dose and every coefficient are computed on the first actual run. -/
theorem candidate_drift (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ) (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ))
    (hw : ∀ i, ∑ j, w i j * G.x t j = 0) :
    assembledDrift G.data (G.input t) (G.pulse t)
      ((physicalPathValue (candidate G H w)).IccExtend H.coe_nonneg t) =
      shift (assembledDrift G.data (G.input t) (G.pulse t) (G.state t))
        (fun i j ↦ -ProjectedHistory.loss G i t * delta G w t i j) := by
  rw [candidate_extend G H w t ht, drift_shift _ _ _ _ _ (delta_orthogonal G w t hw)]
  rfl

theorem velocity_integrable (G : PhysicalGlobalData N n T Λ)
    (w : Fin N → Fin N → ℝ) (H : ℝ≥0) :
    IntervalIntegrable (fun s ↦ shift (0 : MindState (Fin N) n T Λ)
      (fun i j ↦ -ProjectedHistory.loss G i s * delta G w s i j)) volume 0 (H : ℝ) := by
  have hv (c : CoordinateIndex (Fin N) n T Λ) :
      IntervalIntegrable (fun s ↦ shift (0 : MindState (Fin N) n T Λ)
        (fun i j ↦ -ProjectedHistory.loss G i s * delta G w s i j) c)
        volume 0 (H : ℝ) := by
    rcases c with ⟨i,j⟩ | k
    · simpa only [shift, Sum.elim_inl, Pi.zero_apply, zero_add] using
        delta_integrable G w H i j
    · exact intervalIntegrable_const
  exact ⟨Integrable.of_eval (fun c ↦ (hv c).1), Integrable.of_eval (fun c ↦ (hv c).2)⟩

/-- 23.10, PV20.1.7: the explicit translated path solves the second
preparation's original reflected equation. Orthogonality to the first run's
activity is the sole extra hold; the row differential equation is constructed. -/
theorem candidate_fixed (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ)
    (hw : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, ∑ j, w i j * G.x t j = 0) :
    let D := G.toFinite H
    PhysicalFixedSolution H.coe_nonneg G.data (D.world.input (D.coupledHistory false).val)
      (historyPulse (G.pause true) (D.coupledHistory true).val)
      (start G w).val D.driver (physicalPathValue (candidate G H w)) := by
  let D := G.toFinite H
  let f0 := fun s ↦ assembledDrift D.data (D.world.input (D.coupledHistory false).val s)
    (historyPulse (D.pause true) (D.coupledHistory true).val s)
    ((D.response D.coupledHistory).IccExtend H.coe_nonneg s)
  let f1 := fun s ↦ assembledDrift D.data (D.world.input (D.coupledHistory false).val s)
    (historyPulse (D.pause true) (D.coupledHistory true).val s)
    ((physicalPathValue (candidate G H w)).IccExtend H.coe_nonneg s)
  let v := fun s ↦ shift (0 : MindState (Fin N) n T Λ)
    (fun i j ↦ -ProjectedHistory.loss G i s * delta G w s i j)
  have hi0 : IntervalIntegrable f0 volume 0 (H : ℝ) :=
    (physical_response_spec D D.coupledHistory).2.2.choose
  have hiv : IntervalIntegrable v volume 0 (H : ℝ) := velocity_integrable G w H
  have hf (s : ℝ) (hs : s ∈ Icc 0 (H : ℝ)) : f1 s = f0 s + v s := by
    have he := candidate_drift G H w s hs (hw s hs)
    rw [physicalGlobal_input_eq G H s hs, physicalGlobal_state_eq G H s hs] at he
    have hp : G.pulse s = historyPulse (D.pause true) (D.coupledHistory true).val s :=
      funext (physicalGlobal_pulse_eq G H s hs)
    rw [hp] at he
    change f1 s = shift (f0 s) _ at he
    rw [he]
    funext c
    rcases c with ⟨i,j⟩ | k <;> simp [v, shift]
  have hi1 : IntervalIntegrable f1 volume 0 (H : ℝ) := (hi0.add hiv).congr fun s hs ↦ by
    rw [uIoc_of_le H.coe_nonneg] at hs
    exact (hf s ⟨hs.1.le,hs.2⟩).symm
  let free := forcingInput H.coe_nonneg f1 hi1 (start G w).val D.driver
  have hfree (t : HorizonTime H) :
      free t = shift (D.freePath D.coupledHistory t) (delta G w t) := by
    have hsub : uIcc (0:ℝ) (t : ℝ) ⊆ uIcc 0 (H : ℝ) := by
      rw [uIcc_of_le t.property.1, uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2
    have hint : (∫ s in (0:ℝ)..(t : ℝ), f1 s) =
        (∫ s in (0:ℝ)..(t : ℝ), f0 s) + ∫ s in (0:ℝ)..(t : ℝ), v s := by
      rw [← intervalIntegral.integral_add (hi0.mono_set hsub) (hiv.mono_set hsub)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      exact hf s ⟨hs.1, hs.2.trans t.property.2⟩
    funext c
    have hc := (ContinuousLinearMap.proj c : MindState (Fin N) n T Λ →L[ℝ] ℝ)
      |>.intervalIntegral_comp_comm (hiv.mono_set hsub)
    change (∫ s in (0:ℝ)..(t : ℝ), v s c) = (∫ s in (0:ℝ)..(t : ℝ), v s) c at hc
    change (start G w).val c + (∫ s in (0:ℝ)..(t : ℝ), f1 s) c + D.driver t c = _
    rw [hint, Pi.add_apply, ← hc]
    rcases c with ⟨i,j⟩ | k
    · change G.start.val (.inl (i,j)) + w i j +
          ((∫ s in (0:ℝ)..(t : ℝ), f0 s) (.inl (i,j)) +
            ∫ s in (0:ℝ)..(t : ℝ), 0 + (-ProjectedHistory.loss G i s * delta G w s i j)) +
          D.driver t (.inl (i,j)) =
        (G.start.val (.inl (i,j)) + (∫ s in (0:ℝ)..(t : ℝ), f0 s) (.inl (i,j)) +
          D.driver t (.inl (i,j))) + delta G w t i j
      simp only [zero_add]
      rw [delta_equation G w t.property.1 i j]
      ring
    · change G.start.val (.inr k) +
          ((∫ s in (0:ℝ)..(t : ℝ), f0 s) (.inr k) + ∫ _s in (0:ℝ)..(t : ℝ), (0:ℝ)) +
          D.driver t (.inr k) =
        G.start.val (.inr k) + (∫ s in (0:ℝ)..(t : ℝ), f0 s) (.inr k) + D.driver t (.inr k)
      simp
  refine ⟨congrArg Subtype.val (candidate_initial G H w),
    fun t ↦ (candidate G H w t).property, hi1, ?_⟩
  apply ContinuousMap.ext
  intro t
  funext c
  have hbase := congrArg (fun p : C(HorizonTime H, MindState (Fin N) n T Λ) ↦ p t c)
    (physical_response_reflected D D.coupledHistory)
  rcases c with ⟨i,j⟩ | (i | (iba | il))
  · change free t (.inl (i,j)) = ((D.coupledPath t).val (.inl (i,j)) + delta G w t i j)
    rw [hfree]
    change D.freePath D.coupledHistory t (.inl (i,j)) + _ = _
    exact congrArg (fun z : ℝ ↦ z + delta G w t i j) hbase
  · have hp : pathCoordinate free (.inr (.inl i)) =
        pathCoordinate (D.freePath D.coupledHistory) (.inr (.inl i)) := by
      apply ContinuousMap.ext
      intro s
      exact congrArg (fun z : MindState (Fin N) n T Λ ↦ z (.inr (.inl i))) (hfree s)
    change floorReflection (pathCoordinate free (.inr (.inl i))) t = _
    rw [hp]
    exact hbase
  · change free t (.inr (.inr (.inl iba))) = (D.coupledPath t).val (.inr (.inr (.inl iba)))
    rw [hfree]
    exact hbase
  · change free t (.inr (.inr (.inr il))) = (D.coupledPath t).val (.inr (.inr (.inr il)))
    rw [hfree]
    exact hbase

/-- 23.10, PV20.1.7: native guards and scores read only the unchanged
activity and value coordinates, so both candidate histories are native. -/
theorem candidate_native (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ) (c : Bool) :
    ((G.toFinite H).coupledHistory c).val =
      nativeActionHistory ((G.toFinite H).observe (candidate G H w) c) := by
  exact (physical_coupled_solution (G.toFinite H)).2 c

/-- 23.10, PV20.1.7: uniqueness identifies the constructed silent twin
with the actual second preparation, including both native timed histories. -/
theorem prepared_unique (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ)
    (hw : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, ∑ j, w i j * G.x t j = 0) :
    let G' : PhysicalGlobalData N n T Λ := { G with start := start G w }
    (G.toFinite H).coupledHistory = (G'.toFinite H).coupledHistory ∧
      candidate G H w = (G'.toFinite H).coupledPath := by
  exact physical_coupled_unique _ _ _
    ⟨candidate_fixed G H w hw, candidate_native G H w⟩

/-- The actual states and native histories, under the entry's annihilation
hold; no common endogenous history is a premise. -/
theorem prepared_state (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ)
    (hw : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, ∑ j, w i j * G.x t j = 0) :
    let G' : PhysicalGlobalData N n T Λ := { G with start := start G w }
    ∀ t ∈ Icc (0 : ℝ) H, G'.state t = shift (G.state t) (delta G w t) := by
  intro G' t ht
  rw [← finite_state G' H ⟨t,ht⟩, ← (prepared_unique G H w hw).2]
  change shift ((G.toFinite H).coupledPath ⟨t,ht⟩).val _ = _
  rw [finite_state]

/-- The second preparation's actual strict-past input and focus pulse
agree, as consequences of native-history equality. -/
theorem prepared_reads (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ)
    (hw : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, ∑ j, w i j * G.x t j = 0) :
    let G' : PhysicalGlobalData N n T Λ := { G with start := start G w }
    ∀ t ∈ Icc (0 : ℝ) H, G'.input t = G.input t ∧ G'.pulse t = G.pulse t := by
  intro G' t ht
  have hh := (prepared_unique G H w hw).1
  constructor
  · rw [physicalGlobal_input_eq G' H t ht, physicalGlobal_input_eq G H t ht, ← hh]
    rfl
  · funext i
    rw [physicalGlobal_pulse_eq G' H t ht, physicalGlobal_pulse_eq G H t ht, ← hh]

/-- The actual minimal regulator is equal too: the two activity equations
have identical activity, initial value, drift and additive innovation. -/
theorem prepared_push (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ)
    (hw : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, ∑ j, w i j * G.x t j = 0) :
    let G' : PhysicalGlobalData N n T Λ := { G with start := start G w }
    ∀ t ∈ Icc (0 : ℝ) H, G'.realPush t = G.realPush t := by
  intro G' t ht
  funext i
  have h0 := physicalGlobal_coordinate_equation G t ht.1 (.inr (.inl i))
  have h1 := physicalGlobal_coordinate_equation G' t ht.1 (.inr (.inl i))
  have hi : (∫ s in (0 : ℝ)..t,
      assembledDrift G'.data (G'.input s) (G'.pulse s) (G'.state s) (.inr (.inl i))) =
      ∫ s in (0 : ℝ)..t,
        assembledDrift G.data (G.input s) (G.pulse s) (G.state s) (.inr (.inl i)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hsH : s ∈ Icc (0 : ℝ) H := ⟨hs.1, hs.2.trans ht.2⟩
    have hr : G'.input s = G.input s ∧ G'.pulse s = G.pulse s :=
      prepared_reads G H w hw s hsH
    have he : G'.state s = shift (G.state s) (delta G w s) := prepared_state G H w hw s hsH
    dsimp only
    rw [hr.1, hr.2, he]
    change assembledDrift G.data _ _ _ _ = _
    rw [drift_shift _ _ _ _ _ (delta_orthogonal G w s (hw s hsH))]
    rfl
  have he : G'.state t = shift (G.state t) (delta G w t) := prepared_state G H w hw t ht
  rw [he, physicalGlobal_state_zero G', hi] at h1
  rw [physicalGlobal_state_zero G] at h0
  change G.state t (.inr (.inl i)) = G.start.val (.inr (.inl i)) +
    _ + G.driver t.toNNReal (.inr (.inl i)) + G'.realPush t i at h1
  linarith

/-- The silent-twin conclusion, expressed entirely on the two existing
constructed runs. The state equation includes every row and leaves activity,
value and trace unchanged; the remaining conjuncts give the observable records. -/
def Agreement (G G' : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) H,
    G'.state t = shift (G.state t) (delta G w t) ∧
    G'.input t = G.input t ∧ G'.pulse t = G.pulse t ∧ G'.realPush t = G.realPush t) ∧
  (G.toFinite H).coupledHistory = (G'.toFinite H).coupledHistory

/-- PV20.1.7, draw by draw on any fixed subspace. Primitive data and the
additive driver agree; the starts differ by rows in the orthogonal complement.
Only the first actual activity path is held in the subspace. No hold on presence,
common records, row evolution or coefficient evolution is assumed. -/
theorem silent_twin (G G' : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (w : Fin N → Fin N → ℝ) (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hd : G'.data = G.data) (hdr : G'.driver = G.driver) (hr : G'.read = G.read)
    (hp : G'.pause = G.pause) (hre : G'.reads = G.reads)
    (hs : G'.start = start G w)
    (hw : ∀ i, WithLp.toLp 2 (w i) ∈ Sᗮ)
    (hx : ∀ t ∈ Icc (0 : ℝ) H, WithLp.toLp 2 (G.x t) ∈ S) :
    Agreement G G' H w := by
  have ho : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, ∑ j, w i j * G.x t j = 0 := by
    intro t ht i
    have h := S.inner_left_of_mem_orthogonal (hx t ht) (hw i)
    simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h
  have he : G' = { G with start := start G w } :=
    PhysicalGlobalData.ext_of hd hs hdr hr hp hre
  subst G'
  exact ⟨fun t ht ↦ ⟨prepared_state G H w ho t ht,
    (prepared_reads G H w ho t ht).1, (prepared_reads G H w ho t ht).2,
    prepared_push G H w ho t ht⟩, (prepared_unique G H w ho).1⟩

/-- The relation-row difference in the agreement is exactly the initial
row translation times the exponential of the first run's negative dose. -/
theorem Agreement.row {G G' : PhysicalGlobalData N n T Λ} {H : ℝ≥0}
    {w : Fin N → Fin N → ℝ} (h : Agreement G G' H w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) (i j : Fin N) :
    mindRelation (G'.state t) i j - mindRelation (G.state t) i j =
      Real.exp (-∫ s in (0 : ℝ)..t, G.gain s * (G.data.β * G.x s i)) * w i j := by
  rw [(h.1 t ht).1, shift_relation]
  simp only [delta, doseRetention, ProjectedHistory.loss]
  ring

/-- PV20.1.7 on the mind's own noise. The experiments have the same
instance, ground, world and horizon; their primitive starts differ only by
the indicated orthogonal rows. The sole stochastic hold is the entry's common
deterministic own loading. On one probability-one event every draw whose
first activity stays in S has all of the silent-twin conclusions. -/
theorem silent_twin_own {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E E' : StateExperiment Ω N n T Λ J)
    (hm : E'.mind = E.mind) (hg : E'.ground = E.ground)
    (hH : E'.horizon = E.horizon) (hworld : E'.world.world = E.world.world)
    (w : Ω → Fin N → Fin N → ℝ)
    (hs : ∀ ω, (E'.start.state ω).val = shift (E.start.state ω).val (w ω))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hw : ∀ ω i, WithLp.toLp 2 (w ω i) ∈ Sᗮ)
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) (E.horizon : ℝ))))
    (h0 : ∀ c j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E.ownLoading ω s c j = f c j (s : ℝ))
    (h1 : ∀ c j, ∀ᵐ ω ∂E.ground.μ,
      ∀ᵐ (s : ℝ≥0) ∂MathFin.ItoIntegralCLM.timeMeasure_T E.horizon,
        E'.ownLoading ω s c j = f c j (s : ℝ)) :
    ∀ᵐ ω ∂E.ground.μ, ∀ H : ℝ≥0,
      (∀ t ∈ Icc (0 : ℝ) H, WithLp.toLp 2 ((E.supportHistory ω).x t) ∈ S) →
        Agreement (E.supportHistory ω) (E'.supportHistory ω) H (w ω) := by
  classical
  have hgood : ∀ᵐ ω ∂E.ground.μ, E'.own.data.toPhysicalNoiseData.Good ω := by
    rw [← hg]
    exact physicalBrownian_good_ae _
  filter_upwards [E.ownPath_matched_deterministic E' hg hH f h0 h1,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData, hgood] with ω he hG hG' H hx
  apply silent_twin (E.supportHistory ω) (E'.supportHistory ω) H (w ω) S
  · change canonicalPresenceData E'.mind.drift = canonicalPresenceData E.mind.drift
    rw [hm]
  · apply ContinuousMap.ext
    intro t
    funext c
    exact (E'.own_driver_eq hG' t c).trans ((he t c).trans (E.own_driver_eq hG t c).symm)
  · change (fun t h ↦ if E'.own.data.toPhysicalNoiseData.Good ω then
        E'.world.world t h ω else 0) =
      (fun t h ↦ if E.own.data.toPhysicalNoiseData.Good ω then E.world.world t h ω else 0)
    simp only [hG', hG, ite_true, hworld]
  · change E'.mind.pause = E.mind.pause
    rw [hm]
  · change E'.mind.reads = E.mind.reads
    rw [hm]
  · exact Subtype.ext (hs ω)
  · exact hw ω
  · exact hx

/-- Constant amplitude supplies the stochastic hold in `silent_twin_own`;
no equality of independently constructed drivers or records is assumed. -/
theorem silent_twin_own_constant {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E E' : StateExperiment Ω N n T Λ J) (K : ConstantInstanceNoise E.mind)
    (hm : E'.mind = E.mind) (hg : E'.ground = E.ground)
    (hH : E'.horizon = E.horizon) (hworld : E'.world.world = E.world.world)
    (w : Ω → Fin N → Fin N → ℝ)
    (hs : ∀ ω, (E'.start.state ω).val = shift (E.start.state ω).val (w ω))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hw : ∀ ω i, WithLp.toLp 2 (w ω i) ∈ Sᗮ) :
    ∀ᵐ ω ∂E.ground.μ, ∀ H : ℝ≥0,
      (∀ t ∈ Icc (0 : ℝ) H, WithLp.toLp 2 ((E.supportHistory ω).x t) ∈ S) →
        Agreement (E.supportHistory ω) (E'.supportHistory ω) H (w ω) := by
  obtain ⟨f, hf⟩ := E.ownLoading_constant_deterministic K
  exact silent_twin_own E E' hm hg hH hworld w hs S hw f (hf E rfl) (hf E' hm)

end
end MindFormal.SilentTwin
