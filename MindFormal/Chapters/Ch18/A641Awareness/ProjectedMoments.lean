import MindTag
import MindFormal.Run.A641Awareness.ProjectedObservable

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory GroupsWorld Set Filter
open CountableScopeRepair.CompleteProjection
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

theorem stationary_time_mean (H : ℝ≥0) (f : ℝ≥0 → Ω → ℝ)
    (hj : Integrable (fun p : Ω × ℝ ↦ f p.2.toNNReal p.1)
      (μ.prod (volume.restrict (Ioc 0 H))))
    (hl : ∀ t ∈ Ioc (0:ℝ) H,IdentDistrib (f t.toNNReal) (f 0) μ μ) :
    (∫ ω,∫ t in Ioc 0 H,f t ω ∂timeMeasure ∂μ)=H*(∫ ω,f 0 ω ∂μ) := by
  simp_rw [setIntegral_Ioc_timeMeasure,intervalIntegral.integral_of_le H.coe_nonneg]
  rw [integral_integral_swap hj]
  calc
    _ = ∫ _t in Ioc (0:ℝ) H,(∫ ω,f 0 ω ∂μ) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (hl t ht).integral_eq
    _ = _ := by simp

def projectedLoss {D : Type*} [Fintype D] (a : A) (Q : D → Fin (N a) → ℝ)
    (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  let s := E.observed.path a t ω
  d.β*rowGain d (E.observed.input t ω a) s*mindActivity s i*
    ∑ k,(projectRow Q (mindRelation s i) k)^2

def projectedForce {D : Type*} [Fintype D] (a : A) (Q : D → Fin (N a) → ℝ)
    (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  let d := (E.observed.member a).drift
  let s := E.observed.path a t ω
  rowGain d (E.observed.input t ω a) s*
    fullRowForce d (E.observed.input t ω a) (E.observed.rawMode t ω a) s i*
      ∑ k,projectRow Q (mindRelation s i) k*
        projectRow Q (fun j ↦ d.presence (mindTrace s j)) k

def projectedQV {D : Type*} [Fintype D] (a : A) (Q : D → Fin (N a) → ℝ)
    (i : Fin (N a)) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k,∑ source,(∑ j,Q k j*(E.observed.member a).amplitude
    (E.observed.path a t ω,E.observed.input t ω a,E.observed.rawMode t ω a)
      (.inl (i,j)) source)^2

/-- Requisite stationary moments and the actual projected observable's
stopped-expectation passage. The endpoint and writer laws are projections
of the selected stationary augmented continuation. They assert no balance.
The passage samples the original native rows, not centered surrogates. -/
structure ProjectedMomentHold {D : Type*} [Fintype D] (a : A)
    (Q : D → Fin (N a) → ℝ) (i : Fin (N a)) (H : ℝ≥0) where
  positive : 0 < H
  passage : ObservableUnstopping E (fun _ ↦ H) a (projectedSquare (relationWeights Q i))
  endpointLaw : IdentDistrib
    (fun ω ↦ projectedSquare (relationWeights Q i) (E.observed.path a H ω))
    (fun ω ↦ projectedSquare (relationWeights Q i) (E.observed.path a 0 ω)) μ μ
  lossMoment : Integrable (projectedLoss E a Q i 0) μ
  forceMoment : Integrable (projectedForce E a Q i 0) μ
  writerJoint : Integrable (fun p : Ω × ℝ ↦
    2*(-projectedLoss E a Q i p.2.toNNReal p.1+projectedForce E a Q i p.2.toNNReal p.1))
      (μ.prod (volume.restrict (Ioc 0 H)))
  qvJoint : Integrable (fun p : Ω × ℝ ↦ projectedQV E a Q i p.2.toNNReal p.1)
    (μ.prod (volume.restrict (Ioc 0 H)))
  writerLaw : ∀ t ∈ Ioc (0:ℝ) H,IdentDistrib
    (fun ω ↦ 2*(-projectedLoss E a Q i t.toNNReal ω+projectedForce E a Q i t.toNNReal ω))
    (fun ω ↦ 2*(-projectedLoss E a Q i 0 ω+projectedForce E a Q i 0 ω)) μ μ
  qvLaw : ∀ t ∈ Ioc (0:ℝ) H,
    IdentDistrib (projectedQV E a Q i t.toNNReal) (projectedQV E a Q i 0) μ μ

/-- PV20.1's centered stationary squared transverse-row balance.
P: the complete native experiment and a fixed projection (in particular
the source's orthogonal transverse projection). H: requisite stationary
product/QV moments and the observable's original-row expectation passage.
C: twice the actual gain-weighted receiving contraction equals twice the
signed complete forcing plus the full projected original covariance.
Every nonlinear product and shared-source cross covariance is retained.
No stationary law or convergence is constructed by this conditional claim. -/
@[clause "23.10" 43]
theorem result_23_10_43_L645 (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U)
    {D : Type*} [Fintype D] (a : A) (Q : D → Fin (N a) → ℝ)
    (i : Fin (N a)) (H : ℝ≥0) (h : ProjectedMomentHold E a Q i H) :
    2*(∫ ω,projectedLoss E a Q i 0 ω ∂μ)=
      2*(∫ ω,projectedForce E a Q i 0 ω ∂μ)+(∫ ω,projectedQV E a Q i 0 ω ∂μ) := by
  have hh := observable_expectation E hnull (fun _ ↦ H) a
    (projectedSquare (relationWeights Q i)) (projectedSquare_smooth _) h.passage
  rw [h.endpointLaw.integral_eq,sub_self] at hh
  have hd (t : ℝ≥0) (ω : Ω) :
      (∑ c,stateFirst (projectedSquare (relationWeights Q i))
        (E.observed.path a t ω) c*writer E a t ω c)=
        2*(-projectedLoss E a Q i t ω+projectedForce E a Q i t ω) := by
    simpa only [writer,EquationInstance.drift,projectedLoss,projectedForce,neg_mul] using
      relationSquare_drift Q i (E.observed.member a).drift
        (E.observed.input t ω a) (E.observed.rawMode t ω a) (E.observed.path a t ω)
  simp_rw [hd,relationSquare_qv] at hh
  change 0=(∫ ω,∫ t in Ioc 0 H,
    2*(-projectedLoss E a Q i t ω+projectedForce E a Q i t ω) ∂timeMeasure ∂μ)+
      (∫ ω,∫ t in Ioc 0 H,projectedQV E a Q i t ω ∂timeMeasure ∂μ) at hh
  rw [stationary_time_mean H _ h.writerJoint h.writerLaw,
    stationary_time_mean H _ h.qvJoint h.qvLaw,integral_const_mul] at hh
  have hs : (∫ ω,-projectedLoss E a Q i 0 ω+projectedForce E a Q i 0 ω ∂μ)=
      -(∫ ω,projectedLoss E a Q i 0 ω ∂μ)+(∫ ω,projectedForce E a Q i 0 ω ∂μ) := by
    simpa only [Pi.add_apply,Pi.neg_apply,integral_neg] using
      integral_add h.lossMoment.neg h.forceMoment
  rw [hs] at hh
  have hz : (H:ℝ)*
      (2*(-(∫ ω,projectedLoss E a Q i 0 ω ∂μ)+
        (∫ ω,projectedForce E a Q i 0 ω ∂μ))+(∫ ω,projectedQV E a Q i 0 ω ∂μ))=0 := by
    linarith only [hh]
  have he := (mul_eq_zero.mp hz).resolve_left
    (show (H:ℝ) ≠ 0 from (show (0:ℝ) < H from h.positive).ne')
  linarith only [he]

end
end MindFormal.A641Awareness
