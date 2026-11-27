import MindFormal.Run.A641Awareness.MeanRows
import MindFormal.Tools.A641Awareness.TimeOccupation
import MindFormal.Tools.A641Awareness.MatrixGeometry
import MindFormal.Tools.A641Awareness.StackRank

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory GroupsWorld GivenCompleteHistory Module Submodule Set
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) (hB:=hB))
  {C : Type*} [Fintype C]

def presenceVector (a : A) (column : C → Fin (N a)) (ω : Ω) (t : ℝ) : EuclideanSpace ℝ C :=
  WithLp.toLp 2 (fun j ↦ meanPresence E a ω (column j) t)

def weightVector (a : A) (i : Fin (N a)) (column : C → Fin (N a))
    (ω : Ω) (t : ℝ) : EuclideanSpace ℝ C :=
  WithLp.toLp 2 (fun j ↦ meanWeight E a ω i (column j) t)

def noiseVector (k : ℕ) (a : A) (i : Fin (N a)) (column : C → Fin (N a))
    (ω : Ω) (t : ℝ) : EuclideanSpace ℝ C :=
  WithLp.toLp 2 (fun j ↦ innovation E k a (.inl (i,column j)) ω t)

/-- Exactly the finite integrals and square deviations used in (2.2).
These are observation/moment holds, not a supplied remainder or rank bound. -/
structure MeanRowHold (H : ℝ≥0) (ω : Ω) (a : A) (i : Fin (N a))
    (column : C → Fin (N a)) : Prop where
  exposure : 0 < timeMean H (loss E a ω i)
  force : IntervalIntegrable (meanForce E a ω i) volume 0 H
  gamma : IntervalIntegrable (loss E a ω i) volume 0 H
  presence : ∀ j,IntervalIntegrable (meanPresence E a ω (column j)) volume 0 H
  weight : ∀ j,IntervalIntegrable (meanWeight E a ω i (column j)) volume 0 H
  force_presence : ∀ j,IntervalIntegrable
    (fun t ↦ meanForce E a ω i t*meanPresence E a ω (column j) t) volume 0 H
  gamma_weight : ∀ j,IntervalIntegrable
    (fun t ↦ loss E a ω i t*meanWeight E a ω i (column j) t) volume 0 H
  force_square : MemLp (fun t ↦ meanForce E a ω i t-
    (∫ z,meanForce E a ω i z ∂timeOccupation H)) 2 (timeOccupation H)
  gamma_square : MemLp (fun t ↦ loss E a ω i t-
    (∫ z,loss E a ω i z ∂timeOccupation H)) 2 (timeOccupation H)
  presence_square : MemLp (fun t ↦ presenceVector E a column ω t-
    (∫ z,presenceVector E a column ω z ∂timeOccupation H)) 2 (timeOccupation H)
  weight_square : MemLp (fun t ↦ weightVector E a i column ω t-
    (∫ z,weightVector E a i column ω z ∂timeOccupation H)) 2 (timeOccupation H)

def nativeRemainder (k : ℕ) (H : ℝ≥0) (ω : Ω) (a : A) (i : Fin (N a))
    (column : C → Fin (N a)) : EuclideanSpace ℝ C :=
  (timeMean H (loss E a ω i))⁻¹ •
    (centeredCovariance (timeOccupation H) (meanForce E a ω i) (presenceVector E a column ω)-
      centeredCovariance (timeOccupation H) (loss E a ω i) (weightVector E a i column ω)-
      (H:ℝ)⁻¹ • (weightVector E a i column ω H-weightVector E a i column ω 0)+
      (H:ℝ)⁻¹ • (noiseVector E k a i column ω H-noiseVector E k a i column ω 0))

def nativeRemainderBill (k : ℕ) (H : ℝ≥0) (ω : Ω) (a : A) (i : Fin (N a))
    (column : C → Fin (N a)) : ℝ :=
  (standardDeviation (timeOccupation H) (meanForce E a ω i)*
      standardDeviation (timeOccupation H) (presenceVector E a column ω)+
    standardDeviation (timeOccupation H) (loss E a ω i)*
      standardDeviation (timeOccupation H) (weightVector E a i column ω)+
    ‖weightVector E a i column ω H-weightVector E a i column ω 0‖/H+
    ‖noiseVector E k a i column ω H-noiseVector E k a i column ω 0‖/H)/
      timeMean H (loss E a ω i)

theorem nativeRemainder_bound (k : ℕ) {H : ℝ≥0} (hH : 0 < H) (ω : Ω)
    (a : A) (i : Fin (N a)) (column : C → Fin (N a))
    (h : MeanRowHold E H ω a i column) :
    ‖nativeRemainder E k H ω a i column‖ ≤ nativeRemainderBill E k H ω a i column :=
  remainder_norm_bound _ _ _ _ _ _ _ (show (0:ℝ)<H from hH) h.exposure
    h.force_square h.presence_square h.gamma_square h.weight_square

theorem nativeRemainder_coordinate (k : ℕ) {H : ℝ≥0} (hH : 0 < H) (ω : Ω)
    (a : A) (i : Fin (N a)) (column : C → Fin (N a))
    (h : MeanRowHold E H ω a i column) (j : C) :
    nativeRemainder E k H ω a i column j=
      (timeCov H (meanForce E a ω i) (meanPresence E a ω (column j))-
        timeCov H (loss E a ω i) (meanWeight E a ω i (column j))-
        (meanWeight E a ω i (column j) H-meanWeight E a ω i (column j) 0)/H+
        (innovation E k a (.inl (i,column j)) ω H-
          innovation E k a (.inl (i,column j)) ω 0)/H)/timeMean H (loss E a ω i) := by
  have hc := vector_time_cov (show (0:ℝ)<H from hH) (meanForce E a ω i)
    (presenceVector E a column ω) h.force h.presence h.force_presence j
  have hw := vector_time_cov (show (0:ℝ)<H from hH) (loss E a ω i)
    (weightVector E a i column ω) h.gamma h.weight h.gamma_weight j
  simp only [nativeRemainder,PiLp.smul_apply,PiLp.sub_apply,PiLp.add_apply,smul_eq_mul,hc,hw]
  simp only [weightVector,noiseVector,presenceVector,PiLp.toLp_apply]
  ring

/-- The common stopped original window is chosen before the monitored
rows and columns. No sampled or unmonitored coordinate leaves the writer. -/
theorem native_mean_identity
    (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,0 < H → ∃ k : ℕ,H ≤ (E.equations.window k).time ω ∧
      ∀ a (i : Fin (N a)) (column : C → Fin (N a)),MeanRowHold E H ω a i column → ∀ j,
      timeMean H (meanWeight E a ω i (column j))=
        timeMean H (meanForce E a ω i)/timeMean H (loss E a ω i)*
          timeMean H (meanPresence E a ω (column j))+
        nativeRemainder E k H ω a i column j := by
  filter_upwards [coordinate_dynamics E,E.equations.coverage,E.normal.net,
    E.normal.lower_absent,E.normal.upper_absent] with ω he hc hn hl hu H hH
  obtain ⟨k,hk⟩ := hc H
  refine ⟨k,hk,?_⟩
  intro a i column h j
  rw [nativeRemainder_coordinate E k hH ω a i column h j]
  have hp (t : ℝ≥0) : E.observed.push a t ω (.inl (i,column j))=0 := by
    rw [hn a t,Pi.sub_apply,hl a _ (lower a i (column j)),hu a _ (upper a i (column j)),sub_self]
  have hh := (he k a H hk (.inl (i,column j))).2 H le_rfl
  rw [hp,add_zero] at hh
  have hi : (∫ s in (0:ℝ)..(H:ℝ),writer E a ω s.toNNReal (.inl (i,column j)))=
      (∫ s in (0:ℝ)..(H:ℝ),meanForce E a ω i s*meanPresence E a ω (column j) s)-
        (∫ s in (0:ℝ)..(H:ℝ),loss E a ω i s*meanWeight E a ω i (column j) s) := by
    simp_rw [mean_writer]
    exact intervalIntegral.integral_sub (h.force_presence j) (h.gamma_weight j)
  rw [hi] at hh
  have hN0 : innovation E k a (.inl (i,column j)) ω 0=0 := by
    simp only [innovation,Real.toNNReal_zero,GroupsWorld.rowCont_zero]
  apply mean_row_rearrange (show (H:ℝ)≠0 from (show (0:ℝ)<H from hH).ne') h.exposure.ne'
  unfold timeMean
  rw [hN0]
  simp only [meanWeight,state,mindRelation,Real.toNNReal_coe,Real.toNNReal_zero] at hh ⊢
  field_simp
  nlinarith only [hh]

end
end MindFormal.A641Awareness
