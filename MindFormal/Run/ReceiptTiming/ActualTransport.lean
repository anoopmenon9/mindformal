import MindFormal.Run.ReceiptTiming.ActualAccounting
import MindFormal.Tools.ReceiptTiming.InnovationIdentification
import MindFormal.Tools.ReceiptTiming.FundamentalAdapted
import MindFormal.Equations.PhysicalCoefficientRegularity

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory Filter Topology
open scoped BigOperators NNReal

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]

def actualContentMatrix (d : MindDriftData C n T Λ) (s : ℝ → MindState C n T Λ)
    (kind : Fin n) (horizon : T) (t : ℝ) : C → C → ℝ :=
  contentTransport (d.η kind) (d.τ horizon)
    (fun i ↦ d.presence (mindTrace (s t) i)) (assembledPresenceRate d (s t))

def actualContentForcing (d : MindDriftData C n T Λ) (u : ℝ → C → ℝ)
    (s : ℝ → MindState C n T Λ) (kind : Fin n) (t : ℝ) (i : C) : ℝ :=
  d.η kind*d.presence (mindTrace (s t) i)*d.reward (u t) kind

def contentValues (s : ℝ → MindState C n T Λ) (kind : Fin n) (horizon : T)
    (t : ℝ) (i : C) : ℝ := mindValue (s t) i kind horizon

omit [Fintype T] in
theorem actual_content_drift (d : MindDriftData C n T Λ)
    (hid : ∀ r,d.response r=r) (u q : C → ℝ) (s : MindState C n T Λ)
    (kind : Fin n) (horizon : T) (i : C) :
    assembledDrift d u q s (.inr (.inr (.inl (i,kind,horizon))))=
      matrixApply (actualContentMatrix d (fun _ ↦ s) kind horizon 0)
        (contentValues (fun _ ↦ s) kind horizon 0) i+
      actualContentForcing d (fun _ ↦ u) (fun _ ↦ s) kind 0 i := by
  change d.presence (mindTrace s i)*d.η kind*
    d.response (assembledResidual d u s horizon) kind=_
  rw [hid]
  exact (full_content_drift (d.η kind) (d.τ horizon) (d.reward u kind)
    (fun i ↦ d.presence (mindTrace s i)) (assembledPresenceRate d s)
    (fun i ↦ mindValue s i kind horizon) i).trans (add_comm _ _)

theorem actualContentMatrix_continuous (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) (s : ℝ → MindState C n T Λ)
    (hs : Continuous s) (hphys : ∀ t,PhysicalMindState (s t))
    (kind : Fin n) (horizon : T) : Continuous (actualContentMatrix d s kind horizon) := by
  have hreg := extendMindData_regular d hd
  have htrace (i : C) : Continuous (fun t ↦ mindTrace (s t) i) := by
    unfold mindTrace
    fun_prop
  have htr (t : ℝ) (i : C) : positiveVector (mindTrace (s t) i)=mindTrace (s t) i :=
    positiveVector_properties.2.2.2 _ ((hphys t).2 i)
  have hC (i : C) : Continuous (fun t ↦ d.presence (mindTrace (s t) i)) := by
    have hc := hreg.presence.continuous.comp (htrace i)
    simpa only [extendMindData,Function.comp_def,htr] using hc
  have hCp (i : C) (l : Λ) :
      Continuous (fun t ↦ d.presenceDerivative (mindTrace (s t) i) l) := by
    have hc := (continuous_apply l).comp (hreg.derivative.continuous.comp (htrace i))
    simpa only [extendMindData,Function.comp_def,htr] using hc
  unfold actualContentMatrix contentTransport assembledPresenceRate mindActivity
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fun_prop

/-- W2.2 on a complete actual III continuation, at identity response.
The given original aggregate innovation has unrestricted source index and
loading representation. Existence here is only for the finite content
fundamental matrix; the actual mind's continuation equations are consumed.
The inverse is AC and its original-driver integral is identified by left sums. -/
theorem actual_content_transport (d : MindDriftData C n T Λ)
    (hd : PhysicalCoefficientRegularity d) (hid : ∀ r,d.response r=r)
    (u q : ℝ → C → ℝ) (s ξ : ℝ → MindState C n T Λ)
    (hs : Continuous s) (hξ : Continuous ξ) (hphys : ∀ t,PhysicalMindState (s t))
    (H : ℝ≥0) (kind : Fin n) (horizon : T)
    (hf : ∀ i,IntervalIntegrable (fun t ↦ actualContentForcing d u s kind t i) volume 0 H)
    (heq : ∀ t ∈ Icc 0 (H:ℝ),∀ i,
      s t (.inr (.inr (.inl (i,kind,horizon))))-s 0 (.inr (.inr (.inl (i,kind,horizon))))=
        (∫ r in (0:ℝ)..t,assembledDrift d (u r) (q r) (s r)
          (.inr (.inr (.inl (i,kind,horizon)))))+
        (ξ t (.inr (.inr (.inl (i,kind,horizon))))-ξ 0 (.inr (.inr (.inl (i,kind,horizon)))))) :
    ∃ F : FundamentalPair H (actualContentMatrix d s kind horizon),
      contentValues s kind horizon H=matrixApply (F.U H)
        (contentValues s kind horizon 0+
          (fun i ↦ ∫ t in (0:ℝ)..H,matrixApply (F.V t) (actualContentForcing d u s kind t) i)+
          (fun i ↦ ∑ j,transportedInnovation (fun t ↦ F.V t i j)
            (fun t ↦ contentValues ξ kind horizon t j) H)) ∧
      (∀ i j,BoundedVariationOn (fun t ↦ F.V t i j) (Icc 0 (H:ℝ))) ∧
      ∀ i j,Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
        F.V (MathFin.QuadraticVariationL2.unifPart H n k) i j*
          (contentValues ξ kind horizon (MathFin.QuadraticVariationL2.unifPart H n (k+1)) j-
            contentValues ξ kind horizon (MathFin.QuadraticVariationL2.unifPart H n k) j))
        atTop (𝓝 (transportedInnovation (fun t ↦ F.V t i j)
          (fun t ↦ contentValues ξ kind horizon t j) H)) := by
  have hL := actualContentMatrix_continuous d hd s hs hphys kind horizon
  let F := Classical.choice (fundamental_pair_exists H.coe_nonneg _ hL)
  have hv : Continuous (contentValues s kind horizon) := by unfold contentValues mindValue; fun_prop
  have hm : Continuous (contentValues ξ kind horizon) := by unfold contentValues mindValue; fun_prop
  refine ⟨F,F.transport H.coe_nonneg hL _ _ _ hv hm hf ?_,?_,F.original_left_sums hL _ hm⟩
  · intro t ht i
    have he := heq t ht i
    have hedrift (r : ℝ) : assembledDrift d (u r) (q r) (s r)
        (.inr (.inr (.inl (i,kind,horizon))))=
        matrixApply (actualContentMatrix d s kind horizon r) (contentValues s kind horizon r) i+
          actualContentForcing d u s kind r i := actual_content_drift d hid _ _ _ _ _ _
    simpa only [hedrift,contentValues,mindValue] using he
  · intro i j
    simpa only [uIcc_of_le H.coe_nonneg] using F.finiteVariation.2 i j

end
end MindFormal.ReceiptTiming
