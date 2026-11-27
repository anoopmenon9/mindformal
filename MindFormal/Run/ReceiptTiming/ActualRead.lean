import MindFormal.Run.ReceiptTiming.ActualTransport
import MindFormal.Tools.ReceiptTiming.ReadTransport

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype T] [Fintype Λ]

/-- The III projection of a given actual continuation. Inputs, focus, full
state and original aggregate innovation are retained separately in each arm.
The innovation may come from any source-admitted representation, including
countable square-summable rows; no source type or loading is restricted here.
This interface consumes an actual continuation and asserts no GW1 existence. -/
structure IIIHistory (d : MindDriftData C n T Λ) (H : ℝ≥0) where
  input : ℝ → C → ℝ
  focus : ℝ → C → ℝ
  state : ℝ → MindState C n T Λ
  innovation : ℝ → MindState C n T Λ
  continuous_state : Continuous state
  continuous_innovation : Continuous innovation
  physical : ∀ t,PhysicalMindState (state t)
  integrable : ∀ i : ValueIndex (C:=C) (T:=T) (n:=n),IntervalIntegrable
    (fun t ↦ assembledDrift d (input t) (focus t) (state t)
      (.inr (.inr (.inl i)))) volume 0 H
  equation : ∀ t ∈ Icc 0 (H:ℝ),∀ i : ValueIndex (C:=C) (T:=T) (n:=n),
    state t (.inr (.inr (.inl i)))-state 0 (.inr (.inr (.inl i)))=
      (∫ r in (0:ℝ)..t,assembledDrift d (input r) (focus r) (state r)
        (.inr (.inr (.inl i))))+
      (innovation t (.inr (.inr (.inl i)))-innovation 0 (.inr (.inr (.inl i))))

variable {d : MindDriftData C n T Λ} {H : ℝ≥0}

def TwoHistoryIdentity (A B : IIIHistory d H)
    (ell : ValueIndex (C:=C) (T:=T) (n:=n) → ℝ) : Prop :=
  fixedRead ell (values B.state) H-fixedRead ell (values A.state) H=
    fixedRead ell (values B.state) 0-fixedRead ell (values A.state) 0+
    (∫ t in (0:ℝ)..H,
      readDrift ell (valueDrift d B.input B.state) t-
        readDrift ell (valueDrift d A.input A.state) t)+
    (fixedRead ell (values B.innovation) H-fixedRead ell (values B.innovation) 0)-
    (fixedRead ell (values A.innovation) H-fixedRead ell (values A.innovation) 0)

theorem IIIHistory.compare (A B : IIIHistory d H)
    (ell : ValueIndex (C:=C) (T:=T) (n:=n) → ℝ) : TwoHistoryIdentity A B ell :=
  actual_two_history d A.input A.focus B.input B.focus A.state A.innovation
    B.state B.innovation ell 0 H A.integrable B.integrable
    (A.equation H ⟨H.coe_nonneg,le_rfl⟩) (B.equation H ⟨H.coe_nonneg,le_rfl⟩)

def IIIHistory.presences (A : IIIHistory d H) (t : ℝ) (i : C) : ℝ :=
  d.presence (mindTrace (A.state t) i)

def IIIHistory.entering (A : IIIHistory d H) (kind : Fin n) (horizon : T)
    (F : FundamentalPair H (actualContentMatrix d A.state kind horizon)) (ell : C → ℝ) : ℝ :=
  readAfter ell (F.U H) (contentValues A.state kind horizon 0)

def IIIHistory.transportedNoise (A : IIIHistory d H) (kind : Fin n) (horizon : T)
    (F : FundamentalPair H (actualContentMatrix d A.state kind horizon)) (ell : C → ℝ) : ℝ :=
  readAfter ell (F.U H) (fun i ↦ ∑ j,transportedInnovation
    (fun t ↦ F.V t i j) (fun t ↦ contentValues A.innovation kind horizon t j) H)

def ReadRepresentation (A : IIIHistory d H) (kind : Fin n) (horizon : T)
    (F : FundamentalPair H (actualContentMatrix d A.state kind horizon)) (ell : C → ℝ) : Prop :=
  vectorRead ell (contentValues A.state kind horizon H)=
    A.entering kind horizon F ell+
      (∫ t in (0:ℝ)..H,rewardKernel F (d.η kind) A.presences ell t*
        d.reward (A.input t) kind)+A.transportedNoise kind horizon F ell

/-- Applying the declared signed read to the actual full-content operator
derives its reward kernel, entering term and original innovation term. Each
kind and horizon uses its own rate; cost is a separately signed read. -/
theorem IIIHistory.read_representation (A : IIIHistory d H)
    (hd : PhysicalCoefficientRegularity d) (hid : ∀ r,d.response r=r)
    (kind : Fin n) (horizon : T)
    (hf : ∀ i,IntervalIntegrable
      (fun t ↦ actualContentForcing d A.input A.state kind t i) volume 0 H)
    (F : FundamentalPair H (actualContentMatrix d A.state kind horizon)) (ell : C → ℝ) :
    ReadRepresentation A kind horizon F ell := by
  have hL := actualContentMatrix_continuous d hd A.state A.continuous_state A.physical
    kind horizon
  have hv : Continuous (contentValues A.state kind horizon) := by
    have hc := A.continuous_state
    unfold contentValues mindValue
    fun_prop
  have hm : Continuous (contentValues A.innovation kind horizon) := by
    have hc := A.continuous_innovation
    unfold contentValues mindValue
    fun_prop
  have heq : ∀ t ∈ Icc 0 (H:ℝ),∀ i,
      contentValues A.state kind horizon t i-contentValues A.state kind horizon 0 i=
      (∫ r in (0:ℝ)..t,matrixApply (actualContentMatrix d A.state kind horizon r)
        (contentValues A.state kind horizon r) i+
        actualContentForcing d A.input A.state kind r i)+
      (contentValues A.innovation kind horizon t i-
        contentValues A.innovation kind horizon 0 i) := by
    intro t ht i
    have he := A.equation t ht (i,kind,horizon)
    have hedrift (r : ℝ) : assembledDrift d (A.input r) (A.focus r) (A.state r)
        (.inr (.inr (.inl (i,kind,horizon))))=
        matrixApply (actualContentMatrix d A.state kind horizon r)
          (contentValues A.state kind horizon r) i+
        actualContentForcing d A.input A.state kind r i :=
      actual_content_drift d hid _ _ _ _ _ _
    simpa only [hedrift,contentValues,mindValue] using he
  have hr := F.read_transport H.coe_nonneg hL _ _ _ hv hm hf heq ell
  have hk (t : ℝ) : readAfter ell (F.U H)
      (matrixApply (F.V t) (actualContentForcing d A.input A.state kind t))=
      rewardKernel F (d.η kind) A.presences ell t*d.reward (A.input t) kind := by
    change readAfter ell (F.U H)
      (matrixApply (F.V t) (fun i ↦ d.η kind*A.presences t i*d.reward (A.input t) kind))=_
    exact rewardKernel_factor F (d.η kind) A.presences ell
      (fun r ↦ d.reward (A.input r) kind) t
  simp_rw [hk] at hr
  simpa only [ReadRepresentation,IIIHistory.entering,IIIHistory.transportedNoise] using hr

/-- Adaptation of the actual exposure matrix follows from the actual state,
using the physically retracted primitive extension only to prove Borelness. -/
theorem actualContentMatrix_adapted {Ω : Type*} [MeasurableSpace Ω]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    (ℱ : ℝ → MeasurableSpace Ω) (s : Ω → ℝ → MindState C n T Λ)
    (ha : ∀ t,0 ≤ t → @Measurable Ω _ (ℱ t) inferInstance (fun ω ↦ s ω t))
    (hphys : ∀ ω t,PhysicalMindState (s ω t)) (kind : Fin n) (horizon : T) :
    ∀ t,0 ≤ t → @Measurable Ω (C → C → ℝ) (ℱ t) inferInstance
      (fun ω ↦ actualContentMatrix d (s ω) kind horizon t) := by
  let f := fun z : MindState C n T Λ ↦
    contentTransport (d.η kind) (d.τ horizon)
      (fun i ↦ (extendMindData d).presence (mindTrace z i))
      (assembledPresenceRate (extendMindData d) z)
  have hreg := extendMindData_regular d hd
  have hf : Continuous f := by
    have htrace (i : C) : Continuous (fun z : MindState C n T Λ ↦ mindTrace z i) := by
      unfold mindTrace
      fun_prop
    have hC (i : C) : Continuous (fun z : MindState C n T Λ ↦
        (extendMindData d).presence (mindTrace z i)) :=
      hreg.presence.continuous.comp (by unfold mindTrace; fun_prop)
    have hCp (i : C) (l : Λ) : Continuous (fun z : MindState C n T Λ ↦
        (extendMindData d).presenceDerivative (mindTrace z i) l) :=
      (continuous_apply l).comp
        (hreg.derivative.continuous.comp (by unfold mindTrace; fun_prop))
    unfold f contentTransport assembledPresenceRate mindActivity
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fun_prop
  intro t ht
  have heq (ω : Ω) : f (s ω t)=actualContentMatrix d (s ω) kind horizon t := by
    have htr (i : C) : positiveVector (mindTrace (s ω t) i)=mindTrace (s ω t) i :=
      positiveVector_properties.2.2.2 _ ((hphys ω t).2 i)
    ext i j
    dsimp only [f,actualContentMatrix,contentTransport,assembledPresenceRate,extendMindData,
      Function.comp_def]
    rw [htr i,htr j]
  have hefun : (fun ω ↦ actualContentMatrix d (s ω) kind horizon t)=
      f ∘ (fun ω ↦ s ω t) := funext fun ω ↦ (heq ω).symm
  rw [hefun]
  exact hf.measurable.comp (ha t ht)

theorem actual_fundamental_adapted {Ω : Type*} [MeasurableSpace Ω]
    (d : MindDriftData C n T Λ) (hd : PhysicalCoefficientRegularity d)
    (ℱ : ℝ → MeasurableSpace Ω) (hℱ : Monotone ℱ)
    (s : Ω → ℝ → MindState C n T Λ) (hc : ∀ ω,Continuous (s ω))
    (ha : ∀ t,0 ≤ t → @Measurable Ω _ (ℱ t) inferInstance (fun ω ↦ s ω t))
    (hphys : ∀ ω t,PhysicalMindState (s ω t)) (kind : Fin n) (horizon : T)
    (F : ∀ ω,FundamentalPair H (actualContentMatrix d (s ω) kind horizon)) :
    ∀ t ∈ Icc 0 (H:ℝ),
      @Measurable Ω (C → C → ℝ) (ℱ t) inferInstance (fun ω ↦ (F ω).U t) ∧
      @Measurable Ω (C → C → ℝ) (ℱ t) inferInstance (fun ω ↦ (F ω).V t) :=
  fundamental_adapted H.coe_nonneg ℱ hℱ _
    (fun ω ↦ actualContentMatrix_continuous d hd (s ω) (hc ω) (hphys ω) kind horizon)
    (actualContentMatrix_adapted d hd ℱ s ha hphys kind horizon) F

end
end MindFormal.ReceiptTiming
