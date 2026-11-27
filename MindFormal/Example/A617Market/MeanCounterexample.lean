import MindFormal.Example.A617Market.Prepared.Actual
import MindFormal.Run.A617Market.Marks
import MindFormal.Run.GroupsWorld.FiniteAdmission

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Market.MeanCounterexample
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade ReceiptTiming
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def offer (high : Bool) : Ticket (fun _ : Fin 2 ↦ 4) where
  seller := 0
  buyer := 1
  price := if high then 1 else 0
  represented := true
  entry := 0
  quoteDeadline := 0
  assentEntry := 0
  deadline := 0
  nativeQuote := false
  quoter := 0
  quoteIndex := 0
  quoteLabel := a
  sellerIndex := 0
  sellerLabel := a
  buyerIndex := 0
  buyerLabel := a

def initialLedger : Ledger 2 := ⟨{0},by decide,fun _ ↦ 1⟩

/-- A completed transfer returns its actual possession cue and consumption
packet. Nominal cash is ledger data; it is not silently primary utility. -/
def delivery (ε : ℝ) (s : Ledger 2) (_p : Fin 2) (i : Content) : ℝ :=
  if i=2 then if 1∈s.holders then ε else 0
  else if i=3 then ε/100 else if i=a then 1 else 0

theorem delivery_nonnegative {ε : ℝ} (hε : 0 < ε) (s : Ledger 2) : 0≤delivery ε s := by
  intro p i
  unfold delivery
  split_ifs <;> positivity

theorem delivery_sensed (ε : ℝ) (s : Ledger 2) (p : Fin 2) (i : Content)
    (hi : i∉(Prepared.mind ε).sensed) : delivery ε s p i=0 := by
  have : (Prepared.mind ε).sensed=Finset.univ := rfl
  simp only [this,Finset.mem_univ,not_true_eq_false] at hi

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : Source → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)
  {ε : ℝ} (hε : 0 < ε)

def market (high : Bool) : PrimitiveGroup μ ℱ (Fin 2) (fun _ ↦ 4) (fun _ ↦ 2)
    (fun _ ↦ Unit) (fun _ ↦ Unit) Source :=
  tradeGroup (fun _ ↦ Prepared.mind ε)
    (fun _ ↦ hsAdmissionOfConstant (Prepared.admission hε) (Prepared.constantNoise ε))
    (fun _ _ ↦ Prepared.initial.val) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ .of_forall fun _ ↦ Prepared.initial.property)
    (fun _ _ _ ↦ 0) (fun _ ↦ measurable_const)
    (fun _ _ _ ↦ 0) (fun _ ↦ measurable_const)
    [offer high] initialLedger (delivery ε) (delivery_nonnegative hε) (delivery_sensed ε)

omit [ℱ.IsRightContinuous] in
theorem native_first (high : Bool)
    (r : PrimitiveGroup.NativeContinuation (market (μ:=μ) (ℱ:=ℱ) hε high) hB)
    (L : r.Regulator) (ω : Ω)
    (hz : ∀ p,r.path p 0 ω=Prepared.initial.val) (p : Fin 2) :
    (L.observed.records 1 ω p false).val.val 0=(0,Sum.inl a) := by
  let R := L.observed
  have hr : R.nativeRelease 1 ω p false 0=0 := by
    rw [ObservedContinuation.nativeRelease,(R.nativeSchedule 1 ω p false).initial_release]
    change max (0:ℝ) 0=0
    norm_num
  have hs : (retractPath (processPath (R.continuous p) 1 ω)).IccExtend
      (by norm_num : (0:ℝ)≤1) 0=Prepared.initial := by
    let t : HorizonTime (1:ℝ) := ⟨0,by constructor <;> norm_num⟩
    change (retractPath (processPath (R.continuous p) 1 ω)).IccExtend _ (t:ℝ)=_
    rw [show (retractPath (processPath (R.continuous p) 1 ω)).IccExtend _ (t:ℝ)=
      (retractPath (processPath (R.continuous p) 1 ω)) t from by simp [ContinuousMap.IccExtend, t]]
    change physicalRetract (R.path p (Real.toNNReal (0:ℝ)) ω)=Prepared.initial
    rw [Real.toNNReal_zero]
    change physicalRetract (r.path p 0 ω)=Prepared.initial
    rw [hz p]
    apply Subtype.ext
    exact physicalRetract_of_physical Prepared.initial.property
  have hg (i : Content) : R.nativeGuard 1 ω p false 0 i=
      if i<2 then Acquired.nativeO Prepared.initial.val i-1/2 else -1 := by
    change (Prepared.mind ε).reads.guards false
      ((retractPath (processPath (R.continuous p) 1 ω)).IccExtend _ 0) i=_
    rw [hs,Prepared.action_guard]
  have hv (i : Content) : R.nativeScore 1 ω p false 0 i=
      Acquired.nativeO Prepared.initial.val i := by
    change (Prepared.mind ε).reads.scores false
      ((retractPath (processPath (R.continuous p) 1 ω)).IccExtend _ 0) i=_
    rw [hs,Prepared.action_score]
  have he := qualified_release_priority (R.nativeSearch 1 ω p false 0) (by rw [hr]; norm_num) a
    (by rw [hr,hg]; norm_num [a,Acquired.nativeO,Prepared.initial,ReceiptTiming.heldState,
      referenceState,mindActivity,mindValue,mainStart,b])
    (by
      intro j hj
      rw [hr,hg] at hj
      rw [hr,hv,hv]
      fin_cases j <;> (simp_all [a,b,Acquired.nativeO,Prepared.initial,ReceiptTiming.heldState,
        referenceState,mindActivity,mindValue,mainStart] <;> norm_num at *))
    (by
      intro j hj heq
      rw [hr,hg] at hj
      rw [hr,hv,hv] at heq
      fin_cases j <;> (simp_all [a,b,Acquired.nativeO,Prepared.initial,ReceiptTiming.heldState,
        referenceState,mindActivity,mindValue,mainStart] <;> norm_num at *))
  rw [ObservedContinuation.native_record_slot,show
    (R.nativeSearch 1 ω p false 0).event=some (0,a) from by simpa only [hr] using he]

omit [ℱ.IsRightContinuous] in
theorem native_legal (high : Bool)
    (r : PrimitiveGroup.NativeContinuation (market (μ:=μ) (ℱ:=ℱ) hε high) hB)
    (L : r.Regulator) (ω : Ω) (hz : ∀ p,r.path p 0 ω=Prepared.initial.val) :
    (offer high).Legal (nativeHistories L.observed 1 ω) initialLedger := by
  have hf p := native_first hB hε high r L ω hz p
  have hm p : FirstMark (nativeHistories L.observed 1 ω) p 0 a 0 0 := by
    refine ⟨?_,?_,?_,?_⟩
    · simp only [nativeHistories,hf]; norm_num
    · simp only [nativeHistories,hf]; norm_num
    · simp only [nativeHistories,hf]
    · intro j hj
      omega
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · cases high <;> norm_num [offer]
  · norm_num [offer,initialLedger]
  · norm_num [offer,initialLedger]
  · cases high <;> norm_num [offer,initialLedger]
  · exact ⟨by simp [offer],by simp [offer],hm 0,hm 1⟩

structure Run (high : Bool) where
  native : PrimitiveGroup.NativeContinuation (market (μ:=μ) (ℱ:=ℱ) hε high) hB
  regulator : native.Regulator

def Run.mark {high : Bool} (R : Run hB hε high) (ω : Ω) : Option (Fin 2) :=
  priceMark (offer high) (if high then 1 else 0) initialLedger
    (nativeHistories R.regulator.observed 1 ω)

theorem exists_pair (hnull : ∀ U : Set Ω,μ U=0 → MeasurableSet[ℱ 0] U) :
    ∃ (low : Run hB hε false) (high : Run hB hε true),
      (∀ᵐ ω ∂μ,∀ p,low.native.path p 0 ω=high.native.path p 0 ω) ∧
      (∀ᵐ ω ∂μ,Run.mark hB hε low ω=some 0 ∧ Run.mark hB hε high ω=some 1) := by
  obtain ⟨r0,⟨L0⟩⟩ := tradeGroup_native_exists hB hnull (market (μ:=μ) (ℱ:=ℱ) hε false)
  obtain ⟨r1,⟨L1⟩⟩ := tradeGroup_native_exists hB hnull (market (μ:=μ) (ℱ:=ℱ) hε true)
  refine ⟨⟨r0,L0⟩,⟨r1,L1⟩,?_,?_⟩
  · filter_upwards [r0.initial,r1.initial] with ω h0 h1 p
    exact (h0 p).trans (h1 p).symm
  · filter_upwards [r0.initial,r1.initial] with ω h0 h1
    constructor
    · apply (priceMark_some_iff _ _ _ _ _).mpr
      exact ⟨native_legal hB hε false r0 L0 ω h0,rfl⟩
    · apply (priceMark_some_iff _ _ _ _ _).mpr
      exact ⟨native_legal hB hε true r1 L1 ω h1,rfl⟩

end
end MindFormal.A617Market.MeanCounterexample
