import MindFormal.Example.A617Market.ActiveTrade

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.ActiveTrade
noncomputable section
open Set MeasureTheory ReceiptTiming Acquired A595Trade
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- MN1/M3's finite held-primary comparison: the acquired scalar bank is
2, the retained alternative is 1, and use delivers 1/25. The extra value
kind is padded by zero. This reference is a trajectory, not a native mean. -/
def scalarValues (t : ℝ) (d : Fin 2) : ℝ :=
  if d=0 then 1/10+19/10*Real.exp (-(4/25)*t) else 0

def scalarReference (t : ℝ) : MindState Content 2 Unit Unit :=
  ReceiptTiming.heldState scalarValues t

theorem scalar_III (t : ℝ) :
    HasDerivAt (fun s ↦ scalarValues s 0)
      ((2/5)*((1/25)-(2/5)*scalarValues t 0)) t := by
  convert acquiredReferenceValues_derivative t 0 using 1 <;>
    norm_num [scalarValues,acquiredReferenceValues,mainRate,comparisonSource]
  ring

theorem reference_padding {arm : Arm} (R : Acquired.HeldReference arm) {t : ℝ} (ht : 0≤t) :
    ‖ReceiptTiming.heldState R.v t-scalarReference t‖≤1/40 := by
  have he := (Real.exp_pos (-(8/25:ℝ)*t)).le
  have he1 : Real.exp (-(8/25:ℝ)*t)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  simp only [neg_mul] at he he1
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/40)).mpr
  intro c
  rw [Real.norm_eq_abs,R.formula]
  rcases c with ij | (i | (⟨i,d,s⟩ | il))
  · simp [ReceiptTiming.heldState,scalarReference,referenceState]
  · simp [ReceiptTiming.heldState,scalarReference,referenceState]
  · cases s
    fin_cases i <;> fin_cases d <;> first
    | solve | simp [ReceiptTiming.heldState,scalarReference,referenceState,
        acquiredReferenceValues,scalarValues,a,b]
    | have hb : |1-Real.exp (-(8/25*t))|≤1 := by
        apply abs_le.mpr
        constructor <;> linarith
      simpa [ReceiptTiming.heldState,scalarReference,referenceState,
        acquiredReferenceValues,scalarValues,a,b,abs_mul,neg_mul] using
          mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤1/40)
  · simp [ReceiptTiming.heldState,scalarReference,referenceState]

theorem scalar_strict_comparison :
    (1/10:ℝ)<Acquired.nativeO (scalarReference 10) b-Acquired.nativeO (scalarReference 10) a := by
  have ha := acquired_reference_bounds.2
  have he := (Real.exp_pos (-(16/5:ℝ))).le
  have he1 : Real.exp (-(16/5:ℝ))≤1 := Real.exp_le_one_iff.mpr (by norm_num)
  norm_num [scalarReference,Acquired.nativeO,ReceiptTiming.heldState,referenceState,
    scalarValues,mindActivity,mindValue,a,b]
  unfold acquiredReferenceApproval at ha
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]

theorem state_identifies {F : Acquired.ReceiptFamily} {G : EquationGround Ω (Fin 2 × Source)}
    {hG : CompletedEquationGround G} {ω : Ω}
    (T : ∀ i : Fin 2,Acquired.NativeArmTube F .steady (personGround G i) hG ω)
    (i : Fin 2) (t : HorizonTime F.A.P.H) :
    ((market F G hG ω).path i t).val=
      ((F.E .steady (personGround G i) hG).supportHistory ω).state t := by
  rw [← congrFun (identifies T).2 i]
  change (F.D .steady (personGround G i) hG ω).response
    (F.D .steady (personGround G i) hG ω).coupledHistory t=_
  symm
  exact Acquired.actualFinite_state F.A.P .steady F.ε_pos F.γ_pos (personGround G i) hG ω t

/-- These conclusions all concern the new bilateral institution. Its
constructor contains primitive worlds/drivers, not this success predicate. -/
structure Outcome (F : Acquired.ReceiptFamily) (G : EquationGround Ω (Fin 2 × Source))
    (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  tube : ∀ i : Fin 2,Acquired.NativeArmTube F .steady (personGround G i) hG ω
  paths : ∀ i t,((market F G hG ω).path i t).val=
    ((F.E .steady (personGround G i) hG).supportHistory ω).state t
  blank : ∀ i,((F.E .steady (personGround G i) hG).supportHistory ω).state 0=0
  nearScalar : ∀ i t,t ∈ Icc 0 (10:ℝ) →
    ‖((F.E .steady (personGround G i) hG).supportHistory ω).state (F.A.P.S+t)-
      scalarReference t‖<13/500
  nativeMargin : ∀ i,(13/100:ℝ)<
    Acquired.nativeO (((F.E .steady (personGround G i) hG).supportHistory ω).state (F.A.P.S+10)) b-
      Acquired.nativeO (((F.E .steady (personGround G i) hG).supportHistory ω).state (F.A.P.S+10)) a
  acts : ∀ i,((market F G hG ω).history (i,false)).val.val (F.A.P.index+1)=
    (F.A.P.S+10,Sum.inl b)
  focus : ∀ i,
    (∃ k t,t ∈ Icc (2:ℝ) 3 ∧
      ((market F G hG ω).history (i,true)).val.val k=(t,Sum.inl b)) ∧
    (∃ k t,t ∈ Icc (F.A.P.Hb+F.A.P.Hw+2) (F.A.P.Hb+F.A.P.Hw+3) ∧
      ((market F G hG ω).history (i,true)).val.val k=(t,Sum.inl a))
  trade : ∀ t,F.A.P.S+10<t →
    let h := fun i ↦ actionPast t ((market F G hG ω).history (i,false)).val
    (offer F.A.P).Legal h initial ∧
      ((offer F.A.P).settle h initial).holders={1} ∧
      ((offer F.A.P).settle h initial).cash 0=2 ∧
      ((offer F.A.P).settle h initial).cash 1=0
  returns : ∀ t,F.A.P.S+10<t → t<F.A.P.S+10+1/2 → ∀ i : Fin 2,
    read F.A.P F.ε F.γ (t,fun j ↦ actionPast t ((market F G hG ω).history (j,false)).val) i b=
      1+F.ε^2 ∧
    read F.A.P F.ε F.γ (t,fun j ↦ actionPast t ((market F G hG ω).history (j,false)).val) i 2=
      F.ε/4

theorem outcome {F : Acquired.ReceiptFamily} {G : EquationGround Ω (Fin 2 × Source)}
    {hG : CompletedEquationGround G} {ω : Ω}
    (T : ∀ i : Fin 2,Acquired.NativeArmTube F .steady (personGround G i) hG ω) :
    Outcome F G hG ω := by
  have hh := (identifies T).1
  refine ⟨T,state_identifies T,?_,?_,fun i ↦ (T i).cyclic_gain.2,?_,?_,?_,?_⟩
  · intro i
    exact Acquired.experiment_blank F.A.P .steady F.ε_pos F.γ_pos (personGround G i) hG ω
  · intro i t ht
    have hn := norm_add_le
      (((F.E .steady (personGround G i) hG).supportHistory ω).state (F.A.P.S+t)-
        ReceiptTiming.heldState (F.reference .steady).v t)
      (ReceiptTiming.heldState (F.reference .steady).v t-scalarReference t)
    rw [sub_add_sub_cancel] at hn
    have hs := reference_padding (F.reference .steady) ht.1
    have hm := (T i).main t ht
    linarith
  · intro i
    rw [← congrFun hh (i,false)]
    exact (T i).endpoint_event
  · intro i
    obtain ⟨⟨k,t,ht,he⟩,⟨j,s,hs,hf⟩⟩ := (T i).preparation_focus
    constructor
    · refine ⟨k,t,ht,?_⟩
      rw [← congrFun hh (i,true)]
      exact ((F.E .steady (personGround G i) hG).support_record_event_iff
        ⟨F.A.P.H,F.A.P.horizon_positive.le⟩ true k ω t b).mpr he
    · refine ⟨j,s,hs,?_⟩
      rw [← congrFun hh (i,true)]
      exact ((F.E .steady (personGround G i) hG).support_record_event_iff
        ⟨F.A.P.H,F.A.P.horizon_positive.le⟩ true j ω s a).mpr hf
  · intro t ht
    have hl := legal_on_market T ht
    refine ⟨hl,?_,?_,?_⟩ <;>
      simp only [Ticket.settle,dite_true,hl] <;>
      norm_num [offer,initial,transfer,cashTransfer]
  · intro t ht ht' i
    have hnot : ¬(F.A.P.S+10<t ∧ t<F.A.P.S+10+1/2 ∧
        ¬(offer F.A.P).Legal
          (fun j ↦ actionPast t ((market F G hG ω).history (j,false)).val) initial) :=
      fun h ↦ h.2.2 (legal_on_market T ht)
    rw [read,ite_eq_right hnot]
    dsimp only
    rw [← congrFun hh (i,false)]
    have hr := (T i).endpoint_received ht ht'
    simpa only [Acquired.inputPast,max_eq_left (by linarith [F.A.P.S_positive] : 0≤t)] using hr.2

theorem exists_outcome {ζ : ℝ} (hζ : 0<ζ) (hζ1 : ζ<1)
    (G : EquationGround Ω (Fin 2 × Source)) (hG : CompletedEquationGround G) :
    ∃ F : Acquired.ReceiptFamily,
      gain F.ε 0<gain F.ε (fun _ _ ↦ 1) ∧
      (∀ u v,drive F.ε u 0 v<drive F.ε u 1 v) ∧
      ∃ good : Set Ω,MeasurableSet good ∧ 1-ζ≤G.μ.real good ∧
        ∀ ω ∈ good,Outcome F G hG ω := by
  obtain ⟨F,good,hm,hp,hT⟩ := exists_active_market hζ hζ1 G hG
  exact ⟨F,gain_nonconstant F.ε_pos,fun u v ↦ drive_attended F.ε_pos u v,
    good,hm,hp,fun ω hω ↦ outcome (hT ω hω).1⟩

end
end MindFormal.A617Market.ActiveTrade
