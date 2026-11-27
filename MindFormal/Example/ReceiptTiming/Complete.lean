import MindFormal.Example.ReceiptTiming.Receipts

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- All conclusions refer to the admitted blank-start native experiments.
The certificate is proved from one original-noise population event. -/
structure NativeReceiptCertificate (F : ReceiptFamily) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  admitted : InstanceAdmission (mind F.ε)
  blank : ∀ arm,((F.E arm G hG).supportHistory ω).state 0=0
  first : ∀ arm,((F.D arm G hG ω).coupledHistory false).val.val 0=(0,Sum.inl b)
  tubes : ∀ arm,NativeArmTube F arm G hG ω
  intervals : F.receiptIntervals G hG ω
  signs : 0 < F.endpointApproval G hG ω .steady ∧
    0 < F.endpointApproval G hG ω .lateGood ∧ F.endpointApproval G hG ω .lateBad < 0
  common : ∀ arm arm',
    let H : ℝ≥0 := ⟨F.A.P.S,F.A.P.S_positive.le⟩
    (((F.E arm G hG).supportHistory ω).toFinite H).coupledHistory=
      (((F.E arm' G hG).supportHistory ω).toFinite H).coupledHistory ∧
    ∀ t ∈ Icc 0 F.A.P.S,((F.E arm G hG).supportHistory ω).state t=
      ((F.E arm' G hG).supportHistory ω).state t
  focus : ∀ arm,
    (∃ k t,t ∈ Icc (2:ℝ) 3 ∧
      ((((F.E arm G hG).supportHistory ω).native F.A.P.H true).search k).event=some (t,b)) ∧
    (∃ k t,t ∈ Icc (F.A.P.Hb+F.A.P.Hw+2) (F.A.P.Hb+F.A.P.Hw+3) ∧
      ((((F.E arm G hG).supportHistory ω).native F.A.P.H true).search k).event=some (t,a))
  preparationPackets : ∀ arm k,k < F.A.P.index →
    ∃ i,((F.D arm G hG ω).coupledHistory false).val.val k=((10:ℝ)*k,Sum.inl i) ∧
      ∀ t : ℝ,(10:ℝ)*k < t → t < (10:ℝ)*k+1/2 →
        preparationPacket F.ε F.A.P.S
          (inputPast ((F.D arm G hG ω).coupledHistory false).val t) i=F.ε^2 ∧ 0 < F.ε^2
  preparationInputs : ∀ arm k,k < F.A.P.index →
    ∃ i,i<2 ∧ ((F.D arm G hG ω).coupledHistory false).val.val k=((10:ℝ)*k,Sum.inl i) ∧
      ∀ t : ℝ,(10:ℝ)*k < t → t < (10:ℝ)*k+1/2 →
        F.ε^2 ≤ (F.D arm G hG ω).world.input
          ((F.D arm G hG ω).coupledHistory false).val t i
  actualInput : ∀ arm t,
    (F.D arm G hG ω).world.input ((F.D arm G hG ω).coupledHistory false).val t=
      factoredInput F.ε
        (streamK F.A.P arm F.γ
          (inputPast ((F.D arm G hG ω).coupledHistory false).val t))
        (streamU F.A.P F.ε
          (inputPast ((F.D arm G hG ω).coupledHistory false).val t))
  mainStream : ∀ arm t,t ∈ Ioo 0 (10:ℝ) →
    streamK F.A.P arm F.γ
      (inputPast ((F.D arm G hG ω).coupledHistory false).val (F.A.P.S+t))=mainDelivery arm t
  noIntermediate : ∀ arm k t i,
    ((((F.E arm G hG).supportHistory ω).native F.A.P.H false).search k).event=some (t,i) →
    t ≤ F.A.P.S ∨ F.A.P.S+10 ≤ t
  endpoints : ∀ arm,((F.D arm G hG ω).coupledHistory false).val.val (F.A.P.index+1)=
    (F.A.P.S+10,Sum.inl a)
  endpointPackets : ∀ arm t,F.A.P.S+10 < t → t < F.A.P.S+10+1/2 →
    t < F.A.P.H ∧
      endpointReturn F.A.P a (inputPast ((F.D arm G hG ω).coupledHistory false).val t) ∧
      receivedInput F.A.P arm F.ε F.γ
        (inputPast ((F.D arm G hG ω).coupledHistory false).val t) a=F.ε^2 ∧ 0 < F.ε^2

theorem native_receipt_certificate {F : ReceiptFamily} (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) (h : ∀ arm,NativeArmTube F arm G hG ω) :
    NativeReceiptCertificate F G hG ω := by
  have hi := receipt_intervals G hG ω h
  have hs : 0 < F.endpointApproval G hG ω .steady ∧
      0 < F.endpointApproval G hG ω .lateGood ∧ F.endpointApproval G hG ω .lateBad < 0 := by
    rcases hi with ⟨hs,_,hg,_,_,hb,_⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨admission F.ε_pos,?_,?_,h,hi,hs,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro arm
    exact experiment_blank F.A.P arm F.ε_pos F.γ_pos G hG ω
  · intro arm
    exact actual_first_slot F.A.P arm F.ε_pos F.γ_pos G hG ω
  · intro arm arm'
    exact (h arm).common_preparation (h arm')
  · intro arm
    exact (h arm).preparation_focus
  · intro arm k hk
    exact (h arm).preparation_return hk
  · intro arm k hk
    exact (h arm).preparation_input hk
  · intro arm t
    exact actual_input_factored F.A.P arm F.ε_pos F.γ_pos G hG ω (h arm).good t
  · intro arm t ht
    exact (main_stream_match F.A.P arm F.ε F.γ
      ((F.D arm G hG ω).coupledHistory false).val (h arm).opens_main ht).1
  · intro arm k t i he
    exact (h arm).no_intermediate_output he
  · intro arm
    exact (h arm).endpoint_event
  · intro arm t ht ht'
    exact (h arm).endpoint_packet ht ht'

/-- W0's complete acquired numerical conclusion, for every finite population.
All three arms and all persons use one event; no independence is required. -/
def PopulationReceipts (N : ℕ) (ζ : ℝ)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) : Prop :=
  ∃ F : ReceiptFamily,
    56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ ζ ∧
    ∃ good : Set Ω,MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
      1-56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ G.μ.real good ∧
      ∀ ω ∈ good,∀ p : Fin N,NativeReceiptCertificate F (personGround G p) hG ω

theorem complete_population_receipts {N : ℕ} (hN : 2 ≤ N)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    PopulationReceipts N ζ G hG := by
  obtain ⟨F,hprice,good,hm,hp,hζmass,h⟩ := joint_acquired_tube hN hζ hζ1 G hG
  exact ⟨F,hprice,good,hm,hζmass,hp,fun ω hω p ↦
    native_receipt_certificate _ _ _ (h ω hω p)⟩

end
end MindFormal.ReceiptTiming
