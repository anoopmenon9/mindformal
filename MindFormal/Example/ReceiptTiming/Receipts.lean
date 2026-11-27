import MindFormal.Example.ReceiptTiming.NativeFocus

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

def ReceiptFamily.endpointApproval (F : ReceiptFamily) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) (arm : Arm) : ℝ :=
  approval (((F.E arm G hG).supportHistory ω).state (F.A.P.S+10))

def ReceiptFamily.receiptIntervals (F : ReceiptFamily) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) : Prop :=
  let Fs := F.endpointApproval G hG ω .steady
  let Fg := F.endpointApproval G hG ω .lateGood
  let Fb := F.endpointApproval G hG ω .lateBad
  13116/100000 < Fs ∧ Fs < 13918/100000 ∧
    35859/100000 < Fg ∧ Fg < 36660/100000 ∧
    -9627/100000 < Fb ∧ Fb < -8826/100000 ∧
    219/1000 < Fg-Fs ∧ 219/1000 < Fs-Fb ∧ 446/1000 < Fg-Fb

theorem receipt_intervals {F : ReceiptFamily} (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω)
    (h : ∀ arm,NativeArmTube F arm G hG ω) : F.receiptIntervals G hG ω := by
  exact native_intervals
    (by simpa [ReceiptFamily.endpointApproval] using (h .steady).approval_bound)
    (by simpa [ReceiptFamily.endpointApproval] using (h .lateGood).approval_bound)
    (by simpa [ReceiptFamily.endpointApproval,sub_eq_add_neg] using (h .lateBad).approval_bound)

theorem NativeArmTube.preparation_return {F : ReceiptFamily} {arm : Arm}
    {G : EquationGround Ω Source} {hG : CompletedEquationGround G} {ω : Ω}
    (T : NativeArmTube F arm G hG ω) {k : ℕ} (hk : k < F.A.P.index) :
    ∃ i,((F.D arm G hG ω).coupledHistory false).val.val k=((10:ℝ)*k,Sum.inl i) ∧
      ∀ t : ℝ,(10:ℝ)*k < t → t < (10:ℝ)*k+1/2 →
        preparationPacket F.ε F.A.P.S
          (inputPast ((F.D arm G hG ω).coupledHistory false).val t) i=F.ε^2 ∧
        0 < F.ε^2 := by
  obtain ⟨i,he⟩ := (T.grid k hk.le).2
  have he' := ((F.E arm G hG).support_record_event_iff
    ⟨F.A.P.H,F.A.P.horizon_positive.le⟩ false k ω (10*k) i).mpr he
  refine ⟨i,he',?_⟩
  intro t ht ht'
  have hr : 0 ≤ (10:ℝ)*k := by positivity
  have hrS : (10:ℝ)*k < F.A.P.S := by
    rw [← F.A.P.index_time]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hk) (by norm_num)
  let h := ((F.D arm G hG ω).coupledHistory false).val
  have hrec : h.val k=((10:ℝ)*k,Sum.inl i) := he'
  have ht0 : 0 ≤ t := hr.trans ht.le
  have hslot : (inputPast h t).2.val k=((10:ℝ)*k,Sum.inl i) := by
    simp only [inputPast,max_eq_left ht0,actionPast,hrec,ht,ite_true]
  refine ⟨?_,sq_pos_of_pos F.ε_pos⟩
  simpa only [inputPast,max_eq_left ht0] using
    (preparationPacket_from_act F.ε_pos (inputPast h t).2 i k hslot hr hrS ht ht').1

/-- Every preparation act is an eligible secondary label, and its actual
causal input contains the positive epsilon-squared packet at that label. -/
theorem NativeArmTube.preparation_input {F : ReceiptFamily} {arm : Arm}
    {G : EquationGround Ω Source} {hG : CompletedEquationGround G} {ω : Ω}
    (T : NativeArmTube F arm G hG ω) {k : ℕ} (hk : k < F.A.P.index) :
    ∃ i,i<2 ∧
      ((F.D arm G hG ω).coupledHistory false).val.val k=((10:ℝ)*k,Sum.inl i) ∧
      ∀ t : ℝ,(10:ℝ)*k < t → t < (10:ℝ)*k+1/2 →
        F.ε^2 ≤ (F.D arm G hG ω).world.input
          ((F.D arm G hG ω).coupledHistory false).val t i := by
  obtain ⟨i,he,hp⟩ := T.preparation_return hk
  let D := (F.E arm G hG).supportHistory ω
  have hevent := ((F.E arm G hG).support_record_event_iff
    ⟨F.A.P.H,F.A.P.horizon_positive.le⟩ false k ω (10*k) i).mp he
  have hqual := ((D.native F.A.P.H false).search k).attained _ _ hevent |>.2.2
  change 0 ≤ (mind F.ε).reads.guards false (D.realPath (10*k)) i at hqual
  rw [action_guard] at hqual
  have hi : i<2 := by
    by_contra hn
    rw [ite_eq_right hn] at hqual
    linarith
  refine ⟨i,hi,he,?_⟩
  intro t ht ht'
  have ht0 : 0 ≤ t := (by positivity : (0:ℝ) ≤ 10*k).trans ht.le
  have hrS : (10:ℝ)*k < F.A.P.S := by
    rw [← F.A.P.index_time]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hk) (by norm_num)
  let p := inputPast ((F.D arm G hG ω).coupledHistory false).val t
  have hn : ¬endpointReturn F.A.P i p := by
    rintro ⟨hh,_,_⟩
    change F.A.P.S+10 < max t 0 at hh
    rw [max_eq_left ht0] at hh
    linarith
  have hi2 : i≠2 := by intro he; subst i; norm_num at hi
  have hi3 : i≠3 := by intro he; subst i; norm_num at hi
  have hw := good_world_input F.A.P arm F.ε_pos F.γ_pos G hG ω T.good
    ⟨F.A.P.H,F.A.P.horizon_positive.le⟩
    ((F.D arm G hG ω).coupledHistory false).val t
  change (F.D arm G hG ω).world.input
    ((F.D arm G hG ω).coupledHistory false).val t=receivedInput F.A.P arm F.ε F.γ p at hw
  rw [hw]
  have hpacket : preparationPacket F.ε F.A.P.S p i=F.ε^2 := (hp t ht ht').1
  simp only [receivedInput,ite_eq_right hi2,ite_eq_right hi3,hpacket,ite_eq_right hn,add_zero]
  linarith [(receiptCue_bounds F.A.P p i).1]

/-- Complete population receipt certificate: actual blank native paths,
one original-noise event through returned inputs, identical acquired history,
both focus plateaux, all three endpoint acts and strict numerical receipts. -/
theorem population_receipts {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ F : ReceiptFamily,
      56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ ζ ∧
      ∃ good : Set Ω,MeasurableSet good ∧ 1-ζ ≤ G.μ.real good ∧
        1-56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ G.μ.real good ∧
        ∀ ω ∈ good,∀ p : Fin N,
          (∀ arm,NativeArmTube F arm (personGround G p) hG ω) ∧
          F.receiptIntervals (personGround G p) hG ω ∧
          (∀ arm arm',
            let H : ℝ≥0 := ⟨F.A.P.S,F.A.P.S_positive.le⟩
            (((F.E arm (personGround G p) hG).supportHistory ω).toFinite H).coupledHistory=
              (((F.E arm' (personGround G p) hG).supportHistory ω).toFinite H).coupledHistory ∧
            ∀ t ∈ Icc 0 F.A.P.S,
              ((F.E arm (personGround G p) hG).supportHistory ω).state t=
                ((F.E arm' (personGround G p) hG).supportHistory ω).state t) ∧
          (∀ arm,
            ((F.D arm (personGround G p) hG ω).coupledHistory false).val.val (F.A.P.index+1)=
              (F.A.P.S+10,Sum.inl a)) := by
  obtain ⟨F,hprice,good,hm,hp,hζmass,h⟩ := joint_acquired_tube hN hζ hζ1 G hG
  refine ⟨F,hprice,good,hm,hζmass,hp,?_⟩
  intro ω hω p
  exact ⟨h ω hω p,receipt_intervals _ _ _ (h ω hω p),
    fun arm arm' ↦ (h ω hω p arm).common_preparation (h ω hω p arm'),
    fun arm ↦ (h ω hω p arm).endpoint_event⟩

end
end MindFormal.ReceiptTiming
