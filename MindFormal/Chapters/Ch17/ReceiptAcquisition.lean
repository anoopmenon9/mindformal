import MindFormal.Chapters.Ch15.NativeTube
import MindFormal.Chapters.Ch08
import MindFormal.Chapters.Ch08.ValueTransfer
import MindFormal.Chapters.Ch17.ReplayCredit
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ReceiptCue
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal
open ItoFiltration Transactions
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- G10 is a scalar reading of the existing held-presence comparison,
retaining every entering value and every represented companion. -/
def acquiredBank (I : EquationInstance N n T Λ J)
    (C : (a : T) → ValueComparison I a) (F : Fin N → ℝ) (K : Fin n → ℝ)
    (H : ℝ) (i : Fin N) (b : Fin n) (a : T) : ℝ :=
  mindValue ((C a).path 0) i b a + F i/(∑ j, F j^2)*
    (I.τ a*K b-(C a).forecast F b 0)*
      (1-Real.exp (-(I.η b*(∑ j, F j^2)/I.τ a)*H))

omit [Fintype T] [Fintype J] in
/-- Starting from zero, a positive own delivered component and positive
receipt presence produce a strictly positive component of the G10 bank. -/
theorem zero_bank_positive (I : EquationInstance N n T Λ J)
    (C : (a : T) → ValueComparison I a) (F : Fin N → ℝ) (K : Fin n → ℝ)
    (H : ℝ) (o : Fin N) (b : Fin n) (a : T)
    (hH : 0 < H) (hF : 0 < F o) (hK : 0 < K b)
    (hη : 0 < I.η b) (hτ : 0 < I.τ a)
    (zero : ∀ j, mindValue ((C a).path 0) j b a = 0) :
    0 < acquiredBank I C F K H o b a := by
  have hS : 0 < ∑ j, F j^2 :=
    (lt_of_lt_of_le (sq_pos_of_pos hF)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (F j)) (Finset.mem_univ o)))
  have hforecast : (C a).forecast F b 0 = 0 := by
    simp [ValueComparison.forecast,zero]
  have hrate : 0 < I.η b*(∑ j, F j^2)/I.τ a := div_pos (mul_pos hη hS) hτ
  have he : Real.exp (-(I.η b*(∑ j, F j^2)/I.τ a)*H) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  unfold acquiredBank
  rw [zero o,hforecast,sub_zero,zero_add]
  exact mul_pos (mul_pos (div_pos hF hS) (mul_pos hτ hK)) (sub_pos.mpr he)

set_option maxHeartbeats 2000000 in
-- The complete reflected reference and original tube need additional reduction steps.
/-- The explicit comparison acquisition is enclosed from its beginning on
an original experiment at its own state-dependent noise. Every writer, pulse,
return, entering error and stopped difference bracket is charged by the same
complete native tube. A positive signed acquired bank is a conclusion. -/
theorem acquired_receipt (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon)
    (y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ))
    (hadapt : StronglyAdapted E.ground.filtration (fun t z ↦ y z t))
    (g : Ω → ℝ → MindState (Fin N) n T Λ)
    (hg : ∀ z, IntervalIntegrable (g z) volume 0 H)
    (v defect : Ω → C(HorizonTime H, MindState (Fin N) n T Λ))
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (clearance : ℝ≥0) (b Q : CoordinateIndex (Fin N) n T Λ → ℝ)
    {L entering mode comparison epsilon : ℝ}
    (hL : 0 ≤ L) (he : 0 ≤ entering) (hm : 0 ≤ mode) (hc : 0 ≤ comparison)
    (hQ : ∀ c, 0 ≤ Q c) (hb : ∀ c, 0 ≤ b c)
    (hpos : ∀ c, Q c ≠ 0 → 0 < b c)
    (cap : Set Ω) (hcapm : MeasurableSet cap)
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ c, comparisonBracket E (coordinateRead c) (f c)
      (comparisonExit E y clearance) H z ≤ ENNReal.ofReal (Q c))
    (href : ∀ z ∈ cap, reflectedForcing H.coe_nonneg mindFloor (g z) (hg z)
      (y z 0) (v z) = referenceRestriction H (y z))
    (hrefdriver : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ c,
      v z t c = (haveI := E.ground.probability;
        itoVecCont E.ground.brownian E.horizon (f c) ⟨t, t.property.1⟩ z) + defect z t c)
    (hdefect : ∀ z ∈ cap, ∀ t, ‖defect z t‖ ≤ comparison)
    (hstart : ∀ z ∈ cap, ‖(E.supportHistory z).start.val - y z 0‖ ≤ entering)
    (hmodes : ∀ z ∈ cap, IntervalIntegrable (fun s ↦
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) volume 0 H)
    (hmode : ∀ z ∈ cap, ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ),
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) ≤ mode)
    (hlip : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → ‖x - referenceRestriction H (y z) t‖ ≤ clearance →
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput t)
        (((E.supportHistory z).toFinite H).coupledMode t) x -
        assembledDrift (E.supportHistory z).data
          (((E.supportHistory z).toFinite H).coupledInput t)
          (((E.supportHistory z).toFinite H).coupledMode t)
          (referenceRestriction H (y z) t)‖ ≤ L * ‖x - referenceRestriction H (y z) t‖)
    (hclose : transactionError H L entering ‖b‖ mode comparison < clearance)
    (C : (a : T) → ValueComparison E.mind a)
    (identity_response : ∀ z, E.mind.response z = z)
    (F : Fin N → ℝ) (K : Fin n → ℝ) (ell : T → Fin n → ℝ)
    (o : Fin N) (nonprimary : o ∉ E.mind.primary)
    (held : ∀ a, ∀ t ∈ Icc 0 (H : ℝ), ∀ j,
      E.mind.presence (mindTrace ((C a).path t) j) = F j)
    (held_rate : ∀ a, ∀ t ∈ Icc 0 (H : ℝ), ∀ j,
      assembledPresenceRate E.mind.drift ((C a).path t) j = 0)
    (pattern : ∑ j, F j^2 ≠ 0)
    (delivery : ∀ a, ∀ t ∈ Icc 0 (H : ℝ), ∀ b,
      E.mind.drift.reward ((C a).input t) b = K b)
    (reference : ∀ z ∈ cap, ∀ a b i,
      mindValue (y z H) i b a = mindValue ((C a).path H) i b a)
    (margin : transactionError H L entering ‖b‖ mode comparison*
      (∑ a, ∑ d, |ell a d|) <
        ∑ a, ∑ d, ell a d*acquiredBank E.mind C F K H o d a) :
    (∀ a d i, mindValue ((C a).path H) i d a = acquiredBank E.mind C F K H i d a) ∧
    (∀ u amount, E.mind.drift.reward (Function.update u o amount) = E.mind.drift.reward u) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1-min 1 (epsilon+∑ c, bracketPrice (b c) (Q c)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good,
        (∀ a d i, |(E.supportHistory z).v H i d a-acquiredBank E.mind C F K H i d a| ≤
          transactionError H L entering ‖b‖ mode comparison) ∧
        0 < ∑ a, ∑ d, ell a d*(E.supportHistory z).v H o d a := by
  have formula (a : T) (d : Fin n) (i : Fin N) :
      mindValue ((C a).path H) i d a = acquiredBank E.mind C F K H i d a := by
    exact (result_13_18_clause_8 E.admission (C a) identity_response F d H.coe_nonneg
      (held a) (held_rate a) pattern (fun t ht ↦ delivery a t ht d)).1 i
  obtain ⟨good,hgm,hgc,hmass,hpath⟩ := complete_native_tube E hH y hadapt g hg v defect f
    clearance b Q hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect
    hstart hmodes hmode hlip hclose
  refine ⟨formula,Replay.no_second_primary E.mind o nonprimary,good,hgm,hgc,hmass,?_⟩
  intro z hz
  have hcoord (a : T) (d : Fin n) (i : Fin N) :
      |(E.supportHistory z).v H i d a-acquiredBank E.mind C F K H i d a| ≤
        transactionError H L entering ‖b‖ mode comparison := by
    have h := (norm_le_pi_norm ((E.supportHistory z).state H-
      referenceRestriction H (y z) ⟨H,⟨H.coe_nonneg,le_rfl⟩⟩) (.inr (.inr (.inl (i,d,a))))).trans
        (hpath z hz ⟨H,⟨H.coe_nonneg,le_rfl⟩⟩).1
    change |(E.supportHistory z).v H i d a-mindValue (y z H) i d a| ≤ _ at h
    rwa [reference z (hgc hz) a d i,formula] at h
  refine ⟨hcoord,?_⟩
  have hbanks := read2_of_margin ell
    (fun a d ↦ (E.supportHistory z).v H o d a)
    (fun a d ↦ acquiredBank E.mind C F K H o d a) (fun a d ↦ hcoord a d o)
  have hlo := (abs_le.mp hbanks).1
  rw [mul_comm (∑ a, ∑ d, |ell a d|)] at hlo
  linarith

end
end MindFormal.ReceiptCue
