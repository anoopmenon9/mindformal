import MindFormal.Example.Coholding.CH1.AssociateOrder
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Opposed local reward/cost dependencies of the complete native crossing
criterion. The changed delivery is ONE nonnegative vector element; the other
element is held fixed. No signed scalar net-reward replacement is made. -/
namespace MindFormal.CoholdingCH1.Order
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def deliveryQ (opposed joint : Bool) : Coord → ℚ
  | .inl (i,j) =>
    if joint then
      if i = 0 ∧ j = 1 then 10 else
      if opposed ∧ i = 0 ∧ j = 0 then -20 else
      if i = 1 ∧ j = 0 then 10 else 0
    else if opposed ∧ i = 1 ∧ j = 0 then 20 else 0
  | .inr (.inl i) => if i = 0 ∨ joint ∧ i = 1 then 1/10 else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i,_))) => if i = 0 ∨ joint ∧ i = 1 then 1/10 else 0

def deliveryState (opposed joint : Bool) : PhysicalState 3 2 Unit Unit :=
  ⟨fun c ↦ deliveryQ opposed joint c, by
    constructor
    · intro i; fin_cases i <;> cases joint <;> norm_num [mindActivity, deliveryQ]
    · intro i l; fin_cases i <;> cases joint <;> norm_num [mindTrace, deliveryQ]⟩

def deliveryInput (reward opposed high : Bool) : Fin 3 → ℝ :=
  if reward then ![if opposed then (if high then 4 else 2) else (if high then 3 else 1),
    if opposed then 0 else 1, 0]
  else ![if opposed then 4 else 2, if high then 3 else 0, 0]

def deliveryPreparation (reward opposed joint high : Bool) : Preparation where
  state := deliveryState opposed joint
  input := deliveryInput reward opposed high
  input_nonnegative := by intro i; fin_cases i <;> cases reward <;> cases opposed <;> cases high <;> norm_num [deliveryInput]
  input_bound := by intro i; fin_cases i <;> cases reward <;> cases opposed <;> cases high <;> norm_num [deliveryInput]
  initial := {
    activity := by norm_num [mindActivity, deliveryState, deliveryQ]
    maximal := by intro i; fin_cases i <;> cases joint <;> norm_num [mindActivity, deliveryState, deliveryQ]
    values := by intro i b; norm_num [mindValue, deliveryState, deliveryQ] }

theorem separate_delivery (e : ℝ) (u : Fin 3 → ℝ) (b : Fin 2) :
    (instance_ true e).drift.reward u b = u ⟨b.val, by omega⟩ := by
  change (∑ i : {i // i ∈ (data true).primary},
    ((data true).delivery b i.val:ℝ)*u i.val) = _
  rw [Finset.sum_coe_sort (data true).primary (fun i ↦ ((data true).delivery b i:ℝ)*u i)]
  fin_cases b <;> norm_num [data, CoholdingCH1.data]

theorem delivery_inputs (reward opposed joint high : Bool) (e : ℝ) :
    assembledInputs (instance_ true e).drift
      (deliveryPreparation reward opposed joint high).input (heldMode (some 0))
      (deliveryPreparation reward opposed joint high).state.val =
    if joint then
      ![deliveryInput reward opposed high 0+1/10000+1/100000+(if opposed then -1 else 1),
        deliveryInput reward opposed high 1+1+1/100000, 0]
    else ![deliveryInput reward opposed high 0+1/10000+1/100000,
      deliveryInput reward opposed high 1+(if opposed then 2 else 0), 0] := by
  ext i
  fin_cases i <;> cases reward <;> cases opposed <;> cases joint <;> cases high <;>
    norm_num [assembledInputs, rawInput, EquationInstance.drift, instance_,
      RationalMind.toInstance, data, CoholdingCH1.data, CoholdingCH1.drive,
      deliveryPreparation, deliveryState, deliveryQ, deliveryInput, scale, heldMode,
      mindActivity, mindRelation, mindValue, mindTrace, Saturation.magnitude,
      Saturation.ratio, Fin.sum_univ_three, positivePartTransform, oneContentDriftData]

def DeliverySigns (reward : Bool) (gap : Bool → Bool → ℝ) : Prop :=
  if reward then
    0 < gap false false ∧ gap false true < 0 ∧ gap true false < 0 ∧ 0 < gap true true
  else gap false false < 0 ∧ 0 < gap false true ∧ 0 < gap true false ∧ gap true true < 0

theorem delivery_signs (reward : Bool) :
    DeliverySigns reward (fun opposed high ↦
      staticTarget (deliveryPreparation reward opposed true high) 0-
        staticTarget (deliveryPreparation reward opposed false high) 0) := by
  cases reward <;>
    simp only [DeliverySigns, Bool.false_eq_true, ite_false, ite_true, staticTarget, delivery_inputs] <;>
    norm_num [deliveryInput, normalizedTarget, pool, scale, Fin.sum_univ_three]

theorem delivery_target_positive (reward opposed joint high : Bool) :
    0 < staticTarget (deliveryPreparation reward opposed joint high) 0 := by
  cases reward <;> cases opposed <;> cases joint <;> cases high <;>
    simp only [staticTarget, delivery_inputs] <;>
    norm_num [deliveryInput, normalizedTarget, pool, scale, Fin.sum_univ_three]

theorem delivery_only_element (reward opposed : Bool) (e : ℝ) :
    (instance_ true e).drift.reward (deliveryInput reward opposed false) (if reward then 0 else 1) <
      (instance_ true e).drift.reward (deliveryInput reward opposed true) (if reward then 0 else 1) ∧
    (instance_ true e).drift.reward (deliveryInput reward opposed false) (if reward then 1 else 0) =
      (instance_ true e).drift.reward (deliveryInput reward opposed true) (if reward then 1 else 0) := by
  cases reward <;> cases opposed <;> rw [separate_delivery, separate_delivery, separate_delivery, separate_delivery] <;>
    norm_num [deliveryInput]

def deliveryCases (reward : Bool) : Bool × Bool × Bool → Preparation :=
  fun k ↦ deliveryPreparation reward k.1 k.2.1 k.2.2

variable {Ω : Type*} [MeasurableSpace Ω]

def DeliveryCertificate (reward : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) : Prop :=
  InstanceAdmission (instance_ true e) ∧
  (∀ opposed joint,
    (deliveryPreparation reward opposed joint false).state = (deliveryPreparation reward opposed joint true).state) ∧
  (∀ opposed,
    (instance_ true e).drift.reward (deliveryInput reward opposed false) (if reward then 0 else 1) <
      (instance_ true e).drift.reward (deliveryInput reward opposed true) (if reward then 0 else 1) ∧
    (instance_ true e).drift.reward (deliveryInput reward opposed false) (if reward then 1 else 0) =
      (instance_ true e).drift.reward (deliveryInput reward opposed true) (if reward then 1 else 0)) ∧
  (∀ opposed, 0 < mindRelation (deliveryState opposed true).val 0 1) ∧
  (∀ opposed, ∀ i : Fin 3, i = 0 ∨ i = 1 →
    1/20 < mindActivity (deliveryState opposed true).val i) ∧
  ∃ good : Set Ω, MeasurableSet good ∧ G.μ.real good = 1 ∧ ∀ ω ∈ good,
    (∀ k, (run (deliveryCases reward k) e he G hG).own.data.toPhysicalNoiseData.Good ω) ∧
    (∀ k c, ((((run (deliveryCases reward k) e he G hG).supportHistory ω).native horizon c).search 0).event = some (0,0)) ∧
    (∀ k, ∀ t ∈ Icc (0:ℝ) horizon,
      ((run (deliveryCases reward k) e he G hG).supportHistory ω).pulse t = heldMode (some 0) ∧
      ((run (deliveryCases reward k) e he G hG).supportHistory ω).input t =
        fun i ↦ (deliveryCases reward k).input i + if i = 0 ∧ 0 < t then (scale:ℝ)^2 else 0) ∧
    (∀ k, 0 < actualTarget (deliveryCases reward k) e he G hG ω 0 0) ∧
    DeliverySigns reward (fun opposed high ↦
      actualTarget (deliveryPreparation reward opposed true high) e he G hG ω 0 0-
        actualTarget (deliveryPreparation reward opposed false high) e he G hG ω 0 0)

theorem delivery_certificate (reward : Bool) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω Sources) (hG : CompletedEquationGround G) :
    DeliveryCertificate reward e he G hG := by
  have ha : ∀ᵐ ω ∂G.μ, ∀ k, ω ∈ good (deliveryCases reward k) e he G hG :=
    ae_all_iff.mpr fun k ↦ physicalBrownian_good_ae (run (deliveryCases reward k) e he G hG).own.data.toPhysicalNoiseData
  let g : Set Ω := {ω | ∀ k, ω ∈ good (deliveryCases reward k) e he G hG}
  have hm : MeasurableSet g := by
    convert MeasurableSet.iInter (fun k ↦ good_measurable (deliveryCases reward k) e he G hG) using 1
    ext ω; simp [g]
  have hp : G.μ.real g = 1 := by
    let := G.probability
    rw [measureReal_congr (ae_eq_univ.mpr ha)]; simp
  refine ⟨admission true he, fun _ _ ↦ rfl, fun opposed ↦ delivery_only_element reward opposed e,
    ?_, ?_, g, hm, hp, ?_⟩
  · intro opposed; norm_num [mindRelation, deliveryState, deliveryQ]
  · intro opposed i hi; rcases hi with rfl | rfl <;>
      norm_num [mindActivity, deliveryState, deliveryQ]
  · intro ω hω
    have hread (k : Bool × Bool × Bool) :
        actualTarget (deliveryCases reward k) e he G hG ω 0 0 = staticTarget (deliveryCases reward k) 0 := by
      rw [initial_target (deliveryCases reward k) e he G hG ω (hω k)]; rfl
    refine ⟨hω, fun k c ↦ initial (deliveryCases reward k) e he G hG ω c,
      fun k t ht ↦ ⟨(short_window (deliveryCases reward k) e he G hG ω).2 t ht,
        received (deliveryCases reward k) e he G hG ω (hω k) t ht⟩, ?_, ?_⟩
    · intro k
      rw [hread]
      exact delivery_target_positive reward k.1 k.2.1 k.2.2
    · have hh (opposed joint high : Bool) := hread (opposed, joint, high)
      simp only [deliveryCases] at hh
      simp_rw [hh]
      exact delivery_signs reward

end
end MindFormal.CoholdingCH1.Order
