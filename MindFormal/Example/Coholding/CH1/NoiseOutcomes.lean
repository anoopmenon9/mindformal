import MindFormal.Example.Coholding.CH1.ControlProbability
import MindFormal.Example.Coholding.CH1.ControlReads
import MindFormal.Example.Coholding.CH1.CrossingTransfer
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! CH1.14: two positive-probability full native outcomes for one fixed
initial state, amplitude and received calendar in each comparison. -/
namespace MindFormal.CoholdingCH1.Controls
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]

structure NativeFacts (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  admitted : ∀ joint, InstanceAdmission (mind joint epsilon epsilon_positive epsilon_admissible e)
  rates : ∀ joint, (mind joint epsilon epsilon_positive epsilon_admissible e).η 0 = 1 ∧
    (mind joint epsilon epsilon_positive epsilon_admissible e).η 1 = 2
  noise_rows : ∀ joint z c,
    (∑ j, ((mind joint epsilon epsilon_positive epsilon_admissible e).amplitude z c j)^2) =
      match c with | .inr (.inr (.inr _)) => 0 | _ => e^2
  own : ∀ joint, (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω
  initial_state : ∀ joint,
    ((pairedRun e he G hG joint).supportHistory ω).state 0 = (start joint epsilon).val
  initial_native : ∀ joint c,
    ((((pairedRun e he G hG joint).supportHistory ω).native finiteHorizon c).search 0).event = some (0,0)
  later_silence : ∀ joint c k, 0 < k →
    ((((pairedRun e he G hG joint).supportHistory ω).native finiteHorizon c).search k).event = none
  focus : ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
    ((pairedRun e he G hG joint).supportHistory ω).pulse t = holdingFocus
  action : ∀ joint k,
    ((((pairedRun e he G hG joint).supportHistory ω).toFinite finiteHorizon).coupledHistory false).val.val k =
      if k = 0 then (0,Sum.inl 0) else emptyActionSlot (Fin 3)
  received : ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
    ((pairedRun e he G hG joint).supportHistory ω).input t =
      ![if 0 < (t:ℝ) then (epsilon:ℝ) else (epsilon:ℝ)-(epsilon:ℝ)^2,if joint then (epsilon:ℝ) else 0,0]

theorem native_facts (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (ho : ∀ joint, (pairedRun e he G hG joint).own.data.toPhysicalNoiseData.Good ω) :
    NativeFacts e he G hG ω := by
  refine {
    admitted := fun joint ↦ admission joint epsilon epsilon_positive epsilon_admissible he
    rates := fun joint ↦ ⟨(exact_coefficients joint epsilon epsilon_positive epsilon_admissible e 0 0).1,
      (exact_coefficients joint epsilon epsilon_positive epsilon_admissible e 0 0).2.1⟩
    noise_rows := fun joint z c ↦ squared_row joint epsilon epsilon_positive epsilon_admissible e z c
    own := ho
    initial_state := fun joint ↦ physicalGlobal_state_zero _
    initial_native := fun joint c ↦ native_initial joint epsilon epsilon_positive epsilon_admissible e he
      (arm G joint) (completed G hG joint) ω c
    later_silence := fun joint ↦ (native_short_window joint epsilon epsilon_positive epsilon_admissible e he
      (arm G joint) (completed G hG joint) ω).2.1
    focus := ?_
    action := fun joint ↦ action_history joint epsilon epsilon_positive epsilon_admissible e he
      (arm G joint) (completed G hG joint) ω
    received := fun joint t ↦ actual_input joint epsilon epsilon_positive epsilon_admissible e he
      (arm G joint) (completed G hG joint) ω (ho joint) t t.property }
  intro joint t
  rw [(native_short_window joint epsilon epsilon_positive epsilon_admissible e he
    (arm G joint) (completed G hG joint) ω).2.2 t t.property,held_mode_value]

def firstTime (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω) : WithTop ℝ :=
  Transfer.firstStrict (gap e he G hG ω) 0 finiteHorizon

theorem crossing_time (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω) (hc : 0 < gap e he G hG ω crossTime) :
    firstTime e he G hG ω ≤ ((crossTime:ℝ):WithTop ℝ) := by
  have hn : {t | t ∈ Icc 0 (finiteHorizon:ℝ) ∧ 0 < gap e he G hG ω t}.Nonempty :=
    ⟨crossTime,crossTime.property,hc⟩
  rw [firstTime,Transfer.firstStrict,ite_eq_left hn,WithTop.coe_le_coe]
  exact csInf_le ⟨0,fun _ h ↦ h.1.1⟩ ⟨crossTime.property,hc⟩

theorem noncrossing_time (e : ℝ) (he : 0 < e) (G : EquationGround Ω PairSources)
    (hG : CompletedEquationGround G) (ω : Ω)
    (hc : ∀ t : HorizonTime (finiteHorizon:ℝ), gap e he G hG ω t < 0) :
    firstTime e he G hG ω = ⊤ := by
  have hn : ¬{t | t ∈ Icc 0 (finiteHorizon:ℝ) ∧ 0 < gap e he G hG ω t}.Nonempty := by
    rintro ⟨t,ht,hp⟩
    exact (not_lt_of_ge (hc ⟨t,ht⟩).le) hp
  simp only [firstTime,Transfer.firstStrict,ite_eq_right hn]

structure ControlLaws (e : ℝ) (he : 0 < e) : Prop where
  energy : ∀ joint j, MemLp
    (fun t ↦ AccessibleOutcome.controlDerivative (loading e he) (state joint) (forcing joint) t j)
      2 (volume.restrict (Ioc (0:ℝ) (finiteHorizon:ℝ)))
  no_value_control : ∀ joint i b,
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (finiteHorizon:ℝ)),
      control joint e he (.inr (.inr (i,b,()))) t = 0
  values_follow_III : ∀ joint i b t,
    deriv (fun s ↦ state joint s (.inr (.inr (.inl (i,b,()))))) t =
      explicitDrift epsilon (rightInput joint epsilon) holdingFocus (state joint t)
        (.inr (.inr (.inl (i,b,()))))
  item_rows_zero : ∀ joint t i, i = 0 ∨ i = 1 → ∀ j, mindRelation (state joint t) i j = 0
  activities_fixed : ∀ joint t i,
    mindActivity (state joint t) i = if joint = true ∨ i = 0 then 1/10 else 0
  full_primitive : ∀ joint t (ht : t ≤ finiteHorizon),
    AccessibleOutcome.fullLoading (Λ := Unit) (loading e he)
      (fun j ↦ DeterministicBrownianShift.Joint.primitive finiteHorizon (control joint e he) j t) =
        innovation joint ⟨t,t.coe_nonneg,by exact_mod_cast ht⟩

theorem control_laws (e : ℝ) (he : 0 < e) : ControlLaws e he :=
  ⟨fun joint j ↦ finite_energy joint e he j,fun joint i b ↦ value_control_zero joint e he i b,
    value_equation,relations_zero,activities,fun joint t ht ↦ loaded_control joint e he t ht⟩

theorem positive_meets_ae (G : EquationGround Ω PairSources) (s : Set Ω)
    (hs : 0 < G.μ.real s) {P : Ω → Prop} (ha : ∀ᵐ ω ∂G.μ, P ω) :
    ∃ ω ∈ s, P ω := by
  by_contra hn
  push Not at hn
  have hm : G.μ s ≤ G.μ {ω | ¬P ω} :=
    measure_mono (show s ⊆ {ω | ¬P ω} from fun ω hω ↦ hn ω hω)
  rw [ae_iff.mp ha] at hm
  have hz : G.μ s = 0 := le_antisymm hm zero_le
  have hr : G.μ.real s = 0 := by rw [measureReal_def,hz,ENNReal.toReal_zero]
  linarith

def Certificate (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω PairSources) (hG : CompletedEquationGround G) : Prop :=
  let e := noiseSize ζ
  let he := noise_size_positive hζ hζ1
  ∃ crosses avoids : Set Ω,
    MeasurableSet crosses ∧ MeasurableSet avoids ∧
    0 < G.μ.real crosses ∧ 0 < G.μ.real avoids ∧
    1-ζ ≤ G.μ.real crosses ∧ price e he ≤ G.μ.real avoids ∧
    Disjoint crosses avoids ∧ ControlLaws e he ∧
    (∀ ω ∈ crosses, NativeFacts e he G hG ω ∧
      (∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
        ‖((pairedRun e he G hG joint).supportHistory ω).state t-(reference joint).path t‖ ≤ errorCap) ∧
      gap e he G hG ω 0 < 0 ∧ 0 < gap e he G hG ω crossTime ∧
      firstTime e he G hG ω ≤ ((crossTime:ℝ):WithTop ℝ)) ∧
    (∀ ω ∈ avoids, NativeFacts e he G hG ω ∧
      (∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
        ‖((pairedRun e he G hG joint).supportHistory ω).state t-path joint t‖ ≤ errorCap) ∧
      (∀ t : HorizonTime (finiteHorizon:ℝ), gap e he G hG ω t < 0) ∧ firstTime e he G hG ω = ⊤) ∧
    (∀ ω ∈ crosses, ∀ ω' ∈ avoids, ∀ joint, ∀ t : HorizonTime (finiteHorizon:ℝ),
      ((pairedRun e he G hG joint).supportHistory ω).input t =
        ((pairedRun e he G hG joint).supportHistory ω').input t ∧
      ((pairedRun e he G hG joint).supportHistory ω).state 0 =
        ((pairedRun e he G hG joint).supportHistory ω').state 0) ∧
    ¬∃ time : WithTop ℝ, ∀ᵐ ω ∂G.μ, firstTime e he G hG ω = time

theorem certificate {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω PairSources) (hG : CompletedEquationGround G) :
    Certificate ζ hζ hζ1 G hG := by
  let e := noiseSize ζ
  have he : 0 < e := noise_size_positive hζ hζ1
  obtain ⟨A,hAm,hAp,hA⟩ := crossing_reference_event hζ hζ1 G hG
  obtain ⟨B,hBm,hBp,hprice,hB⟩ := positive_control_event e he G hG
  have hAo (ω) (hω : ω ∈ A) := fun joint ↦ (hA ω hω joint).1
  have hAc (ω) (hω : ω ∈ A) := fun joint ↦ (hA ω hω joint).2
  have hBo (ω) (hω : ω ∈ B) := fun joint ↦ (hB ω hω joint).1
  have hBc (ω) (hω : ω ∈ B) := fun joint ↦ (hB ω hω joint).2
  have hcross (ω) (hω : ω ∈ A) := crossing e he G hG ω (hAo ω hω) (hAc ω hω)
  have hcost (ω) (hω : ω ∈ B) := noncrossing e he G hG ω (hBo ω hω) (hBc ω hω)
  have hpos : 0 < G.μ.real A := by linarith
  refine ⟨A,B,hAm,hBm,hpos,hBp,hAp,hprice,?_,control_laws e he,?_,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro ω ha hb
    exact (not_lt_of_ge (hcost ω hb crossTime).le) (hcross ω ha)
  · intro ω hω
    exact ⟨native_facts e he G hG ω (hAo ω hω),hAc ω hω,
      gap_zero e he G hG ω (hAo ω hω),hcross ω hω,crossing_time e he G hG ω (hcross ω hω)⟩
  · intro ω hω
    exact ⟨native_facts e he G hG ω (hBo ω hω),hBc ω hω,hcost ω hω,
      noncrossing_time e he G hG ω (hcost ω hω)⟩
  · intro ω ha ω' hb joint t
    have na := native_facts e he G hG ω (hAo ω ha)
    have nb := native_facts e he G hG ω' (hBo ω' hb)
    exact ⟨(na.received joint t).trans (nb.received joint t).symm,
      (na.initial_state joint).trans (nb.initial_state joint).symm⟩
  · rintro ⟨time,hae⟩
    obtain ⟨ω,ha,heq⟩ := positive_meets_ae G A hpos hae
    obtain ⟨ω',hb,heq'⟩ := positive_meets_ae G B hBp hae
    have ht : time = ⊤ := heq'.symm.trans (noncrossing_time e he G hG ω' (hcost ω' hb))
    have hf := crossing_time e he G hG ω (hcross ω ha)
    rw [heq,ht] at hf
    simp at hf

end
end MindFormal.CoholdingCH1.Controls
