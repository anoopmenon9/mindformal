import MindFormal.Example.ReceiptTiming.NativeAcquisition
import MindFormal.Example.ReceiptTiming.ActualMain
import MindFormal.Example.ReceiptTiming.TwoStageParameters
import MindFormal.Example.ReceiptTiming.SharedNoise

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory
open scoped NNReal

structure HeldReference (arm : Arm) where
  v : ℝ → Fin 2 → ℝ
  continuous_v : Continuous v
  initial : v 0=mainStart
  reflected : reflectedForcing (by norm_num) mindFloor (heldVelocity arm v)
    (heldVelocity_integrable arm v continuous_v) (heldState v 0) 0=
    (⟨fun t ↦ heldState v t,(heldState_continuous v continuous_v).comp continuous_subtype_val⟩ :
      C(HorizonTime (10:ℝ),MindState Content 2 Unit Unit))
  endpoint : v 10 0-v 10 1-1=referenceSteady+(match arm with
    | .lateGood => referenceShift | .lateBad => -referenceShift | .steady => 0)

theorem heldReference_exists (arm : Arm) : Nonempty (HeldReference arm) := by
  obtain ⟨v,hv,h0,hr,he⟩ := held_reference_exists arm
  exact ⟨⟨v,hv,h0,hr,by cases arm <;> exact he⟩⟩

structure ReceiptFamily where
  e : ℝ
  e_pos : 0 < e
  e_small : e < 1/1000
  A : AcquiredPreparation e
  reference : ∀ arm,HeldReference arm
  ε : ℝ
  γ : ℝ
  bStar : ℝ
  ε_pos : 0 < ε
  γ_pos : 0 < γ
  bStar_pos : 0 < bStar
  ε_small : ε ≤ 1
  γ_small : γ ≤ 1

variable {Ω : Type*} [MeasurableSpace Ω]

def ReceiptFamily.E (F : ReceiptFamily) (arm : Arm) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) := experiment F.A.P arm F.ε_pos F.γ_pos G hG

def ReceiptFamily.D (F : ReceiptFamily) (arm : Arm) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) :=
  actualFinite F.A.P arm F.ε_pos F.γ_pos G hG ω

structure NativeArmTube (F : ReceiptFamily) (arm : Arm) (G : EquationGround Ω Source)
    (hG : CompletedEquationGround G) (ω : Ω) : Prop where
  good : (F.E arm G hG).own.data.toPhysicalNoiseData.Good ω
  original : ∀ t : ℝ≥0,t ≤ F.A.P.H → ∀ c,
    ((F.E arm G hG).supportHistory ω).driver t c=
      loadedSum ((constantNoise F.ε).matrix c) G.brownian t ω
  preparation : ∀ t ∈ Icc 0 F.A.P.S,
    ‖((F.E arm G hG).supportHistory ω).state t-
      preparationState F.A.P.Hb F.A.P.Hw F.A.v t‖ < F.e
  grid : ∀ k ≤ F.A.P.index,
    (((F.E arm G hG).supportHistory ω).native F.A.P.H false).release k=10*k ∧
      ∃ i,((((F.E arm G hG).supportHistory ω).native F.A.P.H false).search k).event=
        some ((10:ℝ)*k,i)
  opens_main : ((F.D arm G hG ω).coupledHistory false).val.val F.A.P.index=
    (F.A.P.S,Sum.inl a)
  main : ∀ t ∈ Icc 0 (10:ℝ),
    ‖((F.E arm G hG).supportHistory ω).state (F.A.P.S+t)-
      heldState (F.reference arm).v t‖ < 1/1000

/-- One positive-noise family and one original-source event for the whole
population and all receipt arms. The finite acquisition and both stopped
constants precede the choice of positive gamma and epsilon. -/
theorem joint_acquired_tube {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (G : EquationGround Ω (Fin N × Source)) (hG : CompletedEquationGround G) :
    ∃ F : ReceiptFamily,
      56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ ζ ∧
      ∃ good : Set Ω,MeasurableSet good ∧
        1-56*N*Real.exp (-(F.bStar^2/(2*F.A.P.H*F.ε^2))) ≤ G.μ.real good ∧
        1-ζ ≤ G.μ.real good ∧
        ∀ ω ∈ good,∀ p : Fin N,∀ arm : Arm,
          NativeArmTube F arm (personGround G p) hG ω := by
  let R : ∀ arm,HeldReference arm := fun arm ↦ Classical.choice (heldReference_exists arm)
  choose L hL using fun arm ↦ main_native_tube (Ω:=Ω) (by norm_num : (0:ℝ) < 1/1000)
    arm (R arm).v (R arm).continuous_v (R arm).initial (R arm).reflected
  let Lm : ℝ≥0 := max (L .lateGood) (max (L .lateBad) (L .steady))
  have hLm (arm : Arm) : L arm ≤ Lm := by
    cases arm
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨e,he,he1,heδ⟩ := choose_entering_accuracy (L:=(Lm:ℝ))
    (by norm_num : (0:ℝ) < 1/1000)
  let A : AcquiredPreparation e := Classical.choice (acquired_preparation_exists he)
  obtain ⟨Lp,hLp⟩ := acquired_native_tube (Ω:=Ω) A he
  obtain ⟨b,γ,cap,hb,hγ,hγ1,hcap,hcap1,hbud⟩ := choose_two_stage_parameters
    A.P.S_positive Lp.coe_nonneg Lm.coe_nonneg he (by norm_num) heδ
  obtain ⟨ε,hε,hεcap,hprice⟩ := population_choose_noise hN A.P.horizon_positive hb hζ hζ1 hcap
  have hε1 : ε ≤ 1 := hεcap.trans hcap1
  let F : ReceiptFamily := ⟨e,he,he1,A,R,ε,γ,b,hε,hγ,hb,hε1,hγ1⟩
  obtain ⟨good,hm,hp,hgood⟩ := population_native_drivers A.P hε hγ hb G hG
  refine ⟨F,hprice,good,hm,hp,by linarith,?_⟩
  intro ω hω p arm
  obtain ⟨hg,hw,horig⟩ := hgood ω hω p arm
  have hw' := actualFinite_driver_bound A.P arm hε hγ (personGround G p) hG ω hb.le hw
  have hprep := hLp ε γ b hε hγ hε1 hγ1 hb.le (personGround G p) hG ω arm hg hw'
    (hbud ε hε hεcap).1
  obtain ⟨hgrid,hact⟩ := native_acquisition A
    (by linarith : e+e < 1/100) (by linarith : e+3*e ≤ 1)
    arm hε hγ (personGround G p) hG ω hprep
  have hstart : ‖((experiment A.P arm hε hγ (personGround G p) hG).supportHistory ω).state
      A.P.S-enteringState‖ < 2*e := by
    calc
      _ ≤ ‖((experiment A.P arm hε hγ (personGround G p) hG).supportHistory ω).state
          A.P.S-preparationState A.P.Hb A.P.Hw A.v A.P.S‖+
          ‖preparationState A.P.Hb A.P.Hw A.v A.P.S-enteringState‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le
          (((experiment A.P arm hε hγ (personGround G p) hG).supportHistory ω).state
            A.P.S-preparationState A.P.Hb A.P.Hw A.v A.P.S)
          (preparationState A.P.Hb A.P.Hw A.v A.P.S-enteringState)
      _ < e+e := add_lt_add (hprep A.P.S ⟨A.P.S_positive.le,le_rfl⟩) A.endpoint
      _ = _ := by ring
  have hstartδ : ‖((experiment A.P arm hε hγ (personGround G p) hG).supportHistory ω).state
      A.P.S-enteringState‖ < 1/1000 := by
    have hexp : 1 ≤ Real.exp (2*(Lm:ℝ)*10) := Real.one_le_exp (by positivity)
    have he4 : 4*e ≤ 4*e*Real.exp (2*(Lm:ℝ)*10) := le_mul_of_one_le_right (by positivity) hexp
    linarith
  have hbudget : 2*(‖((experiment A.P arm hε hγ (personGround G p) hG).supportHistory ω).state
      A.P.S-enteringState‖+10*(L arm*(ε+γ+2*ε^2))+2*b)*Real.exp (2*L arm*10) < 1/1000 := by
    calc
      _ ≤ 2*(2*e+10*(Lm*(ε+γ+2*ε^2))+2*b)*Real.exp (2*Lm*10) := by
        gcongr
        · exact hLm arm
        · exact hLm arm
      _ < _ := (hbud ε hε hεcap).2
  exact ⟨hg,horig,hprep,hgrid,hact,
    hL arm A.P ε γ b hε hγ hε1 hγ1 hb.le (personGround G p) hG ω hg
      A.P.index hact hw' hstartδ hbudget⟩

end
end MindFormal.ReceiptTiming
