import MindFormal.Chapters.Ch07.A595Carried.CT1TwoStageNative
import MindFormal.Chapters.Ch07.A595Carried.CT1PreparationPrice
import MindFormal.Chapters.Ch07.A595Carried.CT1UniformConstants

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set MeasureTheory CoholdingExample ConceptPreparation AccessibleOutcome
open scoped NNReal BigOperators

variable {N : ℕ}

def probeExp (W : Bank N) (H : ℝ≥0) (δ : ℝ) : ℝ :=
  Real.exp (2*sourceLK N unitParameters 0 (1+δ) (probeBankBound W H+δ) δ*H)

def probeTolerance (W : Bank N) (H : ℝ≥0) (δ : ℝ) : ℝ := δ/(16*probeExp W H δ)

def probeDefect (W : Bank N) (H : ℝ≥0) (ε m : ℝ) : ℝ :=
  (H : ℝ)*((N : ℝ)^2/(17/1000)*(ε+m*H*probeWriteBound W H))

def ControlledBank.endState {P : Parameters} {H : ℝ≥0}
    {S : PhysicalState N 1 Unit Unit} {x u : ℝ → Fin N → ℝ}
    (B : ControlledBank P H S x u) : PhysicalState N 1 Unit Unit :=
  ⟨B.state H,B.physical H ⟨H.coe_nonneg,le_rfl⟩⟩

set_option maxHeartbeats 1400000 in
-- The full-state comparison is elaborated once for both original-source stages.
/-- A preparation integrated from zero and a solved frozen comparison
produce an actual full-learning continuation. The only smallness premise
is an explicit deterministic row-error bound. The probability statement
is conditional on the paid past event, on the original joint ground.
The reference bank, traces and both native clocks persist at the cut. -/
theorem prepared_frozen_native {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Sources N)) (hG : CompletedEquationGround G)
    (P : Parameters) (hν : P.ν=1) (hr : P.rate=1) (hm : (P.m : ℝ) ≤ 1)
    {H : ℝ≥0} (c : HorizonTime H) (hcut : 0 < cutHorizon c)
    (u : ℝ → Fin N → ℝ) (hu : Continuous u) (huB : ∀ t i,u t i ∈ Icc 0 1)
    (huFuture : ∀ t ∈ Icc (0 : ℝ) (H-c),u (c+t)=0)
    {a : ℝ → Fin N → ℝ} {L : ℝ≥0}
    (B : ControlledBank P (cutHorizon c) (start N) a u)
    (ha : ∀ t ∈ Icc (0 : ℝ) c,∀ i,a t i ∈ Icc 0 1)
    (haL : ∀ i,LipschitzWith L (fun t ↦ a t i))
    {K ε δ η : ℝ} (hK : 0 ≤ K)
    (hWB : ∀ t ∈ Icc (0 : ℝ) c,‖fullBank (B.state t)‖ ≤ K)
    (W : Bank N) (x : Fin N → ℝ → ℝ) (hx : FrozenSolution W x)
    (hx₀ : ∀ i,x i 0 ≤ 1) (hstart : ∀ i,mindActivity B.endState.val i=x i 0)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hW : ∀ i j,|mindRelation B.endState.val i j-W i j| ≤ ε)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/4) (hη : 0 < η)
    (hsmall : probeDefect W (restHorizon c) ε (P.m : ℝ) ≤
      probeTolerance W (restHorizon c) δ) :
    ∃ Q : ControlledBank P (restHorizon c) B.endState (frozenExtension x) (fun _ ↦ 0),
    ∃ δ₀ : ℝ,0 < δ₀ ∧ δ₀ ≤ 1/4 ∧ ∃ b₀ : ℝ,0 < b₀ ∧
    ∃ e₀ : ℝ,0 < e₀ ∧ ∀ e : ℝ,∀ he : 0 < e,e ≤ e₀ →
      let A := DeterministicBrownianShift.Joint.pastShiftedGrid G.brownian
        (cutHorizon c) (fun _ ↦ e) B.inputRawControl b₀
      let C := inputSetting H P he G hG u hu.measurable 1 (by norm_num)
        (fun t ↦ (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
          (fun i ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (huB t i).1]; exact (huB t i).2))
        (fun t i ↦ (huB t i).1) (start N)
      0 < B.inputPrice e b₀ ∧ B.inputPrice e b₀ ≤ G.μ.real A ∧
      ∃ good : Set Ω,MeasurableSet good ∧
        good ⊆ A ∩ twoStageNative C c B.fullPath Q.path δ₀ δ ∧
        (1-η)*G.μ.real A ≤ G.μ.real good := by
  let R := restHorizon c
  let d := probeTolerance W R δ
  have hd : 0 < d := div_pos hδ (mul_pos (by norm_num) (Real.exp_pos _))
  let δ₀ := min (1/4 : ℝ) d
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) hd
  have hδ₀₁ : δ₀ ≤ 1/4 := min_le_left _ _
  have hδ₀d : δ₀ ≤ d := min_le_right _ _
  have hrS : ∀ i,mindTrace B.endState.val i () ≤ 1 :=
    fun i ↦ (B.trace_unit (fun _ ↦ by norm_num [start,mindTrace]) ha
      ⟨c.property.1,le_rfl⟩ i).2
  obtain ⟨Q⟩ := hx.controlled_probe P R B.endState hx₀ hstart (fun i b a ↦ B.value _ i b a)
  have hqx : ∀ t ∈ Icc (0 : ℝ) R,∀ i,frozenExtension x t i ∈ Icc 0 1 :=
    fun t _ i ↦ hx.extension_unit hx₀ t i
  have hQK : ∀ t ∈ Icc (0 : ℝ) R,‖fullBank (Q.state t)‖ ≤ probeBankBound W R :=
    fun _ ht ↦ Q.probe_bank_bound hm W hrS hqx (fun i j ↦ (hW i j).trans hε₁) ht
  have hQW : ∀ t ∈ Icc (0 : ℝ) R,∀ i j,|mindRelation (Q.state t) i j-W i j| ≤
      ε+(P.m : ℝ)*R*probeWriteBound W R :=
    fun _ ht i j ↦ Q.probe_bank_error hm W hrS hqx hε₁ hW ht i j
  have hPK : 0 ≤ probeBankBound W R := by unfold probeBankBound; positivity
  have hκ : 0 ≤ probeDefect W R ε (P.m : ℝ) := by
    have hm₀ : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
    unfold probeDefect probeWriteBound probeBankBound
    positivity
  let L₀ := sourceLK N P 1 (1+δ₀) (K+δ₀) δ₀
  let b₀ := δ₀/(4*Real.exp (2*L₀*c))
  have hb₀ : 0 < b₀ := div_pos hδ₀ (mul_pos (by norm_num) (Real.exp_pos _))
  have hbexact : 2*b₀*Real.exp (2*L₀*c)=δ₀/2 := by
    dsimp only [b₀]
    field_simp
    ring
  have hL : sourceLK N P 0 (1+δ) (probeBankBound W R+δ) δ ≤
      sourceLK N unitParameters 0 (1+δ) (probeBankBound W R+δ) δ :=
    sourceLK_unit_bound P hν hr hm le_rfl (by linarith) (by linarith)
  have hfuture : 2*(d+(d+probeDefect W R ε (P.m : ℝ)))*
      Real.exp (2*sourceLK N P 0 (1+δ) (probeBankBound W R+δ) δ*(H-c)) < δ := by
    have he : Real.exp (2*sourceLK N P 0 (1+δ) (probeBankBound W R+δ) δ*(H-c)) ≤
        probeExp W R δ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) R.coe_nonneg)
    have heq : 16*d*probeExp W R δ=δ := by
      dsimp only [d,probeTolerance]
      field_simp [ne_of_gt (show 0 < probeExp W R δ from Real.exp_pos _)]
    have hp : 0 < probeExp W R δ := Real.exp_pos _
    have hh : 0 ≤ 2*(d+(d+probeDefect W R ε (P.m : ℝ))) := by positivity
    apply (mul_le_mul_of_nonneg_left he hh).trans_lt
    have hsd : probeDefect W R ε (P.m : ℝ) ≤ d := hsmall
    nlinarith
  obtain ⟨e₀,he₀,hchance⟩ := conditional_tube_inner G R hη hd
  refine ⟨Q,δ₀,hδ₀,hδ₀₁,b₀,hb₀,e₀,he₀,?_⟩
  intro e he hemax
  dsimp only
  let C₀ := inputSetting (cutHorizon c) P he G hG u hu.measurable 1 (by norm_num)
    (fun t ↦ (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (fun i ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (huB t i).1]; exact (huB t i).2))
    (fun t i ↦ (huB t i).1) (start N)
  let C₁ := inputSetting R P he G hG (fun _ ↦ 0) measurable_const 0 le_rfl
    (fun _ ↦ by simp) (fun _ _ ↦ le_rfl) B.endState
  have hu₀ : ∀ t ∈ Icc (0 : ℝ) c,C₀.deterministic.world.input (emptyHistory (Fin N)) t=u t := by
    intro t ht
    change u (max t 0)=u t
    rw [max_eq_left ht.1]
  have hu₁ : ∀ t ∈ Icc (0 : ℝ) (H-c),
      C₁.deterministic.world.input (emptyHistory (Fin N)) t=0 := fun _ _ ↦ rfl
  have hi₀ := B.bounded_interior (fun _ ↦ by norm_num [start,mindTrace]) ha hWB (δ := δ₀)
  have hi₁ := Q.bounded_interior hrS hqx hQK (δ := δ)
  have hinc := two_stage_native P he G hG u hu.measurable (by norm_num : (0 : ℝ) ≤ 1)
    (fun t ↦ (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (fun i ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (huB t i).1]; exact (huB t i).2))
    (fun t i ↦ (huB t i).1) c huFuture C₀.deterministic C₁.deterministic rfl rfl hu₀ hu₁
    B.fullPath Q.path (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hδ₀ hδ hb₀.le hd.le hd.le hκ hi₀ hi₁ rfl B.initial rfl Q.initial
    B.inputRawControl (B.inputRawControl_continuous hu)
    (B.input_innovation e C₀.deterministic rfl rfl hu₀ (fun t _ i ↦ (huB t i).1))
    (fun t ↦ Q.probe_innovation_bound e C₁.deterministic rfl rfl hu₁
      (by exact_mod_cast hν) W hqx (fun t ht i ↦ hx.extension_equation ht.1 i)
      (by have hm₀ : 0 ≤ (P.m : ℝ) := by exact_mod_cast P.m_pos.le
          unfold probeWriteBound probeBankBound; positivity) hQW t)
    (by change 2*b₀*Real.exp (2*L₀*c) < δ₀; rw [hbexact]; linarith)
    (by change 2*b₀*Real.exp (2*L₀*c) ≤ d; rw [hbexact]; linarith) hfuture
  exact ⟨(B.input_preparation_price hcut hu haL G he hb₀).1,
    (B.input_preparation_price hcut hu haL G he hb₀).2,
    hchance e he hemax (cutHorizon c) _ _
      (DeterministicBrownianShift.Joint.pastShiftedGrid_measurable
        (groundFiltration G) _ _ _ _) hinc⟩

end
end MindFormal.A595Carried.CT1
