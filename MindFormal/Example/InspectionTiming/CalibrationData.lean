import MindFormal.Example.InspectionTiming.Coefficients
import MindFormal.Example.InspectionTiming.Records
import MindFormal.Example.InspectionTiming.Noise

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! SF1 Boundary and paragraphs 2–3: unequal inherited activities at the
same declared quality give different inspection standards. Presentation and
native-attention counterpairs use separate positive starts, all unqualified
for V. Every instance retains SF1.17's functions and positive parameters. -/
namespace MindFormal.InspectionTiming.Calibration
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators NNReal
attribute [local instance] Classical.propDecidable

def initialActivity (attention accepted : Bool) : ℝ :=
  if accepted then (if attention then 13/100 else 14/100)
  else (if attention then 5/100 else 4/100)
def quality (i : Fin 4) : ℝ := if i=0 then 1/4 else 0

def start (attention accepted : Bool) : PhysicalState 4 2 Unit Unit :=
  ⟨fun c ↦ match c with
    | .inr (.inl i) => if i=0 then initialActivity attention accepted else 0
    | .inr (.inr (.inl (i,b,_))) => if b=0 then quality i else 0
    | _ => 0, by
      constructor
      · intro i
        dsimp [mindActivity,initialActivity]
        split_ifs <;> norm_num
      · intro i l
        norm_num [mindTrace]⟩

@[simp] theorem start_x (attention accepted : Bool) (i : Fin 4) :
    mindActivity (start attention accepted).val i=
      if i=0 then initialActivity attention accepted else 0 := rfl
@[simp] theorem start_r (attention accepted : Bool) (i : Fin 4) (l : Unit) :
    mindTrace (start attention accepted).val i l=0 := rfl
@[simp] theorem start_W (attention accepted : Bool) (i j : Fin 4) :
    mindRelation (start attention accepted).val i j=0 := rfl
@[simp] theorem start_v (attention accepted : Bool) (i : Fin 4) (b : Fin 2) (τ : Unit) :
    mindValue (start attention accepted).val i b τ=if b=0 then quality i else 0 := rfl

theorem initial_bounds (attention accepted : Bool) :
    4/100≤ initialActivity attention accepted ∧ initialActivity attention accepted≤14/100 := by
  cases attention <;> cases accepted <;> norm_num [initialActivity]

theorem box_to_source {attention accepted : Bool} {s : MindState (Fin 4) 2 Unit Unit}
    (hs : InCorridorBox (start attention accepted).val 1 1 1 (1/2) s) :
    InCorridorBox InspectionTiming.start.val 1 1 1 1 s := by
  refine ⟨hs.1,hs.2.1,?_,?_⟩
  · intro i j
    simpa using hs.2.2.1 i j
  · intro i b τ
    have hb := hs.2.2.2 i b τ
    have hi : |mindValue (start attention accepted).val i b τ-
        mindValue InspectionTiming.start.val i b τ|≤3/10 := by
      fin_cases i <;> fin_cases b <;> norm_num [quality,utility]
    have htri := abs_sub_le (mindValue s i b τ)
      (mindValue (start attention accepted).val i b τ)
      (mindValue InspectionTiming.start.val i b τ)
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]

def experiment (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (attention accepted : Bool) : StateExperiment Ω 4 2 Unit Unit Coord :=
  { InspectionTiming.experiment B hB true with
    start := ⟨fun _ ↦ start attention accepted,measurable_const⟩
    start_sq := by
      change MemLp (fun _ : Ω ↦ (start attention accepted).val) 2 B.μ
      let := B.probability
      exact memLp_const _
    horizon := 1/5 }

theorem noise_price :
    (∑ c ∈ Finset.univ.filter (fun c : Coord ↦ loadingBound c≠0),
      2*Real.exp (-(allowance^2/(2*loadingBound c^2*(1/5)))))=56*Real.exp (-25000) := by
  norm_num [loadingBound,allowance,epsilon,Finset.sum_filter,Fintype.sum_sum_type]
  ring

theorem noise_positive : 0<1-56*Real.exp (-25000) := by
  have he := Real.add_one_le_exp (25000:ℝ)
  have h : 56*Real.exp (-(25000:ℝ))<1 := by
    rw [Real.exp_neg,mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  linarith

theorem noise_event (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (attention accepted : Bool) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-56*Real.exp (-25000)≤ B.μ.real good ∧
      ∀ ω∈good, (experiment B hB attention accepted).own.data.toPhysicalNoiseData.Good ω ∧
        ∀ t : ℝ≥0, t≤1/5 → ∀ c,
          |((experiment B hB attention accepted).supportHistory ω).driver t c|< allowance := by
  let E := experiment B hB attention accepted
  let := B.probability
  obtain ⟨good,hgm,_,hgood,hm,hn⟩ := E.own_allowance_event (H := 1/5) (εu := 0)
    (by rfl) (fun _ ↦ allowance) loadingBound (fun _ ↦ by norm_num [allowance])
    univ MeasurableSet.univ (by change 1-0≤ B.μ.real univ; simp)
  refine ⟨good,hgm,?_,fun ω hω ↦ ⟨hgood ω hω,?_⟩⟩
  · norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,zero_add] at hm
    rw [noise_price] at hm
    exact le_trans (sub_le_sub_left (min_le_right _ _) 1) hm
  · apply hn ω hω (1/5) le_rfl
    exact Eventually.of_forall fun t _ c ↦ by
      change (∑ k, (mind.amplitude _ c k)^2)≤ loadingBound c^2
      exact (loading_square _ c).le

end
end MindFormal.InspectionTiming.Calibration
