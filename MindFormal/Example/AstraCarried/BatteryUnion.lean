import MindFormal.Example.AstraCarried.BatteryReads
import MindFormal.Example.AstraCarried.CommonPrefix
import MindFormal.Tools.AstraCarried.ConditionalUnion

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The whole arrival/rejection/retention observable is measurable. -/
theorem ReadSpec.event_measurable {J : Type*} [Fintype J] (s : ReadSpec N)
    (E : StateExperiment Ω N 1 Unit Unit J) (c h α : ℝ) :
    MeasurableSet (s.event E c h α) := by
  change MeasurableSet ({ω | ∀ i ∈ s.hit, ω ∈ arrival E c h α i} ∩
    ({ω | ∀ i ∈ s.miss, ω ∉ arrival E c h α i} ∩
      holding E c h s.holdFrom α s.retain))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (holding_measurable _ _ _ _ _ _))
  · have heq : {ω | ∀ i ∈ s.hit, ω ∈ arrival E c h α i} =
        ⋂ i, ⋂ (_ : i ∈ s.hit), arrival E c h α i := by ext; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      arrival_measurable E c h α i
  · have heq : {ω | ∀ i ∈ s.miss, ω ∉ arrival E c h α i} =
        ⋂ i, ⋂ (_ : i ∈ s.miss), (arrival E c h α i)ᶜ := by ext; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (arrival_measurable E c h α i).compl

/-- A history has one acquired trace and one positive-price entrance.
The conditional read is the intersection of every alternative physical
probe/return event, coupled on the same original Brownian ground. -/
def JointNativeBattery {I V : Type*} [Fintype V] [Inhabited V]
    (P : Parameters) (program : I → BlockProgram N) (D : V → Calendar N)
    (spec : I → V → ReadSpec N) (H : ℝ≥0) (α ε : ℝ) : Prop :=
  ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
    ∀ (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (ι : I),
    let p := program ι
    let c : ℝ≥0 := ⟨(blockTime p.duration p.length+1)/(m : ℝ), div_nonneg
      (by linarith [blockTime_nonneg p.duration p.durations_nonnegative p.length])
      (by exact_mod_cast hm.le)⟩
    let E := fun v ↦ ((D v).delayed c).experiment (by omega) (P.withGain m hm) e he G hG (c+H)
    let r := p.trace P m hm
    let z := blankState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length) r
    let A := entrance (E default) c z δ
    (∀ i, r i ∈ Icc 0 1) ∧ 0 < G.μ.real A ∧
      1-ε ≤ G.μ.real (A ∩ ⋂ v, (spec ι v).event (E v) c H α)/G.μ.real A

theorem native_battery_joint {I V : Type*} [Fintype V] [Inhabited V]
    (P : Parameters) (program : I → BlockProgram N) (D : V → Calendar N)
    (spec : I → V → ReadSpec N) (H : ℝ≥0) (α ε : ℝ)
    (hbattery : NativeBattery (Ω := Ω) P (fun j : I × V ↦ program j.1)
      (fun j ↦ D j.2) (fun j ↦ spec j.1 j.2) H α (ε/Fintype.card V)) :
    JointNativeBattery (Ω := Ω) P program D spec H α ε := by
  obtain ⟨m,hm,hm1,e,he,δ,hδ,hall⟩ := hbattery
  refine ⟨m,hm,hm1,e,he,δ,hδ,?_⟩
  intro G hG ι
  let p := program ι
  let c : ℝ≥0 := ⟨(blockTime p.duration p.length+1)/(m : ℝ), div_nonneg
    (by linarith [blockTime_nonneg p.duration p.durations_nonnegative p.length])
    (by exact_mod_cast hm.le)⟩
  let E := fun v ↦ ((D v).delayed c).experiment (by omega) (P.withGain m hm) e he G hG (c+H)
  let r := p.trace P m hm
  let z := blankState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length) r
  let A := fun v ↦ entrance (E v) c z δ
  let B := fun v ↦ (spec ι v).event (E v) c H α
  have hv (v : V) : (∀ i, r i ∈ Icc 0 1) ∧ 0 < G.μ.real (A v) ∧
      1-ε/Fintype.card V ≤ G.μ.real (A v ∩ B v)/G.μ.real (A v) := by
    obtain ⟨r',hr',htrace,hpos,hprob⟩ := hall G hG (ι,v)
    change r' = r at htrace
    subst r'
    exact ⟨hr',hpos,hprob⟩
  let := G.probability
  have hae (v : V) : A v =ᵐ[G.μ] A default :=
    delayed_entrance_eq (D v) (D default) (by omega) (P.withGain m hm) he G hG c H z δ
  have hmass (v : V) : G.μ.real (A v) = G.μ.real (A default) :=
    congrArg ENNReal.toReal (measure_congr (hae v))
  have hinter (v : V) : G.μ.real (A v ∩ B v) = G.μ.real (A default ∩ B v) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae v] with ω hω
    exact congrArg (fun q : Prop ↦ q ∧ ω ∈ B v) hω
  refine ⟨(hv default).1,(hv default).2.1,?_⟩
  have hcond := conditional_finite_inter G.μ (A default) B
    (fun v ↦ ReadSpec.event_measurable _ _ _ _ _) (hv default).2.1 (fun v ↦ by
      simpa only [hmass v,hinter v] using (hv v).2.2)
  have hc : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  simpa only [mul_div_cancel₀ _ hc] using hcond

end
end MindFormal.AstraCarried
