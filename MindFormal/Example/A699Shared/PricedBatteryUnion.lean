import MindFormal.Example.A699Shared.PricedBatteryReads
import MindFormal.Example.AstraCarried.BatteryUnion
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A history has one acquired trace and one positive-price entrance.
The conditional read is the intersection of every alternative physical
probe/return event, coupled on the same original Brownian ground. -/
def JointPricedNativeBattery {I V : Type*} [Fintype V] [Inhabited V]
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
    (∀ i, r i ∈ Icc 0 1) ∧
      PricedEntrance ((D default).delayed c) (by omega) (P.withGain m hm) he G hG c (c+H) z δ ∧
      0 < G.μ.real A ∧
      ∀ F : Set Ω, MeasurableSet[G.filtration c] F →
        F ≤ᵐ[G.μ] A → 0 < G.μ.real F →
        1-ε ≤ G.μ.real (F ∩ ⋂ v, (spec ι v).event (E v) c H α)/G.μ.real F

theorem native_priced_battery_joint {I V : Type*} [Fintype V] [Inhabited V]
    (P : Parameters) (program : I → BlockProgram N) (D : V → Calendar N)
    (spec : I → V → ReadSpec N) (H : ℝ≥0) (α ε : ℝ)
    (hbattery : PricedNativeBattery (Ω := Ω) P (fun j : I × V ↦ program j.1)
      (fun j ↦ D j.2) (fun j ↦ spec j.1 j.2) H α (ε/Fintype.card V)) :
    JointPricedNativeBattery (Ω := Ω) P program D spec H α ε := by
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
  have hv (v : V) : (∀ i, r i ∈ Icc 0 1) ∧
      PricedEntrance ((D v).delayed c) (by omega) (P.withGain m hm) he G hG c (c+H) z δ ∧
      0 < G.μ.real (A v) ∧
      ∀ F : Set Ω, MeasurableSet[G.filtration c] F →
        F ≤ᵐ[G.μ] A v → 0 < G.μ.real F →
        1-ε/Fintype.card V ≤ G.μ.real (F ∩ B v)/G.μ.real F := by
    obtain ⟨r',hr',htrace,hpaid,hpos,hprob⟩ := hall G hG (ι,v)
    change r' = r at htrace
    subst r'
    exact ⟨hr',hpaid,hpos,hprob⟩
  let := G.probability
  have hae (v : V) : A v =ᵐ[G.μ] A default :=
    delayed_entrance_eq (D v) (D default) (by omega) (P.withGain m hm) he G hG c H z δ
  refine ⟨(hv default).1,(hv default).2.1,(hv default).2.2.1,?_⟩
  intro F hF hFA hFpos
  have hcond := conditional_finite_inter G.μ F B
    (fun v ↦ ReadSpec.event_measurable _ _ _ _ _) hFpos (fun v ↦ by
      apply (hv v).2.2.2 F hF _ hFpos
      filter_upwards [hFA,hae v] with ω hFω hvω hω
      exact hvω.mpr (hFω hω))
  have hc : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  simpa only [mul_div_cancel₀ _ hc] using hcond

end
end MindFormal.A699Shared
