import MindFormal.Example.A699Shared.PricedFiniteBattery
import MindFormal.Example.AstraCarried.BatteryReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Complete native battery conclusion, with one mind's parameters
shared across all finite history/view entries. Each entrance event is
known at its cut and has strictly positive acquired mass. -/
def PricedNativeBattery {I : Type*} (P : Parameters) (program : I → BlockProgram N)
    (D : I → Calendar N) (spec : I → ReadSpec N) (H : ℝ≥0) (α ε : ℝ) : Prop :=
  ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
    ∀ (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (ι : I),
    ∃ (r : Fin N → ℝ) (hr : ∀ i, r i ∈ Icc 0 1),
    let p := program ι
    let c : ℝ≥0 := ⟨(blockTime p.duration p.length+1)/(m : ℝ), div_nonneg
      (by linarith [blockTime_nonneg p.duration p.durations_nonnegative p.length])
      (by exact_mod_cast hm.le)⟩
    let E := ((D ι).delayed c).experiment (by omega) (P.withGain m hm) e he G hG (c+H)
    let A := entrance E c
      (blankState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length) r) δ
    r = p.trace P m hm ∧
      PricedEntrance ((D ι).delayed c) (by omega) (P.withGain m hm) he G hG c (c+H)
        (blankState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length) r) δ ∧
      0 < G.μ.real A ∧ ∀ F : Set Ω, MeasurableSet[G.filtration c] F →
        F ≤ᵐ[G.μ] A → 0 < G.μ.real F →
        1-ε ≤ G.μ.real (F ∩ (spec ι).event E c H α)/G.μ.real F

theorem native_priced_battery_of_margins {I : Type*} [Finite I] (P : Parameters)
    (hrate : P.rate = 1) (program : I → BlockProgram N) (D : I → Calendar N)
    (spec : I → ReadSpec N) (H : ℝ≥0) (hH : 0 < H) {α η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hε1 : ε < 1)
    (hmargins : ∀ ι (r : Fin N → ℝ) (hr : ∀ i, r i ∈ Icc 0 1),
      (spec ι).margin H α η (referencePath (D ι) P
        ⟨blankState (blockBank (P.withGain 1 (by norm_num))
          (program ι).level (program ι).duration 0 (program ι).length) r,
          blankState_physical _ r (fun i ↦ (hr i).1)⟩ H)) :
    PricedNativeBattery (Ω := Ω) P program D spec H α ε := by
  obtain ⟨m,hm,hm1,e,he,δ,hδ,hall⟩ :=
    acquired_priced_battery (Ω := Ω) P hrate program D H hH hη hε hε1
  refine ⟨m,hm,hm1,e,he,δ,hδ,?_⟩
  intro G hG ι
  obtain ⟨r,hr,htrace,hpaid,hpos,hprob⟩ := hall G hG ι
  refine ⟨r,hr,htrace,hpaid,hpos,?_⟩
  let := G.probability
  intro F hF hFA hFpos
  apply (hprob F hF hFA hFpos).trans
  apply div_le_div_of_nonneg_right _ hFpos.le
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro ω ⟨hω,hw⟩
  exact ⟨hω,(spec ι).within_event (J := Sources N 1) _ _ α η H _
    (hmargins ι r hr) hw⟩

end
end MindFormal.A699Shared
