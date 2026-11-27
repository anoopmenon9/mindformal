import MindFormal.Example.AstraCarried.FiniteBattery
import MindFormal.Example.AstraCarried.PulseRead

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A declared arrival/rejection and simultaneous retention battery.
The holding interval is part of the observable, not a product of hits. -/
structure ReadSpec (N : ℕ) where
  hit : Finset (Fin N)
  miss : Finset (Fin N)
  retain : Finset (Fin N)
  holdFrom : ℝ

def ReadSpec.event {J : Type*} [Fintype J] (s : ReadSpec N)
    (E : StateExperiment Ω N 1 Unit Unit J) (c h α : ℝ) : Set Ω :=
  {ω | (∀ i ∈ s.hit, ω ∈ arrival E c h α i) ∧
    (∀ i ∈ s.miss, ω ∉ arrival E c h α i) ∧
    ω ∈ holding E c h s.holdFrom α s.retain}

def ReadSpec.margin (s : ReadSpec N) (H : ℝ≥0) (α η : ℝ)
    (y : C(HorizonTime (H : ℝ), CoholdingExample.State N)) : Prop :=
  (∀ i ∈ s.hit, α+η ≤ mindActivity (y ⟨H,H.coe_nonneg,le_rfl⟩) i) ∧
  (∀ t i, i ∈ s.miss → mindActivity (y t) i+η < α) ∧
  (∀ t : HorizonTime (H : ℝ), s.holdFrom ≤ (t : ℝ) →
    ∀ i ∈ s.retain, α+η ≤ mindActivity (y t) i)

theorem ReadSpec.within_event {J : Type*} [Fintype J] (s : ReadSpec N)
    (E : StateExperiment Ω N 1 Unit Unit J) (c α η : ℝ) (H : ℝ≥0)
    (y : C(HorizonTime (H : ℝ), CoholdingExample.State N)) (hm : s.margin H α η y) :
    within E c H y η ⊆ s.event E c H α := by
  intro ω hω
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact arrival_of_within E c H α y η i ⟨⟨H,H.coe_nonneg,le_rfl⟩,hm.1 i hi⟩ hω
  · intro i hi
    exact not_arrival_of_within E c H α y η i (fun t ↦ hm.2.1 t i hi) hω
  · exact holding_of_within E c H s.holdFrom α y η s.retain hm.2.2 hω

/-- Complete native battery conclusion, with one mind's parameters
shared across all finite history/view entries. Each entrance event is
known at its cut and has strictly positive acquired mass. -/
def NativeBattery {I : Type*} (P : Parameters) (program : I → BlockProgram N)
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
    r = p.trace P m hm ∧ 0 < G.μ.real A ∧ 1-ε ≤ G.μ.real (A ∩ (spec ι).event E c H α)/G.μ.real A

theorem native_battery_of_margins {I : Type*} [Finite I] (P : Parameters)
    (hrate : P.rate = 1) (program : I → BlockProgram N) (D : I → Calendar N)
    (spec : I → ReadSpec N) (H : ℝ≥0) (hH : 0 < H) {α η ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hε1 : ε < 1)
    (hmargins : ∀ ι (r : Fin N → ℝ) (hr : ∀ i, r i ∈ Icc 0 1),
      (spec ι).margin H α η (referencePath (D ι) P
        ⟨blankState (blockBank (P.withGain 1 (by norm_num))
          (program ι).level (program ι).duration 0 (program ι).length) r,
          blankState_physical _ r (fun i ↦ (hr i).1)⟩ H)) :
    NativeBattery (Ω := Ω) P program D spec H α ε := by
  obtain ⟨m,hm,hm1,e,he,δ,hδ,hall⟩ :=
    acquired_battery (Ω := Ω) P hrate program D H hH hη hε hε1
  refine ⟨m,hm,hm1,e,he,δ,hδ,?_⟩
  intro G hG ι
  obtain ⟨r,hr,htrace,hpos,hprob⟩ := hall G hG ι
  refine ⟨r,hr,htrace,hpos,?_⟩
  let := G.probability
  apply hprob.trans
  apply div_le_div_of_nonneg_right _ hpos.le
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro ω ⟨hω,hw⟩
  exact ⟨hω,(spec ι).within_event (J := Sources N 1) _ _ α η H _
    (hmargins ι r hr) hw⟩

end
end MindFormal.AstraCarried
