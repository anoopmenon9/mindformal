import MindFormal.Example.A699Shared.PricedSeedReads
import MindFormal.Example.A699Shared.BinaryReadConfidence
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- One native family realizes a strict recipient-arrival comparison
between its two acquired histories. Every seed carries the full II bank
and computed D4 trace. Its positive price uses the original innovations;
the arrival bound conditions on the full history at its own cut, and the
joint read retains the first aware whole in the high arm. For ε<1/2 the
accepted and rejected conditional chances are strictly separated. -/
def PricedBinarySeed (P : Parameters) (program : Bool → BlockProgram N)
    (htotal : ∀ b, 0 < blockTime (program b).duration (program b).length)
    (accepted : Bool → Bool) (recipient first : Fin N) (H : ℝ≥0) (α ε : ℝ) : Prop :=
  ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
    ∀ (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (b : Bool),
    ∃ (r : Fin N → ℝ) (hr : ∀ i, r i ∈ Icc 0 1),
    let p := program b
    let c : ℝ≥0 := ⟨blockTime p.duration p.length/(m : ℝ),
      div_nonneg (htotal b).le (by exact_mod_cast hm.le)⟩
    let C := Calendar.constant (0 : Fin N → ℝ) (fun _ ↦ le_rfl)
    let E := (C.delayed c).experiment (by omega) (P.withGain m hm) e he G hG (c+H)
    let z := seedState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length)
      p.lastActivity r
    let A := entrance E c z δ
    r = p.endpointTrace P m hm ∧
      PricedEntrance (C.delayed c) (by omega) (P.withGain m hm) he G hG c (c+H) z δ ∧
      0 < G.μ.real A ∧
      (∀ F : Set Ω, MeasurableSet[G.filtration c] F → F ≤ᵐ[G.μ] A → 0 < G.μ.real F →
        1-ε ≤ G.μ.real (F ∩ (binarySeedRead (accepted b) b recipient first).event E c H
          α)/G.μ.real F) ∧
      (∀ᵐ ω ∂G.μ, ω ∈ A →
        (accepted b=true → 1-ε ≤ conditionalProbability G.μ (G.filtration c)
          (arrival E c H α recipient) ω) ∧
        (accepted b=false → conditionalProbability G.μ (G.filtration c)
          (arrival E c H α recipient) ω ≤ ε))

theorem priced_binary_seed_of_battery (P : Parameters) (program : Bool → BlockProgram N)
    (htotal : ∀ b, 0 < blockTime (program b).duration (program b).length)
    (accepted : Bool → Bool) (recipient first : Fin N) (H : ℝ≥0) (α ε : ℝ)
    (hb : PricedSeedNativeBattery (Ω := Ω) P program htotal
      (fun _ ↦ Calendar.constant 0 (fun _ ↦ le_rfl))
      (fun b ↦ binarySeedRead (accepted b) b recipient first) H α ε) :
    PricedBinarySeed (Ω := Ω) P program htotal accepted recipient first H α ε := by
  obtain ⟨m,hm,hm1,e,he,δ,hδ,hall⟩ := hb
  refine ⟨m,hm,hm1,e,he,δ,hδ,?_⟩
  intro G hG b
  obtain ⟨r,hr,htrace,hpaid,hpos,hprob⟩ := hall G hG b
  refine ⟨r,hr,htrace,hpaid,hpos,hprob,?_⟩
  let := G.probability
  exact conditional_binary_read_confidence G.μ
    ⟨G.filtration _,G.filtration.le _⟩ (entrance_known _ _ _ _) _ _ _ _ _ _ _ _ _ hprob

theorem binary_chance_gap {ε p q : ℝ} (hε : ε < 1 / 2)
    (hp : 1 - ε ≤ p) (hq : q ≤ ε) : 0 < 1 - 2 * ε ∧ 1 - 2 * ε ≤ p - q ∧ q < p := by
  constructor
  · linarith
  constructor <;> linarith

end
end MindFormal.A699Shared
