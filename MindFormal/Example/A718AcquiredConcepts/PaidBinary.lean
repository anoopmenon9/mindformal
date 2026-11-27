/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A699Shared.PricedBinarySeed

/-! Native binary comparisons with their history cuts and joint preparation prices. -/

namespace MindFormal.A718AcquiredConcepts
noncomputable section
open Set MeasureTheory AstraCarried A699Shared
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def binaryCut (program : Bool → BlockProgram N)
    (htotal : ∀ b, 0 < blockTime (program b).duration (program b).length)
    (m : ℚ) (hm : 0 < m) (b : Bool) : ℝ≥0 :=
  ⟨blockTime (program b).duration (program b).length / (m : ℝ),
    div_nonneg (htotal b).le (by exact_mod_cast hm.le)⟩

def binaryView (P : Parameters) (program : Bool → BlockProgram N)
    (htotal : ∀ b, 0 < blockTime (program b).duration (program b).length)
    (m : ℚ) (hm : 0 < m) (e : ℝ) (he : 0 < e)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (b : Bool) :=
  let c := binaryCut program htotal m hm b
  let C := Calendar.constant (0 : Fin N → ℝ) (fun _ ↦ le_rfl)
  (C.delayed c).experiment (by omega) (P.withGain m hm) e he G hG (c + H)

def binaryEntrance (P : Parameters) (program : Bool → BlockProgram N)
    (htotal : ∀ b, 0 < blockTime (program b).duration (program b).length)
    (m : ℚ) (hm : 0 < m) (e : ℝ) (he : 0 < e) (δ : ℝ)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (b : Bool) : Set Ω :=
  let p := program b
  entrance (binaryView P program htotal m hm e he G hG H b)
    (binaryCut program htotal m hm b)
    (seedState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length)
      p.lastActivity (p.endpointTrace P m hm)) δ

def binaryChance (P : Parameters) (program : Bool → BlockProgram N)
    (htotal : ∀ b, 0 < blockTime (program b).duration (program b).length)
    (m : ℚ) (hm : 0 < m) (e : ℝ) (he : 0 < e) (δ : ℝ)
    (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G)
    (recipient : Fin N) (H : ℝ≥0) (α : ℝ) (b : Bool) : ℝ :=
  let A := binaryEntrance P program htotal m hm e he δ G hG H b
  G.μ.real (A ∩ arrival (binaryView P program htotal m hm e he G hG H b)
    (binaryCut program htotal m hm b) H α recipient) / G.μ.real A

/-- The bank, last activity and D4 trace are computed from the finite zero-bank program.
The retained read is conditioned on the complete past, and the very same entrance pays
the joint event. The last inequality compares the two separately prepared native arms. -/
def PaidBinaryNative (P : Parameters) (program : Bool → BlockProgram N)
    (htotal : ∀ b, 0 < blockTime (program b).duration (program b).length)
    (accepted : Bool → Bool) (recipient first : Fin N) (H : ℝ≥0) (α ε : ℝ) : Prop :=
  ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
    ∀ (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G),
    (∀ b : Bool,
      let p := program b
      let c := binaryCut program htotal m hm b
      let C := Calendar.constant (0 : Fin N → ℝ) (fun _ ↦ le_rfl)
      let E := binaryView P program htotal m hm e he G hG H b
      let z := seedState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length)
        p.lastActivity (p.endpointTrace P m hm)
      let A := binaryEntrance P program htotal m hm e he δ G hG H b
      let B := (binarySeedRead (accepted b) b recipient first).event E c H α
      (∀ i, p.endpointTrace P m hm i ∈ Icc 0 1) ∧
      MeasurableSet[G.filtration c] A ∧
      PricedEntrance (C.delayed c) (by omega) (P.withGain m hm) he G hG c (c + H) z δ ∧
      0 < G.μ.real A ∧
      (∀ F : Set Ω, MeasurableSet[G.filtration c] F → F ≤ᵐ[G.μ] A → 0 < G.μ.real F →
        1 - ε ≤ G.μ.real (F ∩ B) / G.μ.real F) ∧
      (∀ᵐ ω ∂G.μ, ω ∈ A →
        (accepted b = true → 1 - ε ≤ conditionalProbability G.μ (G.filtration c)
          (arrival E c H α recipient) ω) ∧
        (accepted b = false → conditionalProbability G.μ (G.filtration c)
          (arrival E c H α recipient) ω ≤ ε)) ∧
      (accepted b = true → 1 - ε ≤ binaryChance P program htotal m hm e he δ G hG
        recipient H α b) ∧
      (accepted b = false → binaryChance P program htotal m hm e he δ G hG
        recipient H α b ≤ ε) ∧
      ∃ (D : Preparation ((C.delayed c).setting
          (by omega) (P.withGain m hm) e he G hG c)) (radius : ℝ),
        0 < radius ∧ D.clearance + ‖D.path ⟨c, c.coe_nonneg, le_rfl⟩ - z‖ ≤ δ ∧
        0 < D.price _ (fun _ ↦ e) radius ∧
        D.price _ (fun _ ↦ e) radius ≤ G.μ.real A ∧
        (1 - ε) * G.μ.real A ≤ G.μ.real (A ∩ B) ∧
        D.price _ (fun _ ↦ e) radius * (1 - ε) ≤ G.μ.real (A ∩ B) ∧
        0 < G.μ.real (A ∩ B)) ∧
    ∀ a : Bool, accepted a = true → accepted (!a) = false →
      0 < 1 - 2 * ε ∧
      1 - 2 * ε ≤ binaryChance P program htotal m hm e he δ G hG recipient H α a -
        binaryChance P program htotal m hm e he δ G hG recipient H α (!a) ∧
      binaryChance P program htotal m hm e he δ G hG recipient H α (!a) <
        binaryChance P program htotal m hm e he δ G hG recipient H α a

theorem paid_binary_native (P : Parameters) (program : Bool → BlockProgram N)
    (htotal : ∀ b, 0 < blockTime (program b).duration (program b).length)
    (accepted : Bool → Bool) (recipient first : Fin N) (H : ℝ≥0) (α ε : ℝ)
    (hε : ε < 1 / 2)
    (hb : PricedBinarySeed (Ω := Ω) P program htotal accepted recipient first H α ε) :
    PaidBinaryNative (Ω := Ω) P program htotal accepted recipient first H α ε := by
  obtain ⟨m, hm, hm1, e, he, δ, hδ, hall⟩ := hb
  refine ⟨m, hm, hm1, e, he, δ, hδ, ?_⟩
  intro G hG
  let := G.probability
  have harms (b : Bool) := hall G hG b
  have hbounds (b : Bool) :
      (accepted b = true → 1 - ε ≤ binaryChance P program htotal m hm e he δ G hG
        recipient H α b) ∧
      (accepted b = false → binaryChance P program htotal m hm e he δ G hG
        recipient H α b ≤ ε) := by
    obtain ⟨r, hr, htrace, hpaid, hpos, hprob, hcond⟩ := harms b
    subst r
    let c := binaryCut program htotal m hm b
    let E := binaryView P program htotal m hm e he G hG H b
    let A := binaryEntrance P program htotal m hm e he δ G hG H b
    change 0 < G.μ.real A at hpos
    have hknown : MeasurableSet[G.filtration c] A := entrance_known _ _ _ _
    have hread := hprob A hknown (Filter.Eventually.of_forall (fun _ ↦ id)) hpos
    have hmass : (1 - ε) * G.μ.real A ≤ G.μ.real
        (A ∩ (binarySeedRead (accepted b) b recipient first).event E c H α) :=
      (le_div_iff₀ hpos).mp hread
    constructor
    · intro ha
      apply (le_div_iff₀ hpos).mpr
      apply hmass.trans
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      rintro ω ⟨hA, hB⟩
      exact ⟨hA, hB.1 recipient (by simp [binarySeedRead, ha])⟩
    · intro ha
      have hdisjoint : Disjoint
          (A ∩ (binarySeedRead (accepted b) b recipient first).event E c H α)
          (A ∩ arrival E c H α recipient) := by
        apply Set.disjoint_left.mpr
        rintro ω ⟨_, hB⟩ ⟨_, hhit⟩
        exact hB.2.1 recipient (by simp [binarySeedRead, ha]) hhit
      have hsum : G.μ.real (A ∩ (binarySeedRead (accepted b) b recipient first).event E c H α) +
          G.μ.real (A ∩ arrival E c H α recipient) ≤ G.μ.real A := by
        rw [← measureReal_union hdisjoint
          ((G.filtration.le c _ hknown).inter (arrival_measurable E c H α recipient))
          (measure_ne_top _ _) (measure_ne_top _ _)]
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        exact measure_mono (by intro ω hω; rcases hω with hω | hω <;> exact hω.1)
      change G.μ.real (A ∩ arrival E c H α recipient) / G.μ.real A ≤ ε
      apply (div_le_iff₀ hpos).mpr
      linarith
  constructor
  · intro b
    obtain ⟨r, hr, htrace, hpaid, hpos, hprob, hcond⟩ := harms b
    subst r
    let c := binaryCut program htotal m hm b
    let E := binaryView P program htotal m hm e he G hG H b
    let A := binaryEntrance P program htotal m hm e he δ G hG H b
    change 0 < G.μ.real A at hpos
    have hknown : MeasurableSet[G.filtration c] A := entrance_known _ _ _ _
    have hread : (1 - ε) * G.μ.real A ≤ G.μ.real
        (A ∩ (binarySeedRead (accepted b) b recipient first).event E c H α) :=
      (le_div_iff₀ hpos).mp
        (hprob A hknown (Filter.Eventually.of_forall (fun _ ↦ id)) hpos)
    refine ⟨hr, hknown, hpaid, hpos, hprob, hcond, (hbounds b).1, (hbounds b).2, ?_⟩
    obtain ⟨D, hz, radius, hradius, hp, hpA⟩ := hpaid
    change D.price _ (fun _ ↦ e) radius ≤ G.μ.real A at hpA
    refine ⟨D, radius, hradius, hz, hp, hpA, hread, ?_, ?_⟩
    · have hpaidread : D.price _ (fun _ ↦ e) radius * (1 - ε) ≤
          (1 - ε) * G.μ.real A := by
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_right hpA (by linarith : 0 ≤ 1 - ε)
      exact hpaidread.trans hread
    · exact (mul_pos (by linarith : 0 < 1 - ε) hpos).trans_le hread
  · intro a ha hb
    exact binary_chance_gap hε ((hbounds a).1 ha) ((hbounds (!a)).2 hb)

end
end MindFormal.A718AcquiredConcepts
