/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Chapters.Ch07Concepts.A718AcquiredConcepts.Parameters
import MindFormal.Chapters.Ch07Concepts.A718AcquiredConcepts.AcquiredHolding
import MindFormal.Chapters.Ch07Concepts.A699Shared.NativeSeedComparisons
import MindFormal.Example.A718AcquiredConcepts.PaidBinary
import MindTag

/-! The complete strict acquired helping, harming and joint-holding witness. -/

namespace MindFormal.A718AcquiredConcepts
noncomputable section
open Set MeasureTheory AstraCarried A699Shared SeedComparisons
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete banks come from zero. The final positive seeding block
is a further full writer map, and its last activity is the declared view. -/
def SeedProgramBinding (P : Parameters) : Prop :=
  blockBank (P.withGain 1 (by norm_num)) helpProgram.level helpProgram.duration 0
    helpProgram.length = helpBank ∧
  blockBank (P.withGain 1 (by norm_num)) harmProgram.level harmProgram.duration 0
    harmProgram.length = harmfulBank ∧
  heldTarget helpBank 0 (helpStart false 0) 1 = 0 ∧
  heldTarget helpBank 0 (helpStart true 0) 1 = 9 / 160 ∧
  heldTarget harmfulBank 0 (harmStart false 0) 2 = 37 / 630 ∧
  heldTarget harmfulBank 0 (harmStart true 0) 2 = 1 / 70 ∧
  heldTarget harmfulBank 0 (harmStart true 0) 0 = 3 / 70 ∧
  ∀ (D : ℝ) (hD : D ∈ Icc (0 : ℝ) (1 / 1000)) (η : ℝ) (hη : 0 < η) (b : Bool),
    let hp := helpSeedProgram b D hD η hη.le
    let bp := harmSeedProgram b D hD η hη.le
    hp.lastActivity = helpStart b D ∧ bp.lastActivity = harmStart b D ∧
    blockBank (P.withGain 1 (by norm_num)) hp.level hp.duration 0 hp.length =
      AstraCarried.heldBank (P.withGain 1 (by norm_num)) (helpStart b D) helpBank η ∧
    blockBank (P.withGain 1 (by norm_num)) bp.level bp.duration 0 bp.length =
      AstraCarried.heldBank (P.withGain 1 (by norm_num)) (harmStart b D) harmfulBank η

theorem seed_program_binding (P : Parameters) : SeedProgramBinding P := by
  refine ⟨help_program_bank P, harm_program_bank P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [heldTarget, normalizedTarget, pool, helpBank, helpStart, Fin.sum_univ_three]
  · norm_num [heldTarget, normalizedTarget, pool, helpBank, helpStart, Fin.sum_univ_three]
  · norm_num [heldTarget, normalizedTarget, pool, harmfulBank,
      ConceptPreparation.harmBank, harmStart, Fin.sum_univ_four]
  · norm_num [heldTarget, normalizedTarget, pool, harmfulBank,
      ConceptPreparation.harmBank, harmStart, Fin.sum_univ_four]
  · norm_num [heldTarget, normalizedTarget, pool, harmfulBank,
      ConceptPreparation.harmBank, harmStart, Fin.sum_univ_four]
  · intro D hD η hη b hp bp
    refine ⟨appendSeed_lastActivity _ _ _ _ _ _ _ hη,
      appendSeed_lastActivity _ _ _ _ _ _ _ hη, ?_, ?_⟩
    · simp only [hp, helpSeedProgram, appendSeed_bank, help_program_bank]
    · simp only [bp, harmSeedProgram, appendSeed_bank, harm_program_bank]

def StrictHelpingFamily (P : Parameters) : Prop :=
  ∃ (D : ℝ) (hD : D ∈ Ioo (0 : ℝ) (1 / 1000)) (η : ℝ) (hη : 0 < η),
    ∃ H : ℝ≥0, 0 < H ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      PaidBinaryNative (Ω := Ω) (withAwareness P (1 / 50) (by norm_num))
        (fun b ↦ helpSeedProgram b D ⟨hD.1.le, hD.2.le⟩ η hη.le)
        (fun b ↦ helpSeedProgram_total b D _ η hη) id 1 0 H (1 / 50) ε

def StrictHarmingFamily (P : Parameters) : Prop :=
  ∃ (D : ℝ) (hD : D ∈ Ioo (0 : ℝ) (1 / 1000)) (η : ℝ) (hη : 0 < η),
    ∃ H : ℝ≥0, 0 < H ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      PaidBinaryNative (Ω := Ω) (withAwareness P (1 / 50) (by norm_num))
        (fun b ↦ harmSeedProgram b D ⟨hD.1.le, hD.2.le⟩ η hη.le)
        (fun b ↦ harmSeedProgram_total b D _ η hη) (fun b ↦ !b) 2 0 H (1 / 50) ε

/-- 10.10.11; L719. P: constructed CT1 minds from plain zero-bank starts,
ReLU, beta 9/10, pool floor 17/1000, cost 1/10, no primary delivery,
unqualified native focus and original independent positive constant noises.
H: any completed original finite Brownian ground and any positive error
below 1/2 for arrival comparisons (below 1 for joint holding); no acquired
bank, successful preparation or desired chance is supplied. C: complete
mixed-write help/harm programs, computed traces and actual entering views;
accepted arrival chance at least 1-epsilon, rejected chance at most epsilon,
help high-minus-low and harm low-minus-high gaps at least 1-2epsilon>0,
with the high first whole retained even when the second is rejected.
Each past entrance has the explicit CT1 product/energy price and a uniform
full-history read; its joint read has chance at least price*(1-epsilon)>0.
The learned help program additionally supplies native member-to-two-whole
and both whole-to-member return probes at ONE acquired history, with a
common positive interval of simultaneous infimum holding of unfed wholes
0 and 1. The inherited radius-b/2 seed at bar 1/50 and duration 1/10 is
also retained with its own native bank, conditional bound and joint price.
Learning, all original innovations, III, D4 and native causal records continue;
no independent-acquisition, uniform opportunity or physical cap is asserted. -/
@[clause "10.10" 11]
theorem result_10_10_11_L719 :
    SeedProgramBinding witnessParameters ∧
    StrictHelpingFamily (Ω := Ω) witnessParameters ∧
    StrictHarmingFamily (Ω := Ω) witnessParameters ∧
    AcquiredHelpingFamily (Ω := Ω) witnessParameters ∧ PaidSeedHolding (Ω := Ω) := by
  refine ⟨seed_program_binding _, ?_, ?_, acquired_helping_family _ rfl, paid_seed_holding⟩
  · obtain ⟨D, hD, η, hη, H, hH, hall⟩ := native_help (Ω := Ω) witnessParameters rfl
    refine ⟨D, hD, η, hη, H, hH, ?_⟩
    intro ε hε hε2
    exact paid_binary_native _ _ _ _ _ _ _ _ _ hε2 (hall ε hε hε2)
  · obtain ⟨D, hD, η, hη, H, hH, hall⟩ := native_harm (Ω := Ω) witnessParameters rfl
    refine ⟨D, hD, η, hη, H, hH, ?_⟩
    intro ε hε hε2
    exact paid_binary_native _ _ _ _ _ _ _ _ _ hε2 (hall ε hε hε2)

end
end MindFormal.A718AcquiredConcepts
