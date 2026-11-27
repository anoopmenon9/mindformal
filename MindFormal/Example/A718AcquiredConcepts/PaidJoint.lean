/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/
import MindFormal.Example.A699Shared.PricedBatteryUnion

/-! One acquired history pays a simultaneous finite read and its joint-event price. -/

namespace MindFormal.A718AcquiredConcepts
noncomputable section
open Set MeasureTheory AstraCarried A699Shared
open scoped NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def PaidJointNative {I V : Type*} [Fintype V] [Inhabited V]
    (P : Parameters) (program : I → BlockProgram N) (D : V → Calendar N)
    (spec : I → V → ReadSpec N) (H : ℝ≥0) (α ε : ℝ) : Prop :=
  ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
    ∀ (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (ι : I),
    let p := program ι
    let c : ℝ≥0 := ⟨(blockTime p.duration p.length + 1) / (m : ℝ), div_nonneg
      (by linarith [blockTime_nonneg p.duration p.durations_nonnegative p.length])
      (by exact_mod_cast hm.le)⟩
    let E := fun v ↦ ((D v).delayed c).experiment (by omega) (P.withGain m hm) e he G hG (c + H)
    let r := p.trace P m hm
    let z := blankState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length) r
    let A := entrance (E default) c z δ
    let B := ⋂ v, (spec ι v).event (E v) c H α
    (∀ i, r i ∈ Icc 0 1) ∧ MeasurableSet[G.filtration c] A ∧
    PricedEntrance ((D default).delayed c) (by omega) (P.withGain m hm) he G hG c (c + H) z δ ∧
    0 < G.μ.real A ∧
    (∀ F : Set Ω, MeasurableSet[G.filtration c] F → F ≤ᵐ[G.μ] A → 0 < G.μ.real F →
      1 - ε ≤ G.μ.real (F ∩ B) / G.μ.real F) ∧
    (∀ v, 0 ≤ (spec ι v).holdFrom → (spec ι v).holdFrom ≤ H →
      ∀ ω ∈ B, ∀ i ∈ (spec ι v).retain,
        α ≤ ⨅ t : Icc (spec ι v).holdFrom (H : ℝ),
          mindActivity (((E v).supportHistory ω).state (c + t)) i) ∧
    ∃ (Q : Preparation (((D default).delayed c).setting
        (by omega) (P.withGain m hm) e he G hG c)) (radius : ℝ),
      0 < radius ∧ Q.clearance + ‖Q.path ⟨c, c.coe_nonneg, le_rfl⟩ - z‖ ≤ δ ∧
      0 < Q.price _ (fun _ ↦ e) radius ∧
      Q.price _ (fun _ ↦ e) radius ≤ G.μ.real A ∧
      1 - ε ≤ G.μ.real (A ∩ B) / G.μ.real A ∧
      (1 - ε) * G.μ.real A ≤ G.μ.real (A ∩ B) ∧
      Q.price _ (fun _ ↦ e) radius * (1 - ε) ≤ G.μ.real (A ∩ B) ∧
      0 < G.μ.real (A ∩ B)

theorem paid_joint_native {I V : Type*} [Fintype V] [Inhabited V]
    (P : Parameters) (program : I → BlockProgram N) (D : V → Calendar N)
    (spec : I → V → ReadSpec N) (H : ℝ≥0) (α ε : ℝ) (hε : ε < 1)
    (hb : JointPricedNativeBattery (Ω := Ω) P program D spec H α ε) :
    PaidJointNative (Ω := Ω) P program D spec H α ε := by
  obtain ⟨m, hm, hm1, e, he, δ, hδ, hall⟩ := hb
  refine ⟨m, hm, hm1, e, he, δ, hδ, ?_⟩
  intro G hG ι p c E r z A B
  let := G.probability
  obtain ⟨hr, hpaid, hpos, hprob⟩ := hall G hG ι
  change 0 < G.μ.real A at hpos
  have hknown : MeasurableSet[G.filtration c] A := entrance_known _ _ _ _
  have hratio : 1 - ε ≤ G.μ.real (A ∩ B) / G.μ.real A :=
    hprob A hknown (Filter.Eventually.of_forall (fun _ ↦ id)) hpos
  have hjoint := (le_div_iff₀ hpos).mp hratio
  refine ⟨hr, hknown, hpaid, hpos, hprob, ?_, ?_⟩
  · intro v hl hlH ω hω i hi
    let : Nonempty (Icc (spec ι v).holdFrom (H : ℝ)) := ⟨⟨H, hlH, le_rfl⟩⟩
    apply le_ciInf
    intro t
    exact (mem_iInter.mp hω v).2.2
      ⟨t, hl.trans t.property.1, t.property.2⟩ t.property.1 i hi
  obtain ⟨Q, hz, radius, hradius, hp, hpA⟩ := hpaid
  change Q.price _ (fun _ ↦ e) radius ≤ G.μ.real A at hpA
  refine ⟨Q, radius, hradius, hz, hp, hpA, hratio, hjoint, ?_, ?_⟩
  · have hpaidread : Q.price _ (fun _ ↦ e) radius * (1 - ε) ≤
        (1 - ε) * G.μ.real A := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hpA (by linarith : 0 ≤ 1 - ε)
    exact hpaidread.trans hjoint
  · exact (mul_pos (by linarith : 0 < 1 - ε) hpos).trans_le hjoint

/-- Retention entails a single pathwise infimum, including both closed endpoints. -/
theorem read_event_infimum {J : Type*} [Fintype J] (s : ReadSpec N)
    (E : StateExperiment Ω N 1 Unit Unit J) (c : ℝ) (H : ℝ≥0) (α : ℝ)
    (hl : 0 ≤ s.holdFrom) (hlH : s.holdFrom ≤ H) {ω : Ω}
    (hω : ω ∈ s.event E c H α) (i : Fin N) (hi : i ∈ s.retain) :
    α ≤ ⨅ t : Icc s.holdFrom (H : ℝ),
      mindActivity ((E.supportHistory ω).state (c + t)) i := by
  let : Nonempty (Icc s.holdFrom (H : ℝ)) := ⟨⟨H, hlH, le_rfl⟩⟩
  apply le_ciInf
  intro t
  exact hω.2.2 ⟨t, hl.trans t.property.1, t.property.2⟩ t.property.1 i hi

end
end MindFormal.A718AcquiredConcepts
