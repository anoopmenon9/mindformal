/-
Copyright (c) 2026 Anoop R. Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anoop R. Menon
-/

import MindFormal.Run.A716RecallConsumers.Coefficients
import MindFormal.Run.CountableContinuationRepair.Native
import MindFormal.Run.CalibrationTransfer.Coordinates
import MindFormal.Tools.A678NativeEncounter.FloorIdentity

/-! The native W/x/r projection retains the complete original equation. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A716RecallConsumers
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open CountableContinuationRepair CalibrationTransfer
open scoped NNReal

abbrev MemoryIndex (C Λ : Type*) := (C × C) ⊕ (C ⊕ (C × Λ))

def memoryIndex {C V Λ : Type*} {n : ℕ} : MemoryIndex C Λ → CoordinateIndex C n V Λ
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr il) => .inr (.inr (.inr il))

def memoryFloor {C Λ : Type*} : MemoryIndex C Λ → Bool
  | .inr (.inl _) => true
  | _ => false

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def memoryState (a : A) (t : ℝ≥0) (ω : Ω) : MemoryIndex (Fin (N a)) (Λ a) → ℝ :=
  E.observed.path a t ω ∘ memoryIndex

def memoryPath (a : A) (H : ℝ≥0) (ω : Ω) :
    C(HorizonTime H, MemoryIndex (Fin (N a)) (Λ a) → ℝ) :=
  projectPath memoryIndex (onHorizon (H := H) (nativePath E a ω))

def memoryWriter (a : A) (ω : Ω) (t : ℝ) : MemoryIndex (Fin (N a)) (Λ a) → ℝ :=
  nativeWriter E a ω t ∘ memoryIndex

structure MemoryGeometry (a : A) (H : ℝ≥0) (ω : Ω) where
  integrable : IntervalIntegrable (memoryWriter E a ω) volume 0 H
  noise : C(HorizonTime H, MemoryIndex (Fin (N a)) (Λ a) → ℝ)
  noise_actual : ∀ t c, noise t c =
    CountableScopeRepair.CompleteProjection.coordinateInnovation E a (memoryIndex c)
      ⟨t, t.property.1⟩ ω
  physical : ∀ t, PhysicalMindState (E.observed.path a t ω)
  equation : reflectedForcing H.coe_nonneg memoryFloor (memoryWriter E a ω) integrable
    (memoryState E a 0 ω) noise = memoryPath E a H ω

theorem memory_geometry [Countable J] (a : A) (H : ℝ≥0)
    (hlo : ∀ c, (E.normal.range a).lower c = if mindFloor c then some 0 else none)
    (hup : ∀ c, (E.normal.range a).upper c = none) :
    ∀ᵐ ω ∂μ, Nonempty (MemoryGeometry E a H ω) := by
  filter_upwards [native_representation E a H, native_geometry E a H]
    with ω hr hg
  obtain ⟨hf, w, p, hw, he⟩ := hr
  let G := Classical.choice hg
  have hw0 : w ⟨0, le_rfl, H.coe_nonneg⟩ = 0 := by
    funext c
    rw [hw]
    change CountableScopeRepair.CompleteProjection.coordinateInnovation E a c 0 ω = (0 : ℝ)
    simpa only [Real.toNNReal_zero] using
      (G.noise_actual c ⟨0, le_rfl, H.coe_nonneg⟩).symm.trans (G.noise_zero c)
  let hp : NormalPath H.coe_nonneg (fun c ↦ if mindFloor c then some 0 else none)
      (fun _ ↦ none) (onHorizon (H := H) (nativePath E a ω)) := {
    lower := p.lower, upper := p.upper
    lower_mono := p.lower_mono, upper_mono := p.upper_mono
    lower_zero := p.lower_zero, upper_zero := p.upper_zero
    lower_range := fun c b hb ↦ p.lower_range c b (by rw [hlo]; exact hb)
    upper_range := fun _ _ hb ↦ by cases hb
    lower_absent := fun c hc ↦ p.lower_absent c (by rw [hlo]; exact hc)
    upper_absent := fun c _ ↦ p.upper_absent c (hup c)
    lower_support := fun c b hb ↦ p.lower_support c b (by rw [hlo]; exact hb)
    upper_support := fun _ _ hb ↦ by cases hb }
  have hpos : ∀ c, mindFloor c = true →
      0 ≤ forcingInput H.coe_nonneg (nativeWriter E a ω) hf
        (E.observed.path a 0 ω) w ⟨0, le_rfl, H.coe_nonneg⟩ c := by
    intro c hc
    have hh := hp.lower_range c 0 (by simp only [hc, ite_true]) ⟨0, le_rfl, H.coe_nonneg⟩
    change 0 ≤ E.observed.path a 0 ω c at hh
    change 0 ≤ E.observed.path a 0 ω c +
      (∫ s in (0 : ℝ)..0, nativeWriter E a ω s) c + w ⟨0, le_rfl, H.coe_nonneg⟩ c
    simpa only [intervalIntegral.integral_same, hw0, Pi.zero_apply, add_zero] using hh
  have hfull := A678NativeEncounter.normal_floor_identity H.coe_nonneg mindFloor
    (forcingInput H.coe_nonneg (nativeWriter E a ω) hf (E.observed.path a 0 ω) w)
    hpos (onHorizon (H := H) (nativePath E a ω)) hp he
  refine ⟨⟨forcing_project_integrable memoryIndex hf, projectPath memoryIndex w,
    fun t c ↦ hw t (memoryIndex c), G.physical, ?_⟩⟩
  have hproj := congrArg (projectPath memoryIndex) hfull
  rw [show productReflection mindFloor
      (forcingInput H.coe_nonneg (nativeWriter E a ω) hf (E.observed.path a 0 ω) w) =
      reflectedForcing H.coe_nonneg mindFloor (nativeWriter E a ω) hf
        (E.observed.path a 0 ω) w from rfl,
    reflectedForcing_project] at hproj
  have hm : mindFloor ∘ (memoryIndex (V := V a) (n := n a)) =
      (memoryFloor : MemoryIndex (Fin (N a)) (Λ a) → Bool) := by
    funext c
    cases c with
    | inl _ => rfl
    | inr c => cases c <;> rfl
  rw [hm] at hproj
  exact hproj

end
end MindFormal.A716RecallConsumers
