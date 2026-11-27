import MindFormal.Run.PhysicalCoupledUniqueness
import MindFormal.Run.PhysicalGlobalPath
import MindFormal.Run.PhysicalGlobalEquations

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def linearPath (L : MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ)
    (p : C(HorizonTime H, MindState (Fin N) n T Λ)) :
    C(HorizonTime H, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ L (p t), L.continuous.comp p.continuous⟩

def linearCandidate (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N)
    (L : MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ)
    (physical : ∀ s, PhysicalMindState s → PhysicalMindState (L s)) :
    C(HorizonTime H, PhysicalState N n T Λ) :=
  ⟨fun t ↦ ⟨L (D.response h t), physical _ ((physical_response_spec D h).2.1 t)⟩,
    (L.continuous.comp (D.response h).continuous).subtype_mk _⟩

/-- Fixed-history uniqueness can be used with any linear symmetry of
the full drift, original additive driver and ordinary zero-floor map.
The hypotheses concern primitive coefficients and their actual inputs;
no symmetry of the solved state or desired event is supplied. -/
theorem linear_candidate_fixed (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N)
    (L : MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ)
    (physical : ∀ s, PhysicalMindState s → PhysicalMindState (L s))
    (reflection : ∀ p : C(HorizonTime H, MindState (Fin N) n T Λ),
      productReflection mindFloor (linearPath L p) =
        linearPath L (productReflection mindFloor p))
    (hs : L D.start.val = D.start.val) (hw : ∀ t, L (D.driver t) = D.driver t)
    (equivariant : ∀ t ∈ Icc 0 H, ∀ s,
      assembledDrift D.data (D.world.input (h false).val t)
        (historyPulse (D.pause true) (h true).val t) (L s) =
      L (assembledDrift D.data (D.world.input (h false).val t)
        (historyPulse (D.pause true) (h true).val t) s)) :
    PhysicalFixedSolution D.horizon_nonneg D.data (D.world.input (h false).val)
      (historyPulse (D.pause true) (h true).val) D.start.val D.driver
        (physicalPathValue (linearCandidate D h L physical)) := by
  let f₀ := fun t ↦ assembledDrift D.data (D.world.input (h false).val t)
    (historyPulse (D.pause true) (h true).val t)
    ((D.response h).IccExtend D.horizon_nonneg t)
  let f₁ := fun t ↦ assembledDrift D.data (D.world.input (h false).val t)
    (historyPulse (D.pause true) (h true).val t)
    ((physicalPathValue (linearCandidate D h L physical)).IccExtend D.horizon_nonneg t)
  have hi₀ : IntervalIntegrable f₀ volume 0 H := (physical_response_spec D h).2.2.choose
  have hf (t : ℝ) (ht : t ∈ Icc 0 H) : f₁ t = L (f₀ t) :=
    equivariant t ht _
  have hi₁ : IntervalIntegrable f₁ volume 0 H := by
    apply (show IntervalIntegrable (fun t ↦ L (f₀ t)) volume 0 H from
      ⟨L.integrable_comp hi₀.1, L.integrable_comp hi₀.2⟩).congr
    intro t ht
    rw [uIoc_of_le D.horizon_nonneg] at ht
    exact (hf t ⟨ht.1.le, ht.2⟩).symm
  let free := forcingInput D.horizon_nonneg f₁ hi₁ D.start.val D.driver
  have hfree : free = linearPath L (D.freePath h) := by
    apply ContinuousMap.ext
    intro t
    have hsub : uIcc 0 (t:ℝ) ⊆ uIcc 0 H := by
      rw [uIcc_of_le t.property.1, uIcc_of_le D.horizon_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2
    have he : (∫ s in (0:ℝ)..(t:ℝ), f₁ s) = L (∫ s in (0:ℝ)..(t:ℝ), f₀ s) := by
      rw [← L.intervalIntegral_comp_comm (hi₀.mono_set hsub)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.property.1] at hs
      exact hf s ⟨hs.1, hs.2.trans t.property.2⟩
    change D.start.val + (∫ s in (0:ℝ)..(t:ℝ), f₁ s) + D.driver t =
      L (D.start.val + (∫ s in (0:ℝ)..(t:ℝ), f₀ s) + D.driver t)
    rw [he, map_add, map_add, hs, hw]
  refine ⟨?_, fun t ↦ (linearCandidate D h L physical t).property, hi₁, ?_⟩
  · change L (D.response h ⟨0, le_rfl, D.horizon_nonneg⟩) = _
    rw [(physical_response_spec D h).1, hs]
  · change productReflection mindFloor free = _
    rw [hfree, reflection, physical_response_reflected]
    rfl

/-- A full primitive linear symmetry holds along the constructed global
path at every time on the requested horizon. Native IV/V and causal returns
are the actual coupled histories used in the uniqueness argument. -/
theorem linear_global_symmetry (R : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (L : MindState (Fin N) n T Λ →L[ℝ] MindState (Fin N) n T Λ)
    (physical : ∀ s, PhysicalMindState s → PhysicalMindState (L s))
    (reflection : ∀ p : C(HorizonTime (H:ℝ), MindState (Fin N) n T Λ),
      productReflection mindFloor (linearPath L p) =
        linearPath L (productReflection mindFloor p))
    (hs : L R.start.val = R.start.val) (hw : ∀ t ≤ H, L (R.driver t) = R.driver t)
    (equivariant : ∀ t ∈ Icc (0:ℝ) H, ∀ s,
      assembledDrift R.data (R.input t) (R.pulse t) (L s) =
        L (assembledDrift R.data (R.input t) (R.pulse t) s)) :
    ∀ t ∈ Icc (0:ℝ) H, L (R.state t) = R.state t := by
  let D := R.toFinite H
  let h := D.coupledHistory
  have hf := linear_candidate_fixed D h L physical reflection hs (fun t ↦
    hw ⟨t, t.property.1⟩ t.property.2) (by
      intro t ht s
      have hq : historyPulse (D.pause true) (h true).val t = R.pulse t :=
        funext fun i ↦ (physicalGlobal_pulse_eq R H t ht i).symm
      rw [← physicalGlobal_input_eq R H t ht, hq]
      exact equivariant t ht s)
  have he := physical_candidate_response D (linearCandidate D h L physical) h hf
  intro t ht
  have hp := congrArg (fun x : C(HorizonTime (H:ℝ), PhysicalState N n T Λ) ↦
    (x ⟨t,ht⟩).val) he
  have hz : R.state t = (D.response h) ⟨t,ht⟩ :=
    (physicalGlobal_state_eq R H t ht).trans (Set.IccExtend_val H.property _ ⟨t,ht⟩)
  rw [hz]
  exact hp

end
end MindFormal.CompanionTransactions
