import MindFormal.Run.SupportRecords
import MindFormal.Run.ActualWriting
import MindFormal.Equations.BoxCoefficients
import MindFormal.Tools.ForcedCorridor

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The activity/trace/relation projection of the actual complete run.
Values are retained by the complete solver; this projection is used only
for the comparison whose forcing is uniform in those values. -/
namespace MindFormal.A695LogicPaper.NativeCore
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal Topology

abbrev Core (N : ℕ) := (Fin N × Fin N) ⊕ (Fin N ⊕ Fin N)

variable {N : ℕ}

def coreIndex (n : ℕ) : (Core N) → CoordinateIndex (Fin N) n Unit Unit
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr i) => .inr (.inr (.inr (i,())))

def coreState {n : ℕ} (z : MindState (Fin N) n Unit Unit) : (Core N) → ℝ :=
  z ∘ coreIndex n

def coreFloor : (Core N) → Bool
  | .inr (.inl _) => true
  | _ => false

def fillCore (z : (Core N) → ℝ) : MindState (Fin N) 1 Unit Unit
  | .inl ij => z (.inl ij)
  | .inr (.inl i) => z (.inr (.inl i))
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (i,_))) => z (.inr (.inr i))

theorem core_fill (z : (Core N) → ℝ) : coreState (fillCore z) = z := by
  funext k
  rcases k with ij | (i | i) <;> rfl

theorem core_norm {n : ℕ} (z : MindState (Fin N) n Unit Unit) :
    ‖coreState z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro k
  exact norm_le_pi_norm z (coreIndex n k)

theorem fill_norm (z : (Core N) → ℝ) : ‖fillCore z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  rintro (ij | (i | (iba | il)))
  · exact norm_le_pi_norm z (.inl ij)
  · exact norm_le_pi_norm z (.inr (.inl i))
  · exact (by simp [fillCore] : ‖fillCore z (.inr (.inr (.inl iba)))‖ = 0) ▸ norm_nonneg z
  · exact norm_le_pi_norm z (.inr (.inr il.1))

theorem fill_sub (z w : (Core N) → ℝ) : fillCore z-fillCore w = fillCore (z-w) := by
  funext k
  rcases k with ij | (i | (iba | il)) <;> simp [fillCore]

theorem fill_difference (z w : (Core N) → ℝ) : ‖fillCore z-fillCore w‖ ≤ ‖z-w‖ := by
  rw [fill_sub]
  exact fill_norm _

def coreForcing {H : ℝ} {n : ℕ} (D : PhysicalCouplingData H N n Unit Unit)
    (h : ClockHistories N) : ℝ → (Core N) → ℝ :=
  fun t k ↦ assembledDrift D.data (D.world.input (h false).val t)
    (historyPulse (D.pause true) (h true).val t)
    ((D.response h).IccExtend D.horizon_nonneg t) (coreIndex n k)

theorem core_integrable {H : ℝ} {n : ℕ} (D : PhysicalCouplingData H N n Unit Unit)
    (h : ClockHistories N) : IntervalIntegrable (coreForcing D h) volume 0 H :=
  forcing_project_integrable (coreIndex n) (physical_response_spec D h).2.2.choose

theorem core_reflected {H : ℝ} {n : ℕ} (D : PhysicalCouplingData H N n Unit Unit)
    (h : ClockHistories N) :
    reflectedForcing D.horizon_nonneg coreFloor (coreForcing D h) (core_integrable D h)
      (coreState D.start.val) (projectPath (coreIndex n) D.driver) =
        projectPath (coreIndex n) (D.response h) := by
  have he := congrArg (projectPath (coreIndex n)) (physical_response_reflected D h)
  have hp := reflectedForcing_project D.horizon_nonneg (coreIndex n) mindFloor
    _ (physical_response_spec D h).2.2.choose D.start.val D.driver
  have hm : mindFloor ∘ coreIndex (N := N) n = coreFloor := by
    funext k
    rcases k with ij | (i | i) <;> rfl
  unfold coreForcing coreState
  rw [← hm]
  convert hp.symm.trans he using 1

def corePath {n : ℕ} (G : PhysicalGlobalData N n Unit Unit) (H : ℝ≥0) :
    C(HorizonTime (H:ℝ),(Core N) → ℝ) :=
  projectPath (coreIndex n) ((G.toFinite H).response (G.toFinite H).coupledHistory)

theorem corePath_state {n : ℕ} (G : PhysicalGlobalData N n Unit Unit) (H : ℝ≥0)
    (t : HorizonTime (H:ℝ)) : corePath G H t = coreState (G.state t) := by
  have hs : G.state t = (G.toFinite H).response (G.toFinite H).coupledHistory t :=
    (physicalGlobal_state_eq G H t t.property).trans
      (Set.IccExtend_val H.property _ t)
  rw [hs]
  rfl

theorem corePath_zero {n : ℕ} (G : PhysicalGlobalData N n Unit Unit) (H : ℝ≥0) :
    corePath G H ⟨0,le_rfl,H.coe_nonneg⟩ = coreState G.start.val := by
  rw [corePath_state,physicalGlobal_state_zero]

theorem coreForcing_global {n : ℕ} (G : PhysicalGlobalData N n Unit Unit) (H : ℝ≥0)
    (t : HorizonTime (H:ℝ)) :
    coreForcing (G.toFinite H) (G.toFinite H).coupledHistory t =
      coreState (assembledDrift G.data (G.input t) (G.pulse t) (G.state t)) := by
  rw [physicalGlobal_input_eq G H t t.property,
    physicalGlobal_state_eq G H t t.property]
  have hp : G.pulse t = historyPulse (G.pause true)
      ((G.toFinite H).coupledHistory true).val t :=
    funext (physicalGlobal_pulse_eq G H t t.property)
  rw [hp]
  rfl

end
end MindFormal.A695LogicPaper.NativeCore
