import MindFormal.Run.PhysicalGroup
import MindFormal.Tools.DampedHistory
set_option linter.style.header false

namespace MindFormal.FiniteSupport
noncomputable section
open Set MeasureTheory
variable {H : ℝ} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def activity (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N) (i : Fin N)
    (t : ℝ) : ℝ := mindActivity ((D.response h).IccExtend D.horizon_nonneg t) i

def target (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N) (i : Fin N)
    (t : ℝ) : ℝ := normalizedTarget D.data.activity.σ D.data.activity.g
      (assembledInputs D.data (D.world.input (h false).val t)
        (historyPulse (D.pause true) (h true).val t)
        ((D.response h).IccExtend D.horizon_nonneg t)) i

def innovation (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N) (i : Fin N)
    (t : ℝ) : ℝ := mindActivity (D.driver.IccExtend D.horizon_nonneg t) i +
      (D.regulator h).IccExtend D.horizon_nonneg t i

theorem activity_continuous (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N)
    (i : Fin N) : Continuous (activity D h i) := by
  unfold activity mindActivity
  fun_prop

theorem target_integrable (D : PhysicalCouplingData H N n T Λ) (h : ClockHistories N)
    (i : Fin N) : IntervalIntegrable (target D h i) volume 0 H := by
  have hi := (physical_response_spec D h).2.2.choose
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj (.inr (.inl i))
  have hd : IntervalIntegrable (fun t ↦ D.data.activity.ν *
      (target D h i t - activity D h i t)) volume 0 H :=
    ⟨proj.integrable_comp hi.1, proj.integrable_comp hi.2⟩
  have hx : IntervalIntegrable (activity D h i) volume 0 H :=
    (activity_continuous D h i).intervalIntegrable 0 H
  convert (hd.div_const D.data.activity.ν).add hx using 1
  funext t
  field_simp [D.data.activity.ν_pos.ne']
  ring

/-- Exact full-pool support history on a finite original-equation response.
The regulator is the constructed minimal floor push. Native assembly supplies
the histories when this is used for a member of an interacting group. -/
theorem activity_history_additive_floor_corner (D : PhysicalCouplingData H N n T Λ)
    (h : ClockHistories N) (i : Fin N) (t : HorizonTime H) :
    activity D h i t = expConv D.data.activity.ν (activity D h i 0)
      (fun s ↦ target D h i s - innovation D h i s) t + innovation D h i t := by
  have heval (f : C(HorizonTime H, MindState (Fin N) n T Λ)) (s : ℝ)
      (hs : s ∈ Icc 0 H) : f.IccExtend D.horizon_nonneg s = f ⟨s,hs⟩ := by
    exact Set.IccExtend_of_mem _ _ hs
  have hA0 : innovation D h i 0 = 0 := by
    unfold innovation
    rw [heval D.driver 0 ⟨le_rfl,D.horizon_nonneg⟩, D.driver_zero]
    rw [show (D.regulator h).IccExtend D.horizon_nonneg 0 =
      D.regulator h ⟨0,le_rfl,D.horizon_nonneg⟩ from
        Set.IccExtend_of_mem D.horizon_nonneg (D.regulator h) ⟨le_rfl,D.horizon_nonneg⟩]
    simp only [mindActivity, Pi.zero_apply, zero_add, (physical_regulator_properties D h i).1]
  apply damped_history_from_origin D.data.activity.ν_pos t.property.1
  · exact (activity_continuous D h i).continuousOn
  · unfold innovation mindActivity
    exact (by fun_prop : Continuous (fun s ↦ D.driver.IccExtend D.horizon_nonneg s
      (.inr (.inl i)) + (D.regulator h).IccExtend D.horizon_nonneg s i)).continuousOn
  · exact hA0
  · exact (target_integrable D h i).mono_set (by
      rw [uIcc_of_le t.property.1, uIcc_of_le D.horizon_nonneg]
      exact Icc_subset_Icc le_rfl t.property.2)
  · intro s hs
    have hsH : s ∈ Icc 0 H := ⟨hs.1,hs.2.trans t.property.2⟩
    have he := physical_response_activity D h ⟨s,hsH⟩ i
    have hx0 := (physical_response_spec D h).1
    have hreg : (D.regulator h).IccExtend D.horizon_nonneg s = D.regulator h ⟨s,hsH⟩ :=
      Set.IccExtend_of_mem D.horizon_nonneg (D.regulator h) hsH
    simpa only [activity, innovation, target, heval _ s hsH,
      heval _ 0 ⟨le_rfl,D.horizon_nonneg⟩, hx0,
      hreg, add_assoc] using he

end
end MindFormal.FiniteSupport
