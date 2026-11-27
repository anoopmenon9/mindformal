import MindFormal.Run.A876HistoryRepair.ClockInput
import MindFormal.Equations.A876HistoryRepair.ClockCore

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A876HistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

theorem clockCore_floor : mindFloor ∘ clockCoreIndex = (mindFloor : ClockCoreCoord → Bool) := by
  funext j
  rcases j with ij | (i | (⟨i,b,a⟩ | il)) <;> try rfl
  exact Fin.elim0 b

theorem reflectedForcing_interval_ae {H : ℝ} {I : Type*} [Fintype I]
    (hH : 0 ≤ H) (mask : I → Bool) (f g : ℝ → I → ℝ)
    (hf : IntervalIntegrable f volume 0 H) (hg : IntervalIntegrable g volume 0 H)
    (start : I → ℝ) (w : C(HorizonTime H,I → ℝ))
    (he : ∀ᵐ s ∂volume, s ∈ Icc (0:ℝ) H → f s = g s) :
    reflectedForcing hH mask f hf start w = reflectedForcing hH mask g hg start w := by
  apply congrArg (productReflection mask)
  apply ContinuousMap.ext
  intro t
  change start + (∫ s in (0:ℝ)..(t:ℝ),f s) + w t =
    start + (∫ s in (0:ℝ)..(t:ℝ),g s) + w t
  congr 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he] with s hs hst
  rw [uIoc_of_le t.property.1] at hst
  exact hs ⟨hst.1.le,hst.2.trans t.property.2⟩

def clockCorePath (R : PhysicalGlobalData 2 2 Unit Unit) :
    C(HorizonTime (1:ℝ),MindState (Fin 2) 0 Unit Unit) :=
  projectPath clockCoreIndex ((R.toFinite 1).response (R.toFinite 1).coupledHistory)

theorem clockCorePath_state (R : PhysicalGlobalData 2 2 Unit Unit)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (clockCorePath R).IccExtend (by norm_num) t = clockCore (R.state t) := by
  have hs := physicalGlobal_state_eq R 1 t ht
  have hv := Set.IccExtend_val (1:ℝ≥0).property
    ((R.toFinite 1).response (R.toFinite 1).coupledHistory) ⟨t,ht⟩
  calc
    _ = clockCorePath R ⟨t,ht⟩ := Set.IccExtend_val _ (clockCorePath R) ⟨t,ht⟩
    _ = clockCore (R.state t) := congrArg clockCore (hv.symm.trans hs.symm)

/-- Projection of each actual native run solves one common original
reflected coefficient equation on the comparison window. The original
path, its inputs and its histories are all constructed before projection. -/
theorem clockCorePath_solution (R : PhysicalGlobalData 2 2 Unit Unit)
    (hd : R.data = clockMind.drift) (hs : R.start.val = clockStartValue)
    (he : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 → ∀ i, min (R.input t i) 1 + R.pulse t i = 1) :
    PhysicalFixedSolution (show (0:ℝ) ≤ 1 by norm_num) clockCoreData
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) (clockCore clockStartValue)
      (projectPath clockCoreIndex (R.toFinite 1).driver) (clockCorePath R) := by
  let D := R.toFinite (1:ℝ≥0)
  let x := D.response D.coupledHistory
  let f := fun t ↦ assembledDrift D.data (D.world.input (D.coupledHistory false).val t)
    (historyPulse (D.pause true) (D.coupledHistory true).val t) (x.IccExtend (by norm_num) t)
  let g := fun t ↦ assembledDrift clockCoreData (fun _ ↦ 1) 0
    ((clockCorePath R).IccExtend (by norm_num) t)
  obtain ⟨hx0,hphys,hi,hfix⟩ := physical_response_spec D D.coupledHistory
  have hfi : IntervalIntegrable (fun t j ↦ f t (clockCoreIndex j)) volume 0 1 :=
    forcing_project_integrable clockCoreIndex hi
  have hfg : ∀ᵐ t ∂volume, t ∈ Icc (0:ℝ) 1 →
      (fun j ↦ f t (clockCoreIndex j)) = g t := by
    filter_upwards [he] with t het ht
    have hui := physicalGlobal_input_eq R 1 t ht
    have hqi := funext (physicalGlobal_pulse_eq R 1 t ht)
    have hsi := physicalGlobal_state_eq R 1 t ht
    change R.input t = D.world.input (D.coupledHistory false).val t at hui
    change R.pulse t = historyPulse (D.pause true) (D.coupledHistory true).val t at hqi
    change R.state t = x.IccExtend (by norm_num) t at hsi
    dsimp only [f,g]
    rw [← hsi,← hui,← hqi,clockCorePath_state R t ht]
    change clockCore (assembledDrift R.data (R.input t) (R.pulse t) (R.state t)) = _
    rw [hd]
    exact clockCore_drift _ _ _
      (fun i ↦ (clock_trace_plateau R hd hs t ⟨ht.1,ht.2.trans (by norm_num)⟩ i).1)
      (fun _ ↦ 1) (het ht)
  have hgi : IntervalIntegrable g volume 0 1 := by
    apply hfi.congr_ae
    rw [uIoc_of_le (show (0:ℝ) ≤ 1 by norm_num)]
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [hfg] with t ht hI
    exact ht ⟨hI.1.le,hI.2⟩
  refine ⟨?_,?_,hgi,?_⟩
  · change clockCore (x ⟨0,by norm_num,by norm_num⟩) = _
    rw [hx0]
    exact congrArg clockCore hs
  · intro t
    exact hphys t
  · have hp := congrArg (projectPath clockCoreIndex) hfix
    rw [reflectedForcing_project,clockCore_floor] at hp
    have hc := reflectedForcing_interval_ae (show (0:ℝ) ≤ 1 by norm_num)
      (mindFloor : ClockCoreCoord → Bool) _ _ hfi hgi
      (D.start.val ∘ clockCoreIndex) (projectPath clockCoreIndex D.driver) hfg
    have hstart : D.start.val ∘ clockCoreIndex = clockCore clockStartValue :=
      congrArg clockCore hs
    rw [hstart] at hp hc
    exact hc.symm.trans hp

end
end MindFormal.A876HistoryRepair
