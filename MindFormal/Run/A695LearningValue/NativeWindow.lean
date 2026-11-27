import MindFormal.Run.PhysicalShift
import MindFormal.Run.RestartedActivity
import MindFormal.Run.AstraCarried.Continuation

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def reindexPath {H K : ℝ} (e : H = K)
    (x : C(HorizonTime H, MindState (Fin N) n T Λ)) :
    C(HorizonTime K,MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ x ⟨t,by simpa only [e] using t.property⟩,by fun_prop⟩

theorem reindex_solution {H K : ℝ} {hH : 0 ≤ H} (hK : 0 ≤ K) (e : H = K)
    {d : MindDriftData (Fin N) n T Λ} {u q : ℝ → Fin N → ℝ}
    {start : MindState (Fin N) n T Λ}
    {w x : C(HorizonTime H, MindState (Fin N) n T Λ)}
    (hx : PhysicalFixedSolution hH d u q start w x) :
    PhysicalFixedSolution hK d u q start (reindexPath e w) (reindexPath e x) := by
  subst K
  exact hx

def nativeWindowPath (G : PhysicalGlobalData N n T Λ) (a H : ℝ) :
    C(HorizonTime H, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ G.state (a+t),by fun_prop⟩

def nativeWindowDriver (G : PhysicalGlobalData N n T Λ) (a H : ℝ) :
    C(HorizonTime H, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ G.driver (a+(t:ℝ)).toNNReal-G.driver a.toNNReal,by fun_prop⟩

/-- A deterministic cut of the one original native run. All state coordinates,
inputs, focus and original driver increments are carried across the cut. -/
theorem native_window_solution (G : PhysicalGlobalData N n T Λ) {a H : ℝ}
    (ha : 0 ≤ a) (hH : 0 ≤ H) :
    PhysicalFixedSolution hH G.data (fun t ↦ G.input (a+t)) (fun t ↦ G.pulse (a+t))
      (G.state a) (nativeWindowDriver G a H) (nativeWindowPath G a H) := by
  let K : ℝ≥0 := ⟨a+H,add_nonneg ha hH⟩
  let D := G.toFinite K
  let c : HorizonTime (K:ℝ) := ⟨a,ha,by change a ≤ a+H; linarith⟩
  let x := D.response D.coupledHistory
  have hKH : (K:ℝ)-c=H := by change (a+H)-a=H; ring
  have hxe (s : HorizonTime (K:ℝ)) : x s=G.state s := by
    exact ((physicalGlobal_state_eq G K s s.property).trans
      (Set.IccExtend_val K.coe_nonneg x s)).symm
  have hx := reindex_solution hH hKH ((physical_response_spec D D.coupledHistory).shift c)
  have hp : reindexPath hKH (shiftPath c x)=nativeWindowPath G a H := by
    ext t j
    change x (shiftTime c _) j=G.state (a+t) j
    rw [hxe]
    rfl
  have hw : reindexPath hKH (shiftDriver c D.driver)=nativeWindowDriver G a H := by
    ext t j
    change G.driver ⟨a+t,add_nonneg ha t.property.1⟩ j-G.driver ⟨a,ha⟩ j=_
    rw [show (⟨a+t,add_nonneg ha t.property.1⟩ : ℝ≥0)=(a+(t:ℝ)).toNNReal from
      Subtype.ext (Real.coe_toNNReal _ (add_nonneg ha t.property.1)).symm,
      show (⟨a,ha⟩ : ℝ≥0)=a.toNNReal from
        Subtype.ext (Real.coe_toNNReal _ ha).symm]
    rfl
  rw [hp,hw,hxe] at hx
  apply AstraCarried.fixed_solution_congr_on hx
  · intro t ht
    exact (physicalGlobal_input_eq G K (a+t)
      ⟨add_nonneg ha ht.1,by change a+t ≤ a+H; linarith [ht.2]⟩).symm
  · intro t ht
    exact (funext (physicalGlobal_pulse_eq G K (a+t)
      ⟨add_nonneg ha ht.1,by change a+t ≤ a+H; linarith [ht.2]⟩)).symm

end
end MindFormal.A695LearningValue
