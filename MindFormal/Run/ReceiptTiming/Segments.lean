import MindFormal.Run.PhysicalRestart
import MindFormal.Run.PhysicalShift

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set MeasureTheory

def horizonCast {H K : ℝ} {E : Type*} [TopologicalSpace E]
    (h : H=K) (x : C(HorizonTime H,E)) : C(HorizonTime K,E) :=
  ⟨fun t ↦ x ⟨t,by simpa only [h] using t.property⟩,by
    apply x.continuous.comp
    fun_prop⟩

theorem physical_horizon_congr {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H K : ℝ} (h : H=K)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (d : MindDriftData C n T Λ)
    (u q : ℝ → C → ℝ) (start : MindState C n T Λ)
    (w x : C(HorizonTime H,MindState C n T Λ))
    (hx : PhysicalFixedSolution hH d u q start w x) :
    PhysicalFixedSolution hK d u q start (horizonCast h w) (horizonCast h x) := by
  subst K
  have hw : horizonCast rfl w=w := by ext t; rfl
  have hxx : horizonCast rfl x=x := by ext t; rfl
  simpa only [hw,hxx] using hx

theorem physical_input_congr {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H : ℝ} (hH : 0 ≤ H)
    (d : MindDriftData C n T Λ) (u v q : ℝ → C → ℝ)
    (start : MindState C n T Λ) (w x : C(HorizonTime H,MindState C n T Λ))
    (hx : PhysicalFixedSolution hH d u q start w x) (hu : EqOn u v (Icc 0 H)) :
    PhysicalFixedSolution hH d v q start w x := by
  obtain ⟨hx0,hphys,hf,he⟩ := hx
  let f := fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)
  let g := fun t ↦ assembledDrift d (v t) (q t) (x.IccExtend hH t)
  have hfg : EqOn f g (Icc 0 H) := fun t ht ↦ by dsimp only [f,g]; rw [hu ht]
  have hg : IntervalIntegrable g volume 0 H := hf.congr (by
    intro t ht
    rw [uIoc_of_le hH] at ht
    exact hfg ⟨ht.1.le,ht.2⟩)
  refine ⟨hx0,hphys,hg,?_⟩
  exact (reflectedForcing_congr_on hH mindFloor f g hf hg start w hfg).symm.trans he

def intervalTime {H S T : ℝ} (hS : 0 ≤ S) (hST : S+T ≤ H) :
    C(HorizonTime T,HorizonTime H) :=
  ⟨fun t ↦ ⟨S+t,add_nonneg hS t.property.1,by linarith [t.property.2]⟩,by fun_prop⟩

def intervalPath {H S T : ℝ} {E : Type*} [TopologicalSpace E]
    (hS : 0 ≤ S) (hST : S+T ≤ H) (x : C(HorizonTime H,E)) : C(HorizonTime T,E) :=
  x.comp (intervalTime hS hST)

def intervalDriver {H S T : ℝ} {I : Type*} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : S+T ≤ H) (w : C(HorizonTime H,I → ℝ)) : C(HorizonTime T,I → ℝ) :=
  intervalPath hS hST w-ContinuousMap.const _ (w ⟨S,hS,by linarith⟩)

/-- Restriction and restart retain the actual entering state, complete
forcing and all original driver increments on a finite segment. -/
theorem physical_interval {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H S A : ℝ} (hH : 0 ≤ H)
    (hS : 0 ≤ S) (hA : 0 ≤ A) (hSA : S+A ≤ H)
    (d : MindDriftData C n T Λ) (u q : ℝ → C → ℝ)
    (start : MindState C n T Λ) (w x : C(HorizonTime H,MindState C n T Λ))
    (hx : PhysicalFixedSolution hH d u q start w x) :
    PhysicalFixedSolution hA d (fun t ↦ u (S+t)) (fun t ↦ q (S+t))
      (x ⟨S,hS,by linarith⟩) (intervalDriver hS hA hSA w) (intervalPath hS hSA x) := by
  let e : HorizonTime H := ⟨S+A,add_nonneg hS hA,hSA⟩
  let s : HorizonTime (S+A) := ⟨S,hS,by linarith⟩
  have hp := physicalSolution_prefix hH d u q start w x hx e
  have hs := hp.shift s
  have ha : (S+A)-S=A := by ring
  have hr := physical_horizon_congr ha (sub_nonneg.mpr s.property.2) hA d
    (fun t ↦ u (S+t)) (fun t ↦ q (S+t)) ((prefixPath e x) s)
    (shiftDriver s (prefixPath e w)) (shiftPath s (prefixPath e x)) hs
  exact hr

theorem intervalDriver_bound {H S T b : ℝ} {I : Type*} [Fintype I]
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hST : S+T ≤ H)
    (w : C(HorizonTime H,I → ℝ)) (hb : 0 ≤ b) (hw : ‖w‖ ≤ b) :
    ‖intervalDriver hS hT hST w‖ ≤ 2*b := by
  apply (ContinuousMap.norm_le _ (by positivity : (0:ℝ) ≤ 2*b)).mpr
  intro t
  change ‖w (intervalTime hS hST t)-w ⟨S,hS,by linarith⟩‖ ≤ 2*b
  have h₁ := w.norm_coe_le_norm (intervalTime hS hST t)
  have h₂ := w.norm_coe_le_norm (⟨S,hS,by linarith⟩ : HorizonTime H)
  exact (norm_sub_le _ _).trans (by linarith)

end
end MindFormal.ReceiptTiming
