import MindFormal.Run.PhysicalShift
import MindFormal.Run.PhysicalRestart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried
noncomputable section
open Set MeasureTheory

/-- Equality of received input and native pulse on the closed interval
transports the complete fixed-history equation, including its integrability
certificate. All state and driver coordinates are carried unchanged. -/
theorem fixedSolution_input_congr {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ] {H : ℝ} {hH : 0 ≤ H}
    {d : MindDriftData C n T Λ} {u q u' q' : ℝ → C → ℝ}
    {S : MindState C n T Λ} {w x : C(HorizonTime H,MindState C n T Λ)}
    (hx : PhysicalFixedSolution hH d u q S w x)
    (hu : EqOn u u' (Icc 0 H)) (hq : EqOn q q' (Icc 0 H)) :
    PhysicalFixedSolution hH d u' q' S w x := by
  obtain ⟨h₀,hphys,hi,he⟩ := hx
  let f := fun t ↦ assembledDrift d (u t) (q t) (x.IccExtend hH t)
  let g := fun t ↦ assembledDrift d (u' t) (q' t) (x.IccExtend hH t)
  have hfg : EqOn f g (Icc 0 H) := by
    intro t ht
    dsimp only [f,g]
    rw [hu ht,hq ht]
  have hg : IntervalIntegrable g volume 0 H := hi.congr (by
    intro t ht
    rw [uIoc_of_le hH] at ht
    exact hfg ⟨ht.1.le,ht.2⟩)
  exact ⟨h₀,hphys,hg,(reflectedForcing_congr_on hH mindFloor f g hi hg S w hfg).symm.trans he⟩

end
end MindFormal.A595Carried
