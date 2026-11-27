import MindFormal.Example.A640Arithmetic.HistoryControlFields
import MindFormal.Example.A640Arithmetic.HistoryNative

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Arithmetic.History
noncomputable section
open Set MeasureTheory TaskPreparations
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

namespace Corridor
variable {G : PhysicalGlobalData 8 2 Unit Unit} (C : Corridor G false)
include C

theorem control_target_error {t : ℝ} (ht : t∈Ioc (0:ℝ) 10)
    (hbox : ControlBox (mindActivity (G.state (101+t)))) (i : Fin 8) :
    |G.target i (101+t)-normalizedTarget 10 (1/100)
      (queryRaw false (mindActivity (G.state (101+t)))) i| ≤ 10000*rootTiny := by
  rw [C.target]
  exact normalized_error _ _ (by norm_num [rootTiny]) (by norm_num [rootTiny])
    hbox.raw_bounds (by linarith [hbox.pool_bounds.1])
      (fun j ↦ C.query_raw_error ⟨by linarith [ht.1],by linarith [ht.2]⟩ j) i

theorem control_targets {t : ℝ} (ht : t∈Ioc (0:ℝ) 10)
    (hbox : ControlBox (mindActivity (G.state (101+t)))) :
    (1/10-1/2000000 ≤ G.target 0 (101+t) ∧ G.target 0 (101+t) ≤ 13/100) ∧
      G.target 1 (101+t) ≤ 13/100 ∧ G.target 2 (101+t) ≤ 17/500 ∧
      G.target 4 (101+t) ≤ 29/250 ∧ 18597/100000 ≤ G.target 3 (101+t) := by
  have hb := hbox.targets
  have h0 := abs_le.mp (C.control_target_error ht hbox 0)
  have h1 := abs_le.mp (C.control_target_error ht hbox 1)
  have h2 := abs_le.mp (C.control_target_error ht hbox 2)
  have h3 := abs_le.mp (C.control_target_error ht hbox 3)
  have h4 := abs_le.mp (C.control_target_error ht hbox 4)
  have he : 10000*rootTiny < 1/1000000 := by norm_num [rootTiny]
  have he' : 10000*rootTiny < 1/2000000 := by norm_num [rootTiny]
  exact ⟨⟨by linarith [hb.1.1,h0.1],by linarith [hb.1.2,h0.2]⟩,
    by linarith [hb.2.1,h1.2],by linarith [hb.2.2.1,h2.2],
    by linarith [hb.2.2.2.1,h4.2],by linarith [hb.2.2.2.2,h3.1]⟩

end Corridor
end
end MindFormal.A640Arithmetic.History
