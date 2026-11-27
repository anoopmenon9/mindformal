import MindFormal.Example.A699Shared.ReferenceSpeed
import MindFormal.Tools.AstraCarried.FiniteMin
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried Filter Topology
open scoped NNReal
variable {N : ℕ}

set_option maxHeartbeats 1000000 in
-- Uniform continuity of the complete finite pool needs extra elaboration steps.
theorem heldTarget_neighborhood (W : RelationBank N) (U a lo hi : Fin N → ℝ)
    (hlo : ∀ i, lo i < heldTarget W U a i) (hhi : ∀ i, heldTarget W U a i < hi i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (W' : RelationBank N) (x : Fin N → ℝ),
      ‖W'-W‖ < ρ → ‖x-a‖ < ρ → ∀ i, heldTarget W' U x i ∈ Ioo (lo i) (hi i) := by
  have hev : ∀ᶠ p : RelationBank N × (Fin N → ℝ) in 𝓝 (W,a),
      ∀ i, heldTarget p.1 U p.2 i ∈ Ioo (lo i) (hi i) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (heldTarget_joint_continuous U i).continuousAt.eventually
      (Ioo_mem_nhds (hlo i) (hhi i))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨ρ,hρ,?_⟩
  intro W' x hW hx
  have hp : (W',x) ∈ Metric.ball (W,a) ρ := by
    change max (dist W' W) (dist x a) < ρ
    simpa only [dist_eq_norm] using max_lt hW hx
  exact hball hp

/-- One aperture works uniformly for every nearby bank and seeded
activity vector, and every carried nonnegative trace. It is constructed
from the complete-pool target margins and the all-feature speed bound.
Thus a small recipient deficit may be selected after the aperture. -/
theorem uniform_seed_target_window (P : Parameters) (W : RelationBank N)
    (U : Fin N → ℝ) (hU : ∀ i, 0 ≤ U i) (a₀ lo hi : Fin N → ℝ)
    (hlo : ∀ i, lo i < heldTarget W U a₀ i) (hhi : ∀ i, heldTarget W U a₀ i < hi i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℝ≥0, 0 < H ∧
      ∀ (W' : RelationBank N) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
        (_ha1 : ∀ i, a i ≤ 1), ‖W'-W‖ < ρ → ‖a-a₀‖ < ρ/2 →
      ∀ (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i),
      let C := Calendar.constant U hU
      let z : PhysicalState N 1 Unit Unit := ⟨seedState W' a r,seedState_physical W' a r ha hr⟩
      ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (C.reference P z).target i t ∈ Ioo (lo i) (hi i) := by
  obtain ⟨ρ,hρ,hpool⟩ := heldTarget_neighborhood W U a₀ lo hi hlo hhi
  have hν : (0 : ℝ) < P.ν := by exact_mod_cast P.ν_pos
  let H : ℝ≥0 := ⟨ρ/(4*(P.ν : ℝ)),(div_pos hρ (by positivity)).le⟩
  refine ⟨ρ,hρ,H,div_pos hρ (by positivity),?_⟩
  intro W' a ha ha1 hW ha₀ r hr C z t ht i
  have hx := idealActivity_speed P W' U hU a ha ha1 ht.1
  have htime : (P.ν : ℝ)*t ≤ ρ/4 := by
    have h := mul_le_mul_of_nonneg_left ht.2 hν.le
    change (P.ν : ℝ)*t ≤ (P.ν : ℝ)*(ρ/(4*(P.ν : ℝ))) at h
    convert h using 1; field_simp
  have hdist : ‖idealActivity P W' U hU a ha t-a₀‖ < ρ := by
    have htri := dist_triangle (idealActivity P W' U hU a ha t) a a₀
    simp only [dist_eq_norm] at htri
    linarith
  have he : (C.reference P z).target i t = heldTarget W' U (idealActivity P W' U hU a ha t) i := by
    rw [reference_target C P z ht.1]
    change heldTarget W' U (mindActivity ((C.reference P z).state t)) i = _
    rw [reference_activity_trace_global P W' U hU a ha r hr ht.1]
    rfl
  rw [he]
  exact hpool W' _ hW hdist i


/-- A single radius and aperture serve an arbitrary finite family of
seeded comparisons, before the deficit and appended dose are chosen. -/
theorem finite_seed_target_window {I : Type*} [Finite I] (P : Parameters)
    (W : I → RelationBank N) (U : I → Fin N → ℝ) (hU : ∀ k i, 0 ≤ U k i)
    (a₀ lo hi : I → Fin N → ℝ)
    (hlo : ∀ k i, lo k i < heldTarget (W k) (U k) (a₀ k) i)
    (hhi : ∀ k i, heldTarget (W k) (U k) (a₀ k) i < hi k i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℝ≥0, 0 < H ∧
      ∀ k (W' : RelationBank N) (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i)
        (_ha1 : ∀ i, a i ≤ 1), ‖W'-W k‖ < ρ → ‖a-a₀ k‖ < ρ/2 →
      ∀ (r : Fin N → ℝ) (hr : ∀ i, 0 ≤ r i),
      let C := Calendar.constant (U k) (hU k)
      let z : PhysicalState N 1 Unit Unit := ⟨seedState W' a r,seedState_physical W' a r ha hr⟩
      ∀ t ∈ Icc (0 : ℝ) H, ∀ i, (C.reference P z).target i t ∈ Ioo (lo k i) (hi k i) := by
  have hall k := uniform_seed_target_window P (W k) (U k) (hU k) (a₀ k) (lo k) (hi k)
    (hlo k) (hhi k)
  choose ρ hρ H hH hwin using hall
  obtain ⟨s,hs,hsi⟩ := finite_positive_min ρ hρ
  obtain ⟨K,hK,hKi⟩ := finite_positive_min (fun k ↦ (H k : ℝ)) hH
  refine ⟨s,hs,⟨K,hK.le⟩,hK,?_⟩
  intro k W' a ha ha1 hW ha₀ r hr C z t ht i
  apply hwin k W' a ha ha1 (hW.trans_le (hsi k))
    (ha₀.trans_le (div_le_div_of_nonneg_right (hsi k) (by norm_num))) r hr t
    ⟨ht.1,ht.2.trans (hKi k)⟩ i

end
end MindFormal.A699Shared
