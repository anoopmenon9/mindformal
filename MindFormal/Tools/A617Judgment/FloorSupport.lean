import MindFormal.Tools.A617Judgment.StoppedEquation
import MindFormal.Tools.GroupsWorld.LocalPush
set_option linter.style.header false

/-! Minimal floor support survives the actual cutoff pasting. This is a
property of constructed regulators, not an extra premise on native consumers. -/
namespace MindFormal.A617Judgment
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld
open scoped NNReal Topology
open ItoFiltration
attribute [local instance] Classical.propDecidable

variable {I : Type*}

structure FloorSupport (mask : I → Bool) (Z K : ℝ≥0 → I → ℝ) (H : ℝ≥0) : Prop where
  zero : K 0 = 0
  absent : ∀ i, mask i = false → ∀ t ≤ H, K t i = 0
  flat : ∀ i, mask i = true → ∀ s t, s ≤ t → t ≤ H →
    (∀ v ∈ Icc s t, 0 < Z v i) → K s i = K t i

namespace FloorSupport
variable {mask : I → Bool} {Z K Z' K' : ℝ≥0 → I → ℝ} {H H' : ℝ≥0}

theorem congr (h : FloorSupport mask Z K H)
    (hz : ∀ t ≤ H, Z' t = Z t) (hk : ∀ t ≤ H, K' t = K t) :
    FloorSupport mask Z' K' H where
  zero := (hk 0 bot_le).trans h.zero
  absent i hi t ht := by rw [hk t ht]; exact h.absent i hi t ht
  flat i hi s t hst ht hp := by
    rw [hk s (hst.trans ht), hk t ht]
    exact h.flat i hi s t hst ht (fun v hv ↦ by
      rw [← hz v (hv.2.trans ht)]; exact hp v hv)

theorem mono (h : FloorSupport mask Z K H) (hH : H' ≤ H) : FloorSupport mask Z K H' where
  zero := h.zero
  absent i hi t ht := h.absent i hi t (ht.trans hH)
  flat i hi s t hst ht hp := h.flat i hi s t hst (ht.trans hH) hp

end FloorSupport

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {T : ℝ≥0} {mask : I → Bool} {x₀ : Ω → I → ℝ}

theorem cutoff_floor_support {c : HSLipschitzCoeff ℱ I J}
    {Z : ℝ≥0 → Ω → I → ℝ}
    (hZ : c.IsSolution (T := T) hB (.floor mask) x₀ Z)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, mask i = true → 0 ≤ x₀ ω i) :
    ∀ᵐ ω ∂μ, FloorSupport mask (fun t ↦ Z t ω) (fun t ↦ hZ.regulator t ω) T := by
  filter_upwards [hZ.2.2.choose_spec, c.continuous_freePath hB x₀ hZ.integrand,
    hZ.initial hstart] with ω he hc hz
  have heq (t : ℝ≥0) : Z t ω = c.solPath hB (.floor mask) x₀ hZ.integrand t ω := he t
  have he0 : Z 0 ω = x₀ ω + hZ.regulator 0 ω := by
    rw [heq 0]
    funext i
    exact (reflectPath_floor_eq T mask hc 0 i).trans (by
      simp only [zero_min, c.freePath_zero hZ.integrand ω]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · funext i
    have h := congrFun he0 i
    rw [hz] at h
    change x₀ ω i = x₀ ω i + hZ.regulator 0 ω i at h
    change hZ.regulator 0 ω i = 0
    linarith
  · intro i hi t _
    change floorPush T mask (fun s ↦ c.freePath hB x₀ hZ.integrand s ω) t i = 0
    simp [floorPush, hc, hi]
  · intro i hi s t hst ht hp
    apply floorPush_flat T mask hc hi hst ht
    intro v hv
    change 0 < c.solPath hB (.floor mask) x₀ hZ.integrand v ω i
    rw [← heq v]
    exact hp v hv

theorem local_floor_support {c : HSLocalCoeff ℱ I J}
    {r : c.Realization hB T (.floor mask) x₀} (L : r.Regulator)
    (hstart : ∀ᵐ ω ∂μ, ∀ i, mask i = true → 0 ≤ x₀ ω i) :
    ∀ᵐ ω ∂μ, FloorSupport mask (fun t ↦ r.path t ω) (fun t ↦ L.path t ω) T := by
  filter_upwards [L.same_as_cutoff,
    ae_all_iff.mpr fun n ↦ cutoff_floor_support (r.solves n) hstart]
    with ω ⟨n, hz, hk⟩ hs
  exact (hs n).congr (fun t _ ↦ hz t) (fun t _ ↦ hk t)

end
end MindFormal.A617Judgment
