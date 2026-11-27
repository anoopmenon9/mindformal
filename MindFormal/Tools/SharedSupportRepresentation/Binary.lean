import Mathlib
set_option linter.style.header false

namespace MindFormal.SharedSupportRepresentation
noncomputable section
open Filter Topology

def binaryShare (L u v : ℝ) : ℝ := u / (L + u + v)
def binaryRatio (u v : ℝ) : ℝ := u / (u + v)
def relativeLoad (L u v : ℝ) : ℝ := L / (u + v)

theorem binary_bounds {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u + v) :
    0 ≤ binaryRatio u v ∧ binaryRatio u v ≤ 1 := by
  exact ⟨div_nonneg hu hs.le, (div_le_one hs).mpr (by linarith)⟩

theorem binary_factor {L u v : ℝ} (hs : u + v ≠ 0) :
    binaryShare L u v = binaryRatio u v / (1 + relativeLoad L u v) := by
  unfold binaryShare binaryRatio relativeLoad
  rw [one_add_div hs, div_div_div_cancel_right₀ hs]
  congr 1
  ring

/-- The exact loss includes zeros: it vanishes at u=0 and is the full
relative-load fraction at v=0. Positive total displayed support is retained. -/
theorem binary_loss {L u v : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 < u + v) :
    binaryRatio u v - binaryShare L u v =
      binaryRatio u v * relativeLoad L u v / (1 + relativeLoad L u v) ∧
    |binaryShare L u v - binaryRatio u v| ≤ relativeLoad L u v ∧
    (u = 0 → binaryShare L u v = 0 ∧ binaryRatio u v = 0) ∧
    (v = 0 → binaryRatio u v = 1) := by
  have hr : 0 ≤ relativeLoad L u v := div_nonneg hL hs.le
  have hp : 0 < 1 + relativeLoad L u v := by linarith
  have hb := binary_bounds hu hv hs
  have he : binaryRatio u v - binaryShare L u v =
      binaryRatio u v * relativeLoad L u v / (1 + relativeLoad L u v) := by
    rw [binary_factor hs.ne']
    field_simp
    ring
  refine ⟨he, ?_, ?_, ?_⟩
  · have hn : 0 ≤ binaryRatio u v - binaryShare L u v :=
      he ▸ div_nonneg (mul_nonneg hb.1 hr) hp.le
    rw [abs_sub_comm, abs_of_nonneg hn, he]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  · intro h
    simp [binaryShare, binaryRatio, h]
  · intro h
    simp [binaryRatio, h, (by simpa [h] using hs : 0 < u).ne']

/-- The floor is positive at every compared instance. Only its ratio to the
displayed support vanishes; u and v may also vary, provided their ratio converges. -/
theorem binary_limit {A : Type*} {f : Filter A} {L u v : A → ℝ} {p : ℝ}
    (hs : ∀ a, 0 < u a + v a)
    (hr : Tendsto (fun a ↦ relativeLoad (L a) (u a) (v a)) f (𝓝 0))
    (hp : Tendsto (fun a ↦ binaryRatio (u a) (v a)) f (𝓝 p)) :
    Tendsto (fun a ↦ binaryShare (L a) (u a) (v a)) f (𝓝 p) := by
  have hd : Tendsto (fun a ↦ 1 + relativeLoad (L a) (u a) (v a)) f (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hr
  have hquot : Tendsto
      (fun a ↦ binaryRatio (u a) (v a) / (1 + relativeLoad (L a) (u a) (v a))) f (𝓝 p) := by
    convert hp.div hd one_ne_zero using 1
    simp
  exact hquot.congr (fun a ↦ (binary_factor (hs a).ne').symm)

end
end MindFormal.SharedSupportRepresentation
