import MindFormal.Run.NativeWriterKernel
import MindFormal.Tools.A617PaperConsumers.Contraction

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def singleColumn (j : Fin N) (k : Fin N) : ℝ := if k = j then 1 else 0

def receivingForcing (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (s : ℝ) : ℝ :=
  G.gain s * ((1 - G.data.β) * actualError G i s + G.data.β * G.x s i) * G.p s j

theorem receiving_forcing_integrable (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (receivingForcing G i j) volume 0 t := by
  have he : ProjectedHistory.forcing G i (singleColumn j) = receivingForcing G i j := by
    funext s
    simp [receivingForcing, ProjectedHistory.forcing, singleColumn]
  rw [ ← he]
  exact ProjectedHistory.forcing_integrable G i (singleColumn j) ht

/-- F1's undivided full II form at an arbitrary actual phase start.
The forcing retains the full error, including its own current relation. -/
theorem receiving_kernel_between (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    let μ := fun s ↦ ProjectedHistory.loss G i (a + s)
    let F := fun s ↦ receivingForcing G i j (a + s)
    let ξ := fun s ↦ G.driver (a + s).toNNReal (.inl (i, j)) -
      G.driver a.toNNReal (.inl (i, j))
    G.W (a + t) i j = doseRetention μ t * G.W a i j +
      (∫ s in (0 : ℝ)..t, doseKernel μ t s * F s) +
        (ξ t - ∫ s in (0 : ℝ)..t, doseKernel μ t s * μ s * ξ s) := by
  simpa only [ProjectedHistory.row, ProjectedHistory.noise, ProjectedHistory.forcing,
    singleColumn, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    receivingForcing] using
    ProjectedHistory.exposure_history_between G i (singleColumn j) ha ht

theorem shifted_integrable {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 (a + t)) :
    IntervalIntegrable (fun s ↦ f (a + s)) volume 0 t := by
  have hsub : IntervalIntegrable f volume a (a + t) := hf.mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht), uIcc_of_le (add_nonneg ha ht)]
    exact Icc_subset_Icc ha le_rfl)
  simpa only [sub_self, add_sub_cancel_left] using hsub.comp_add_left a

/-- The actual source F1 contraction includes the original innovation
increment from the current phase, with no reset at that phase boundary. -/
theorem receiving_band (G : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {a t lo hi b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hβ : 0 ≤ G.data.β) (hgain : ∀ s ∈ Icc a (a + t), 0 ≤ G.gain s)
    (hξ : ∀ s ∈ Icc a (a + t),
      |G.driver s.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤ b)
    (hlo : ∀ s ∈ Icc a (a + t),
      ProjectedHistory.loss G i s * lo ≤ receivingForcing G i j s)
    (hhi : ∀ s ∈ Icc a (a + t),
      receivingForcing G i j s ≤ ProjectedHistory.loss G i s * hi) :
    let R := doseRetention (fun s ↦ ProjectedHistory.loss G i (a + s)) t
    lo + (G.W a i j - lo) * R - 2 * b ≤ G.W (a + t) i j ∧
      G.W (a + t) i j ≤ hi + (G.W a i j - hi) * R + 2 * b := by
  apply scalar_contraction_band (ξ := fun s ↦ G.driver (a + s).toNNReal (.inl (i, j)) -
    G.driver a.toNNReal (.inl (i, j))) ht
    (shifted_integrable ha ht _ (ProjectedHistory.loss_integrable G i (add_nonneg ha ht)))
    (shifted_integrable ha ht _ (receiving_forcing_integrable G i j (add_nonneg ha ht)))
  · intro s hs
    dsimp [ProjectedHistory.loss]
    exact mul_nonneg (hgain (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (mul_nonneg hβ ((G.realPath (a + s)).property.1 i))
  · fun_prop
  · intro s hs
    exact hξ (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    exact hlo (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    exact hhi (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · exact receiving_kernel_between G i j ha ht

end
end MindFormal.A617PaperConsumers
