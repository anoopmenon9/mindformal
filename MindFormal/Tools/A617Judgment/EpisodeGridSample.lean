import MindFormal.Tools.A617Judgment.EpisodeBins
import MindFormal.Tools.A617Judgment.EpisodeEuler
set_option linter.style.header false

/-! Left samples for the actual half-open clock bins approach each
positive time strictly from the left, including grid endpoints. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BigOperators

def leftSample (H : ℝ) (n : ℕ) (t : ℝ) : ℝ := (binLabel H n t : ℝ)*H/n

theorem leftSample_bounds {H t : ℝ} {n : ℕ} (hn : 0 < n)
    (ht : t ∈ Ioc 0 H) : 0 ≤ leftSample H n t ∧ leftSample H n t < t ∧
      t-leftSample H n t ≤ H/n := by
  have hh := (binLabel_spec hn ht).2
  have hH : 0 ≤ H := ht.1.le.trans ht.2
  have h0 : 0 ≤ leftSample H n t := by unfold leftSample; positivity
  refine ⟨h0,hh.1,?_⟩
  have hw : ((binLabel H n t : ℝ)+1)*H/n = leftSample H n t+H/n := by
    unfold leftSample
    ring
  rw [bin,hw] at hh
  linarith [hh.2]

theorem leftSample_tendsto {H t : ℝ} (ht : t ∈ Ioc 0 H) :
    Tendsto (fun n : ℕ ↦ leftSample H (n+1) t) atTop (𝓝 t) := by
  have hw : Tendsto (fun n : ℕ ↦ H/(n+1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat H).comp (tendsto_add_atTop_nat 1)
  have hl : Tendsto (fun n : ℕ ↦ t-H/(n+1 : ℕ)) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hw
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    linarith [(leftSample_bounds (Nat.succ_pos n) ht).2.2]
  · intro n
    exact (leftSample_bounds (Nat.succ_pos n) ht).2.1.le

theorem leftSample_tendsto_left {H t : ℝ} (ht : t ∈ Ioc 0 H) :
    Tendsto (fun n : ℕ ↦ leftSample H (n+1) t) atTop (𝓝[<] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨leftSample_tendsto ht,Filter.Eventually.of_forall
    (fun n ↦ (leftSample_bounds (Nat.succ_pos n) ht).2.1)⟩

/-- The measurable finite-bin version of a sampled time function. -/
def timeStep (f : ℝ → ℝ) (H : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, (bin H n i).indicator (fun _ ↦ f (Euler.partition H n i.castSucc)) t

theorem timeStep_measurable (f : ℝ → ℝ) (H : ℝ) (n : ℕ) :
    Measurable (timeStep f H n) := by
  exact Finset.measurable_sum _ (fun i _ ↦
    measurable_const.indicator measurableSet_Ioc)

theorem timeStep_eq_sample (f : ℝ → ℝ) {H t : ℝ} (hH : 0 < H)
    {n : ℕ} (hn : 0 < n) (ht : t ∈ Ioc 0 H) :
    timeStep f H n t = f (leftSample H n t) := by
  classical
  have hs := binLabel_spec hn ht
  let j : Fin n := ⟨binLabel H n t,hs.1⟩
  rw [timeStep,Finset.sum_eq_single j]
  · rw [Set.indicator_of_mem hs.2]
    rfl
  · intro k _ hkj
    apply Set.indicator_of_notMem
    intro hk
    have he := bin_unique hH hn hk hs.2
    exact hkj (Fin.ext he)
  · simp

end
end MindFormal.A617Judgment.Episodes.Clock
