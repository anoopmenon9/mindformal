import MindTag
import MindFormal.Chapters.Ch17.A640Standards.HeldPool
import MindFormal.Run.OwnBox
set_option linter.style.header false

namespace MindFormal.A640Standards.ReadObject
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- RM1.16's strict sum over any currently positive targets. The
strict floor keeps the shares of even the whole content set below one. -/
theorem positive_target_sum {C : Type*} [Fintype C] (z : C → ℝ) (S : Finset C)
    {σ g : ℝ} (hσ : 0 < σ) (hz : ∀ i, 0 ≤ z i)
    (active : ∀ i ∈ S, 0 < normalizedTarget σ g z i) :
    (∑ i ∈ S, normalizedTarget σ g z i) < 1 - (S.card : ℝ) * g := by
  have hP := pool_pos σ z hσ hz
  have he (i : C) (hi : i ∈ S) : normalizedTarget σ g z i = z i / pool σ z - g := by
    have hp : 0 < z i / pool σ z - g := by
      simpa only [normalizedTarget, lt_max_iff, lt_self_iff_false, or_false] using active i hi
    exact max_eq_left hp.le
  have hsum : (∑ i ∈ S, z i / pool σ z) < 1 := by
    calc
      _ ≤ ∑ i, z i / pool σ z := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) (fun i _ _ ↦ div_nonneg (hz i) hP.le)
      _ < 1 := by rw [← Finset.sum_div, div_lt_one hP]; unfold pool; linarith
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib]
  simpa only [Finset.sum_const, nsmul_eq_mul] using (sub_lt_sub_right hsum ((S.card : ℝ)*g))

/-- RM1.16: the sum of all targets is at most 1-g, including the
all-inactive case. No bound on delayed/noisy activity is substituted here. -/
theorem total_target_sum {C : Type*} [Fintype C] (z : C → ℝ)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hz : ∀ i, 0 ≤ z i) :
    (∑ i, normalizedTarget σ g z i) ≤ 1 - g := by
  classical
  let S := Finset.univ.filter (fun i ↦ 0 < normalizedTarget σ g z i)
  have he : (∑ i, normalizedTarget σ g z i) = ∑ i ∈ S, normalizedTarget σ g z i := by
    apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
    intro i _ hi
    have hnot : ¬0 < normalizedTarget σ g z i := by simpa [S] using hi
    exact le_antisymm (le_of_not_gt hnot) (le_max_right _ _)
  rw [he]
  by_cases hs : S.Nonempty
  · have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.one_le_card.mpr hs
    have ha := positive_target_sum z S hσ hz (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    nlinarith
  · have hzS := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [hzS, Finset.sum_empty]
    linarith

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The previous budget evaluated at the actual supports of the
original physical run, at every time. -/
theorem target_sum_own (G : PhysicalGlobalData N n T Λ) (t : ℝ) :
    (∑ i, G.target i t) ≤ 1 - G.data.activity.g :=
  total_target_sum _ G.data.activity.σ_pos G.data.activity.g_pos.le
    G.data.activity.g_lt_one.le (fun _ ↦ G.data.transform.nonneg _)

/-- Summing the actual target convolutions retains the discounted
initial total and the finite rising fraction, without a per-port cap. -/
theorem convolution_sum_own (G : PhysicalGlobalData N n T Λ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, G.targetConv i t) ≤
      Real.exp (-G.data.activity.ν * t) * (∑ i, G.x 0 i) +
        HeldPool.rise G.data.activity.ν t * (1-G.data.activity.g) := by
  let ν := G.data.activity.ν
  have hi (i : Fin N) : IntervalIntegrable
      (fun s ↦ Real.exp (-ν * (t-s)) * G.target i s) volume 0 t :=
    (G.target_integrable i ht).continuousOn_mul (by fun_prop)
  have hsum : (∑ i, G.targetConv i t) =
      expConv ν (∑ i, G.x 0 i) (fun s ↦ ∑ i, G.target i s) t := by
    simp_rw [PhysicalGlobalData.targetConv, expConv_eq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← intervalIntegral.integral_finsetSum (fun i _ ↦ hi i)]
    simp_rw [Finset.mul_sum]
    rfl
  have hTi : IntervalIntegrable (fun s ↦ ∑ i, G.target i s) volume 0 t := by
    convert IntervalIntegrable.sum Finset.univ (fun i _ ↦ G.target_integrable i ht) using 1
    ext s
    simp
  have hmono := expConv_mono G.data.activity.ν_pos ht (le_refl (∑ i, G.x 0 i)) hTi
    (intervalIntegrable_const (c := 1-G.data.activity.g)) (fun s _ ↦ target_sum_own G s)
  rw [hsum]
  apply hmono.trans_eq
  rw [expConv_eq, intervalIntegral.integral_mul_const]
  have hk := expKernel_integral G.data.activity.ν_pos t
  unfold HeldPool.rise
  dsimp [ν] at *
  rw [← mul_assoc, hk]

/-- RM1.16 on any realization of the original own-noise run.
The reflected comparison charges exactly twice each excursion allowance. -/
theorem activity_sum_own (G : PhysicalGlobalData N n T Λ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) (b : Fin N → ℝ)
    (noise : ∀ i s, s ∈ Icc 0 H → |G.driver s.toNNReal (.inr (.inl i))| ≤ b i) :
    (∑ i, G.x t i) ≤ Real.exp (-G.data.activity.ν*t) * (∑ i, G.x 0 i) +
      HeldPool.rise G.data.activity.ν t * (1-G.data.activity.g) + 2 * ∑ i, b i := by
  have hs : (∑ i, G.x t i) ≤ ∑ i, (G.targetConv i t + 2*b i) := by
    apply Finset.sum_le_sum
    intro i _
    have ha := (abs_le.mp (G.activity_near_targetConv i (fun s hs ↦ noise i s hs) t ht)).2
    change G.x t i - G.targetConv i t ≤ 2*b i at ha
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  linarith [convolution_sum_own G ht.1]

/-- The simultaneous aware count times its bar is bounded by the
same realized activity total; no assumption of balance is made. -/
theorem aware_count_own (G : PhysicalGlobalData N n T Λ) (t α : ℝ) :
    ((Finset.univ.filter (fun i ↦ α ≤ G.x t i)).card : ℝ) * α ≤ ∑ i, G.x t i := by
  classical
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i ↦ α ≤ G.x t i), α := by simp
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ α ≤ G.x t i), G.x t i :=
      Finset.sum_le_sum (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ ↦ (G.realPath t).property.1 i)

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- RM1.16's probability statement: OwnBox constructs a joint event
from coefficient bounds on every mode and history. All times share its
one failure bill and the stronger reflected charge 2 sum b. -/
theorem budget_event (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (B : OwnBox E H) (hH : H ≤ E.horizon) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ∈ Icc (0 : ℝ) H,
      (∑ i, (E.supportHistory ω).x t i) ≤
        Real.exp (-E.mind.drift.activity.ν*t) * (∑ i, (E.supportHistory ω).x 0 i) +
        HeldPool.rise E.mind.drift.activity.ν t * (1-E.mind.drift.activity.g) +
        2 * ∑ i, B.allowance (.inr (.inl i)) := by
  obtain ⟨good,hm,_,hp,hg⟩ := B.event hH
  exact ⟨good,hm,hp,fun ω hω t ht ↦ activity_sum_own (E.supportHistory ω) ht
    (fun i ↦ B.allowance (.inr (.inl i))) (fun i s hs ↦ ((hg ω hω).2 s hs).2 _ |>.le)⟩

/-- The normalization part of UO1.11: from zero activities the unit-one
atom normalization event
has probability at most the computed failure, with the strict g/2 deficit
on one simultaneous certificate event for every subset of atoms. -/
theorem normalization_deficit (E : StateExperiment Ω N n T Λ J) {H : ℝ≥0}
    (B : OwnBox E H) (hH : H ≤ E.horizon)
    (zero : ∀ ω i, (E.supportHistory ω).x 0 i = 0)
    (small : 2 * ∑ i, B.allowance (.inr (.inl i)) < E.mind.drift.activity.g / 2) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1-B.errorProbability ≤ E.ground.μ.real good ∧
      (∀ ω ∈ good, ∀ atoms : Finset (Fin N),
        (∑ i ∈ atoms, (E.supportHistory ω).x H i) < 1-E.mind.drift.activity.g/2) ∧
      ∀ atoms : Finset (Fin N),
        E.ground.μ.real {ω | (∑ i ∈ atoms, (E.supportHistory ω).x H i) = 1} ≤
          B.errorProbability := by
  have : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨good,hm,hp,hg⟩ := budget_event E B hH
  have hdef (ω : Ω) (hω : ω ∈ good) (atoms : Finset (Fin N)) :
      (∑ i ∈ atoms, (E.supportHistory ω).x H i) < 1-E.mind.drift.activity.g/2 := by
    have ha := hg ω hω H ⟨H.coe_nonneg,le_rfl⟩
    simp only [zero, Finset.sum_const_zero, mul_zero, zero_add] at ha
    have he := Real.exp_pos (-E.mind.drift.activity.ν * H)
    have hg1 := E.mind.drift.activity.g_lt_one
    have hs : (∑ i ∈ atoms, (E.supportHistory ω).x H i) ≤
        ∑ i, (E.supportHistory ω).x H i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ atoms)
        (fun i _ _ ↦ ((E.supportHistory ω).realPath H).property.1 i)
    unfold HeldPool.rise at ha
    nlinarith
  refine ⟨good,hm,hp,hdef,fun atoms ↦ ?_⟩
  have hsub : {ω | (∑ i ∈ atoms, (E.supportHistory ω).x H i) = 1} ⊆ goodᶜ := by
    intro ω he hω
    have h := hdef ω hω atoms
    have hg0 := E.mind.drift.activity.g_pos
    change (∑ i ∈ atoms, (E.supportHistory ω).x H i) = 1 at he
    linarith
  have hc := probReal_add_probReal_compl (μ := E.ground.μ) hm
  exact (measureReal_mono hsub).trans (by linarith)

end
end MindFormal.A640Standards.ReadObject
