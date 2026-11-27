import MindFormal.Tools.DeterministicBrownianShift.AnisotropicTube
set_option linter.style.header false

/-! A single common whole-path noise event with probability arbitrarily
close to one, for strictly positive sufficiently small scalar loading.
This does not assert a held state event or multiply marginal chances. -/
namespace MindFormal.DeterministicBrownianShift.Joint
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal
open ItoFiltration

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite J]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : J → ℝ≥0 → Ω → ℝ}

/-- Common compact path bounds exhaust the full original Brownian
ground. This is a path-space argument and needs no Markov premise. -/
theorem common_compact_radius (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ 1 - ε ≤ μ.real {ω | ∀ j, ∀ t ≤ H, |B j t ω| < R} := by
  let := Fintype.ofFinite J
  let A : ℕ → Set Ω := fun n ↦ {ω | ‖sourcePaths hB H ω‖ < (n : ℝ) + 1}
  have hm : Monotone A := by
    intro n m hnm ω hω
    change ‖sourcePaths hB H ω‖ < (n : ℝ) + 1 at hω
    change ‖sourcePaths hB H ω‖ < (m : ℝ) + 1
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    linarith
  have hcover : (⋃ n, A n) = univ := by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨n, hn⟩ := exists_nat_gt ‖sourcePaths hB H ω‖
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change ‖sourcePaths hB H ω‖ < (n : ℝ) + 1
    linarith
  have hlimE := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hcover, measure_univ] at hlimE
  have hlim : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp hlimE
  have hevent : ∀ᶠ n in atTop, 1 - ε < μ.real (A n) :=
    hlim.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))
  obtain ⟨n, hn⟩ := hevent.exists
  have hR : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨(n : ℝ) + 1, hR, hn.le.trans ?_⟩
  have hinc : A n ≤ᵐ[μ] {ω | ∀ j, ∀ t ≤ H, |B j t ω| < (n : ℝ) + 1} := by
    have hv := source_anisotropic_version hB H (fun _ : J ↦ (n : ℝ) + 1) (fun _ ↦ hR)
    filter_upwards [hv] with ω hω hA
    apply hω.mp
    intro j
    exact (norm_le_pi_norm (sourcePaths hB H ω) j).trans_lt hA
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hinc)

/-- A strictly positive finite loading makes a single common event
of every original innovation smaller than b have chance at least 1-epsilon.
All smaller positive loadings retain that bound. No shifted preparation
event is being charged as a high-probability read event. -/
theorem common_small_loading (hB : BrownianFiltration μ ℱ B) (H : ℝ≥0)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      1 - ε ≤ μ.real {ω | ∀ j, ∀ t ≤ H, |e * B j t ω| < b} := by
  obtain ⟨R, hR, hp⟩ := common_compact_radius hB H hε
  refine ⟨b / R, div_pos hb hR, ?_⟩
  intro e he he₀
  apply hp.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro ω hω j t ht
  rw [abs_mul, abs_of_pos he]
  have hr := mul_lt_mul_of_pos_left (hω j t ht) he
  have hsmall : e * R ≤ b := (le_div_iff₀ hR).mp he₀
  exact hr.trans_le hsmall

end
end MindFormal.DeterministicBrownianShift.Joint
