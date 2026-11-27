import MindFormal.Example.SharedNoiseOptimizer.GaussianTrials
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.SharedNoiseOptimizer
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 03.19 OC19: a fixed, strictly positive success probability for each
original-source unit convolution, independent of the learned state. -/
def trialSuccess (P : Parameters) : ℝ :=
  (gaussianReal 0 (trialVariance P)).real (Ioi (P.ω + P.c₀))

/-- 03.19 OC19: the Gaussian success probability is positive and at most
one. Positivity is derived from equivalence to Lebesgue measure. -/
theorem trialSuccess_bounds (P : Parameters) : 0 < trialSuccess P ∧ trialSuccess P ≤ 1 := by
  have hv := ne_of_gt (trialVariance_pos P)
  have hp : gaussianReal 0 (trialVariance P) (Ioi (P.ω + P.c₀)) ≠ 0 := by
    intro hz
    have hz' := gaussianReal_absolutelyContinuous' 0 hv hz
    simp at hz'
  constructor
  · exact ENNReal.toReal_pos hp (measure_ne_top _ _)
  · exact (measureReal_mono (subset_univ _)).trans_eq (by simp)

/-- 03.19 OC19: the exact independent-trial failure probability through
m units. Only the original Gaussian convolution laws enter this product. -/
theorem trial_prefix_measure (P : Parameters) (G : EquationGround Ω Coord) (m : ℕ) :
    G.μ.real {ω | ∀ k < m, convolution P G k ω ≤ P.ω + P.c₀} =
      (1 - trialSuccess P) ^ m := by
  let := G.probability
  have hset : {ω | ∀ k < m, convolution P G k ω ≤ P.ω + P.c₀} =
      ⋂ k ∈ Finset.range m, convolution P G k ⁻¹' Iic (P.ω + P.c₀) := by
    ext ω
    simp
  have hprod := (convolution_independent P G).measure_inter_preimage_eq_mul
    (Finset.range m) (sets := fun _ ↦ Iic (P.ω + P.c₀)) (fun _ _ ↦ measurableSet_Iic)
  have heach (k : ℕ) : G.μ (convolution P G k ⁻¹' Iic (P.ω + P.c₀)) =
      gaussianReal 0 (trialVariance P) (Iic (P.ω + P.c₀)) :=
    (convolution_hasLaw P G k).measure_eq measurableSet_Iic
  have hfail : (gaussianReal 0 (trialVariance P)).real (Iic (P.ω + P.c₀)) =
      1 - trialSuccess P := by
    simpa [trialSuccess] using
      (measureReal_compl (μ := gaussianReal 0 (trialVariance P))
        (s := Ioi (P.ω + P.c₀)) measurableSet_Ioi)
  change (G.μ _).toReal = _
  rw [hset, hprod]
  simp_rw [heach]
  simp only [Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
  exact congrArg (fun x : ℝ ↦ x ^ m) hfail

/-- 03.19 OC19: the actual native schedule has no first action through
the integer horizon precisely when its first event is absent. -/
def noAct (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (m : ℕ) : Set Ω :=
  {ω | (((global P G hG ω).native m false).search 0).event = none}

/-- 03.19 OC19: no native act through m forces all m original unit
convolutions below ω+c₀. Native deferral, the actual score lower bound and
the derived same-source endpoint comparison give this AE inclusion. -/
theorem noAct_subset_trials (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (m : ℕ) :
    noAct P G hG m ≤ᵐ[G.μ] {ω | ∀ k < m, convolution P G k ω ≤ P.ω + P.c₀} := by
  filter_upwards [ae_convolution_lower P G hG] with ω hω hn
  intro k hk
  have hd := (((global P G hG ω).native m false).search 0).deferred hn
    ((k : ℝ) + 1) ⟨by rw [((global P G hG ω).native m false).initial_release]; positivity,
      by exact_mod_cast Nat.succ_le_of_lt hk⟩ 0
  change score P.c₀ (physicalReadState 0 ((global P G hG ω).realPath ((k : ℝ) + 1))) -
    P.ω < 0 at hd
  have hl := score_lower P.c₀_pos
    (physicalReadState 0 ((global P G hG ω).realPath ((k : ℝ) + 1)))
  change mindActivity ((global P G hG ω).state ((k : ℝ) + 1)) 0 - P.c₀ < _ at hl
  linarith [hω k]

/-- 03.19 OC19: the source's explicit geometric upper bound for the
actual native no-action event, with a fixed p>0 derived above. -/
theorem noAct_bound (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) (m : ℕ) :
    G.μ.real (noAct P G hG m) ≤ (1 - trialSuccess P) ^ m := by
  let := G.probability
  calc
    _ ≤ G.μ.real {ω | ∀ k < m, convolution P G k ω ≤ P.ω + P.c₀} :=
      ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono_ae (noAct_subset_trials P G hG m))
    _ = _ := trial_prefix_measure P G m

/-- 03.19 OC19: the no-action bound tends to zero without any future
floor conditioning or assumed finite hit. -/
theorem noAct_bound_tendsto (P : Parameters) :
    Tendsto (fun m : ℕ ↦ (1 - trialSuccess P) ^ m) atTop (𝓝 0) := by
  have hp := trialSuccess_bounds P
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp.2) (by linarith)

/-- 03.19 OC19: a first native action exists at a finite integer horizon
almost surely on the original ground. Existence follows from the measured
geometric bound, rather than being a field of the example. -/
theorem ae_finite_action (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∃ (m : ℕ) (t : ℝ) (i : Fin 2),
      (((global P G hG ω).native m false).search 0).event = some (t, i) := by
  let := G.probability
  let E : Set Ω := {ω | ∀ m : ℕ, ω ∈ noAct P G hG m}
  have hb (m : ℕ) : G.μ.real E ≤ (1 - trialSuccess P) ^ m := by
    have hsub : E ⊆ noAct P G hG m := fun _ h ↦ h m
    exact (measureReal_mono hsub).trans (noAct_bound P G hG m)
  have hz : G.μ.real E = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (noAct_bound_tendsto P) hb)
    measureReal_nonneg
  have hE : G.μ E = 0 := (measureReal_eq_zero_iff).mp hz
  have ha : ∀ᵐ ω ∂G.μ, ω ∉ E := by simpa [ae_iff] using hE
  filter_upwards [ha] with ω hω
  change ¬ ∀ m : ℕ, ω ∈ noAct P G hG m at hω
  push Not at hω
  obtain ⟨m, hm⟩ := hω
  cases he : (((global P G hG ω).native m false).search 0).event with
  | none => exact False.elim (hm he)
  | some p => exact ⟨m, p.1, p.2, he⟩

/-- 03.19 OC18--19: the admitted family has exact optimizer agreement
at a strictly positive finite native action, with the full same-run diagonal
and strict value/score superiority through the act. Global construction
continues all learning coordinates after that act. -/
theorem ae_optimizer_agreement (P : Parameters) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, ∃ (m : ℕ) (t : ℝ),
      0 < t ∧ t ≤ (m : ℝ) ∧
      (((global P G hG ω).native m false).search 0).event = some (t, 0) ∧
        ∀ s ∈ Icc 0 t, InvariantAt P ((global P G hG ω).realPath s) := by
  filter_upwards [ae_finite_action P G hG, ae_first_label P G hG] with ω hf hl
  obtain ⟨m, t, i, he⟩ := hf
  obtain ⟨rfl, ht, hinv⟩ := hl m t i he
  exact ⟨m, t, ht, (((global P G hG ω).native m false).search 0).attained t 0 he |>.2.1,
    he, hinv⟩

end
end MindFormal.SharedNoiseOptimizer
