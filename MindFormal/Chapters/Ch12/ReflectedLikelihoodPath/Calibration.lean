import MindFormal.Run.ReflectedLikelihoodPath.Activity
import MindFormal.Chapters.Ch12.CalibrationScale.Activity
set_option linter.style.header false

namespace MindFormal.ReflectedLikelihoodPath
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology BigOperators

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ}
  {T Λ J K : Type*} [Fintype T] [Fintype Λ] [Fintype J] [Fintype K]

/-- The external member-sum instrument uses one actual state and one fixed
positive unit. Its arguments do not launch separate query contexts. -/
def memberRead (E : AdmittedExperiment Ω N n T Λ J) (C : IndependentAtoms E K)
    (χ : ℝ) (S : Finset K) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ S, (history E ω).state t (.inr (.inl (C.label k))) / χ

def atomRead (E : AdmittedExperiment Ω N n T Λ J) (C : IndependentAtoms E K)
    (χ : ℝ) (t : ℝ≥0) (ω : Ω) (k : K) : ℝ :=
  (history E ω).state t (.inr (.inl (C.label k))) / χ

theorem probability_iff (E : AdmittedExperiment Ω N n T Λ J) (C : IndependentAtoms E K)
    {χ : ℝ} (hχ : 0 < χ) (t : ℝ≥0) (ω : Ω) :
    FiniteDecision.Probability (atomRead E C χ t ω) ↔ atomSum E C t ω = χ := by
  have hn (k : K) : 0 ≤ atomRead E C χ t ω k := by
    apply div_nonneg _ hχ.le
    simpa only [PhysicalGlobalData.state, PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe, mindActivity] using
      ((history E ω).path t).property.1 (C.label k)
  constructor
  · intro h
    exact (SupportRead.unit_mass_iff hχ _).mp h.2
  · intro h
    exact ⟨hn, (SupportRead.unit_mass_iff hχ _).mpr h⟩

theorem member_unit_iff (E : AdmittedExperiment Ω N n T Λ J) (C : IndependentAtoms E K)
    {χ : ℝ} (hχ : 0 < χ) (t : ℝ≥0) (ω : Ω) :
    memberRead E C χ Finset.univ t ω = 1 ↔ atomSum E C t ω = χ :=
  SupportRead.unit_mass_iff hχ _

theorem event_targets_sum (E : AdmittedExperiment Ω N n T Λ J)
    (F : CalibrationScale.InterpretedEvents E.ground.μ K) : ∑ k, F.target k = 1 := by
  let := E.ground.probability
  have hu : (⋃ k, F.atom k ∩ F.evidence) = F.evidence := by
    rw [← iUnion_inter, F.exhaustive, univ_inter]
  have hd : Pairwise (fun k l ↦ Disjoint (F.atom k ∩ F.evidence)
      (F.atom l ∩ F.evidence)) := by
    intro k l hkl
    exact (F.atom_disjoint k l hkl).mono inter_subset_left inter_subset_left
  have hm := measureReal_iUnion_fintype (μ := E.ground.μ) hd
    (fun k ↦ (F.atom_measurable k).inter F.evidence_measurable)
  rw [hu] at hm
  simp only [CalibrationScale.InterpretedEvents.target, ← Finset.sum_div, ← hm,
    div_self F.evidence_positive.ne']

/-- 15.9.22, J3. P: E is one admitted finite constant-noise comparison
experiment with its original ground, complete moving state, full pool,
writers, gains, vector values, traces, both native clocks and causal world.
C assigns distinct contents and independent original sources to nonempty
physical atoms, with positive constant activity amplitudes. F fixes measurable
mutually exclusive exhaustive physical events and positive evidence; chi is
one fixed positive instrument unit. u is any start and H any positive length.
H: the experiment's admission and constant-loading data and C's literal rows
are retained. No quadratic variation, calibration, interior event, successful
enclosure, or frozen target is supplied. Finite J belongs to this named
comparison family only and does not narrow the separate universal J2 claim.
C: derive the actual interval sum's bracket (sum sigma squared)*H>0 from
those independent original rows, native complete drift integrals and minimal
reflection of finite variation. Its member sums form a probability exactly
at total activity chi, and almost surely cannot do so throughout the interval;
coordinate calibration to the fixed physical frequencies is also impossible
throughout it. One common full-measure set covers every nontrivial interval,
including path-dependent stopped interior intervals. No failure at an
individual instant is asserted. -/
@[clause "15.9" 22]
theorem result_15_9_22_L568 [Nonempty K] (E : AdmittedExperiment Ω N n T Λ J)
    (C : IndependentAtoms E K) (F : CalibrationScale.InterpretedEvents E.ground.μ K)
    {χ : ℝ} (hχ : 0 < χ) (u H : ℝ≥0) (hH : 0 < H) :
    0 < (∑ k, C.σ k ^ 2) * (H : ℝ) ∧
    TendstoInMeasure E.ground.μ
      (BrownianFiltration.quadraticSum (fun t ω ↦ atomSum E C (u + t) ω) H)
      atTop (fun _ ↦ (∑ k, C.σ k ^ 2) * H) ∧
    (∀ ω t, memberRead E C χ Finset.univ t ω = 1 ↔ atomSum E C t ω = χ) ∧
    (∀ ω t, FiniteDecision.Probability (atomRead E C χ t ω) ↔ atomSum E C t ω = χ) ∧
    (∀ᵐ ω ∂E.ground.μ, ∀ a b : ℝ≥0, a < b →
      (¬ ∀ t ∈ Icc a b, atomSum E C t ω = χ) ∧
      (¬ ∀ t ∈ Icc a b, memberRead E C χ Finset.univ t ω = 1) ∧
      (¬ ∀ t ∈ Icc a b, FiniteDecision.Probability (atomRead E C χ t ω)) ∧
      (¬ ∀ t ∈ Icc a b, ∀ k, atomRead E C χ t ω k = F.target k)) := by
  have hv := atomSum_variation E C u H
  have hp : 0 < (∑ k, C.σ k ^ 2) * (H : ℝ) := by
    have hs := combined_norm_positive E C
    rw [combined_norm] at hs
    exact mul_pos hs (by exact_mod_cast hH)
  refine ⟨hp, hv, fun ω t ↦ member_unit_iff E C hχ t ω,
    fun ω t ↦ probability_iff E C hχ t ω, ?_⟩
  filter_upwards [atomSum_no_flat_intervals E C] with ω hω a b hab
  have hn := hω a b hab χ
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro hc
    exact hn (fun t ht ↦ (member_unit_iff E C hχ t ω).mp (hc t ht))
  · intro hc
    exact hn (fun t ht ↦ (probability_iff E C hχ t ω).mp (hc t ht))
  · intro hc
    apply hn
    intro t ht
    apply (SupportRead.unit_mass_iff hχ _).mp
    change (∑ k, atomRead E C χ t ω k) = 1
    simp_rw [hc t ht]
    exact event_targets_sum E F

end
end MindFormal.ReflectedLikelihoodPath
