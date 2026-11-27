import MindFormal.Run.A699Shared.FiniteAdmission
import MindFormal.Tools.A699Shared.StoppingCut
import MindFormal.Run.GroupsWorld.CompleteNative
import MindFormal.Run.GivenCompleteHistory.Native
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology GroupsWorld ItoFiltration
open scoped NNReal ENNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Actual native I–III/D4 increment equation at a finite stopping cut,
with the original predictable rows cut after that stopping time. Every
coordinate, writer, input and physical push is retained. The equation
holds on all original covering windows on one probability-one event;
localization never deletes a possible unfinished encounter. This is the
stochastic equation component of restart, not yet a conditional world or
homogeneous-kernel assertion. -/
theorem native_cut_equation {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a, ∀ t : ℝ≥0, τ ω + t ≤ (E.equations.window k).time ω →
      E.observed.path a (τ ω + t) ω = E.observed.path a (τ ω) ω +
        (driftPath ((E.equations.window k).drift a) k (τ ω + t) ω -
          driftPath ((E.equations.window k).drift a) k (τ ω) ω) +
        (E.observed.push a (τ ω + t) ω - E.observed.push a (τ ω) ω) +
        fun i ↦ rowCont hB k (afterOriginalRow k hτ ((E.equations.window k).rows a i))
          (τ ω + t) ω := by
  have hr := ae_all_iff.mpr fun k : ℕ ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    rowCont_after_stop hB k ((E.equations.window k).rows a i) hτ
  filter_upwards [ae_all_iff.mpr fun k ↦ (E.equations.window k).equation, hr]
    with ω he hi k a t ht
  have h0 : τ ω ≤ (E.equations.window k).time ω :=
    (show τ ω ≤ τ ω + t from le_self_add).trans ht
  have h1 := he k a (τ ω + t) (ht.trans ((E.equations.window k).time_le ω))
  have h2 := he k a (τ ω) (h0.trans ((E.equations.window k).time_le ω))
  rw [min_eq_left ht] at h1
  rw [min_eq_left h0] at h2
  ext i
  have h1i := congrFun h1 i
  have h2i := congrFun h2 i
  simp only [Pi.add_apply] at h1i h2i
  simp only [Pi.add_apply, Pi.sub_apply, hi k a i t]
  linarith

/-- The same cut equation with the complete assembled native writer
evaluated at the original shifted state/input/mode, under the elapsed-time
integral. It applies on every original localization, not on a frozen writer
or a replacement path. Sol consumers use `writer`'s definition to expose
all I–III/D4 components when assembling the translated native relation. -/
theorem native_cut_writer {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ a, ∀ t : ℝ≥0, τ ω + t ≤ (E.equations.window k).time ω →
      ∀ c, E.observed.path a (τ ω + t) ω c = E.observed.path a (τ ω) ω c +
        (∫ s in (0 : ℝ)..(t : ℝ),
          GivenCompleteHistory.writer E a ω ((τ ω : ℝ) + s).toNNReal c) +
        (E.observed.push a (τ ω + t) ω c - E.observed.push a (τ ω) ω c) +
        rowCont hB k (afterOriginalRow k hτ ((E.equations.window k).rows a c))
          (τ ω + t) ω := by
  have hr := ae_all_iff.mpr fun k : ℕ ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    rowCont_after_stop hB k ((E.equations.window k).rows a i) hτ
  filter_upwards [GivenCompleteHistory.coordinate_dynamics E, hr]
    with ω he hi k a t ht c
  have h0 : τ ω ≤ τ ω + t := le_self_add
  obtain ⟨hint, heq⟩ := he k a (τ ω + t) ht c
  have hint0 := hint.mono_set (show Set.uIcc (0 : ℝ) (τ ω) ⊆ Set.uIcc 0 (τ ω + t) by
    rw [uIcc_of_le (τ ω).coe_nonneg, uIcc_of_le (add_nonneg (τ ω).coe_nonneg t.coe_nonneg)]
    exact Icc_subset_Icc le_rfl (by exact_mod_cast h0))
  have hdiff := intervalIntegral.integral_interval_sub_left hint hint0
  have hshift := intervalIntegral.integral_comp_add_left
    (fun s : ℝ ↦ GivenCompleteHistory.writer E a ω s.toNNReal c)
    (a := 0) (b := t) (τ ω : ℝ)
  simp only [add_zero] at hshift
  have h1 := heq (τ ω + t) le_rfl
  have h2 := heq (τ ω) h0
  simp only [GivenCompleteHistory.innovation, Real.toNNReal_coe] at h1 h2
  rw [hi k a c t, hshift]
  simp only [NNReal.coe_add] at h1 hdiff
  linarith

end
end MindFormal.A699Shared
