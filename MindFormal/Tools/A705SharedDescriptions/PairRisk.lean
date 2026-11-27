import MindFormal.Tools.A705SharedDescriptions.Projection

set_option linter.style.header false
set_option linter.style.longLine false

/-! MT1.7 and MT1.8: on one coupled experiment, a declared square-integrable
target, each private kind's actual record and implemented report, and the
pair's report measurable in the record `𝒥` that contains every record the
scored reports use. Each individual risk is the pooled information error
plus that member's information-gain and execution terms; the pair's risk is
the pooled information error plus its own charge. The pair beats both, ties
or falls below its better member exactly as its charge compares with the
smaller member sum; the charge splits into lost information, unavailable
representation and execution. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open MeasureTheory

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The posterior on a record. -/
abbrev post {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Z : Ω →₂[μ] ℝ) : Ω →₂[μ] ℝ :=
  A641Practice.recordPosterior hm Z

theorem post_meas {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Z : Ω →₂[μ] ℝ) :
    AEStronglyMeasurable[m] (post hm Z) μ :=
  aestronglyMeasurable_condExpL2 hm Z

theorem inner_post {m : MeasurableSpace Ω} (hm : m ≤ m₀) (Z g : Ω →₂[μ] ℝ)
    (hg : AEStronglyMeasurable[m] g μ) : inner ℝ (post hm Z) g = inner ℝ Z g :=
  inner_condExpL2_eq_inner_fun hm Z g hg

theorem aesm_mono {m m' : MeasurableSpace Ω} (h : m ≤ m') {f : Ω → ℝ}
    (hf : AEStronglyMeasurable[m] f μ) : AEStronglyMeasurable[m'] f μ :=
  hf.mono h

/-- The two square expansions behind MT1.8. -/
theorem member_risk {mJ m : MeasurableSpace Ω} (hJ : mJ ≤ m₀) (hm : m ≤ m₀) (hmJ : m ≤ mJ)
    (Z est : Ω →₂[μ] ℝ) (hest : AEStronglyMeasurable[m] est μ) :
    ‖Z - est‖ ^ 2 = ‖Z - post hJ Z‖ ^ 2 + ‖post hJ Z - post hm Z‖ ^ 2 +
      ‖post hm Z - est‖ ^ 2 := by
  have h1 := A641Practice.record_risk_decomposition hJ Z est (hest.mono hmJ)
  simp only [A641Practice.recordRisk, A641Practice.informationRisk,
    A641Practice.executionRisk] at h1
  have ho : inner ℝ (post hJ Z - post hm Z) (post hm Z - est) = 0 := by
    have hg : AEStronglyMeasurable[m] (post hm Z - est : Ω →₂[μ] ℝ) μ :=
      ((post_meas hm Z).sub hest).congr (Lp.coeFn_sub _ _).symm
    rw [inner_sub_left, inner_post hJ Z _ (hg.mono hmJ), inner_post hm Z _ hg, sub_self]
  have h2 := norm_add_sq_real (post hJ Z - post hm Z) (post hm Z - est)
  rw [ho, mul_zero, add_zero, sub_add_sub_cancel] at h2
  rw [h1, h2]
  simp only [post]
  ring

theorem pair_risk {mJ : MeasurableSpace Ω} (hJ : mJ ≤ m₀) (Z est : Ω →₂[μ] ℝ)
    (hest : AEStronglyMeasurable[mJ] est μ) :
    ‖Z - est‖ ^ 2 = ‖Z - post hJ Z‖ ^ 2 + ‖post hJ Z - est‖ ^ 2 := by
  have h1 := A641Practice.record_risk_decomposition hJ Z est hest
  simpa only [A641Practice.recordRisk, A641Practice.informationRisk,
    A641Practice.executionRisk] using h1

/-- MT1.7–MT1.8 for the declared target, the two private kinds' records and
reports, the pair's report and the pooled record `𝒥`. -/
theorem mixed_pair {mJ mA mB : MeasurableSpace Ω} (hJ : mJ ≤ m₀) (hA : mA ≤ m₀)
    (hB : mB ≤ m₀) (hAJ : mA ≤ mJ) (hBJ : mB ≤ mJ) (Z estA estB estP : Ω →₂[μ] ℝ)
    (hestA : AEStronglyMeasurable[mA] estA μ) (hestB : AEStronglyMeasurable[mB] estB μ)
    (hestP : AEStronglyMeasurable[mJ] estP μ) :
    let I := ‖Z - post hJ Z‖ ^ 2
    let GA := ‖post hJ Z - post hA Z‖ ^ 2
    let GB := ‖post hJ Z - post hB Z‖ ^ 2
    let CA := ‖post hA Z - estA‖ ^ 2
    let CB := ‖post hB Z - estB‖ ^ 2
    let D := ‖post hJ Z - estP‖ ^ 2
    ‖Z - estA‖ ^ 2 = I + GA + CA ∧ ‖Z - estB‖ ^ 2 = I + GB + CB ∧ ‖Z - estP‖ ^ 2 = I + D ∧
      (‖Z - estP‖ ^ 2 < min (‖Z - estA‖ ^ 2) (‖Z - estB‖ ^ 2) ↔ D < min (GA + CA) (GB + CB)) ∧
      (min (‖Z - estA‖ ^ 2) (‖Z - estB‖ ^ 2) < ‖Z - estP‖ ^ 2 ↔ min (GA + CA) (GB + CB) < D) ∧
      (‖Z - estP‖ ^ 2 = min (‖Z - estA‖ ^ 2) (‖Z - estB‖ ^ 2) ↔ D = min (GA + CA) (GB + CB)) := by
  intro I GA GB CA CB D
  have hA' := member_risk hJ hA hAJ Z estA hestA
  have hB' := member_risk hJ hB hBJ Z estB hestB
  have hP' := pair_risk hJ Z estP hestP
  have hmin : min (‖Z - estA‖ ^ 2) (‖Z - estB‖ ^ 2) = I + min (GA + CA) (GB + CB) := by
    rw [hA', hB', add_assoc, add_assoc, min_add_add_left]
  refine ⟨hA', hB', hP', ?_, ?_, ?_⟩ <;> rw [hmin, hP']
  · exact add_lt_add_iff_left I
  · exact add_lt_add_iff_left I
  · exact add_right_inj I

/-- The pair's charge splits into information lost in passing or retaining
records, insufficient representable reads, and actual execution error, for
its actual available record inside `𝒥` and its closed available span. A
pair whose span preserves an executable copy of a member's report can do no
worse than that member at its optimum. -/
theorem pair_charge {mJ mP : MeasurableSpace Ω} (hJ : mJ ≤ m₀) (hP : mP ≤ m₀) (hPJ : mP ≤ mJ)
    (Z estP : Ω →₂[μ] ℝ) (V : Submodule ℝ (Ω →₂[μ] ℝ)) [V.HasOrthogonalProjection]
    (hV : V ≤ @lpMeas Ω ℝ ℝ _ _ _ mP m₀ 2 μ) (hest : estP ∈ V) :
    ‖post hJ Z - estP‖ ^ 2 = ‖post hJ Z - post hP Z‖ ^ 2 +
        ‖post hP Z - V.starProjection Z‖ ^ 2 + ‖V.starProjection Z - estP‖ ^ 2 ∧
      ∀ est ∈ V, ‖Z - V.starProjection Z‖ ^ 2 ≤ ‖Z - est‖ ^ 2 := by
  have hVm : ∀ v ∈ V, AEStronglyMeasurable[mP] v μ := fun v hv ↦ by
    have := hV hv
    rwa [mem_lpMeas_iff_aestronglyMeasurable] at this
  have hPZ := V.starProjection_apply_mem Z
  have hpost : AEStronglyMeasurable[mP] (post hP Z - V.starProjection Z : Ω →₂[μ] ℝ) μ :=
    ((post_meas hP Z).sub (hVm _ hPZ)).congr (Lp.coeFn_sub _ _).symm
  have hexec : AEStronglyMeasurable[mP] (V.starProjection Z - estP : Ω →₂[μ] ℝ) μ :=
    ((hVm _ hPZ).sub (hVm _ hest)).congr (Lp.coeFn_sub _ _).symm
  have h1 : inner ℝ (post hJ Z - post hP Z)
      ((post hP Z - V.starProjection Z) + (V.starProjection Z - estP)) = 0 := by
    have hsum : AEStronglyMeasurable[mP]
        ((post hP Z - V.starProjection Z) + (V.starProjection Z - estP) : Ω →₂[μ] ℝ) μ :=
      (hpost.add hexec).congr (Lp.coeFn_add _ _).symm
    rw [inner_sub_left, inner_post hJ Z _ (hsum.mono hPJ), inner_post hP Z _ hsum, sub_self]
  have h2 : inner ℝ (post hP Z - V.starProjection Z) (V.starProjection Z - estP) = 0 := by
    have hmem : V.starProjection Z - estP ∈ V := V.sub_mem hPZ hest
    rw [inner_sub_left, inner_post hP Z _ hexec, ← inner_sub_left]
    exact Submodule.starProjection_inner_eq_zero Z _ hmem
  have e1 := norm_add_sq_real (post hJ Z - post hP Z)
    ((post hP Z - V.starProjection Z) + (V.starProjection Z - estP))
  have e2 := norm_add_sq_real (post hP Z - V.starProjection Z) (V.starProjection Z - estP)
  rw [h1, mul_zero, add_zero] at e1
  rw [h2, mul_zero, add_zero] at e2
  refine ⟨?_, fun est hest' ↦ ?_⟩
  · have hs : post hJ Z - estP = (post hJ Z - post hP Z) +
        ((post hP Z - V.starProjection Z) + (V.starProjection Z - estP)) := by abel
    rw [hs, e1, e2]; ring
  · have ho : inner ℝ (Z - V.starProjection Z) (V.starProjection Z - est) = 0 :=
      Submodule.starProjection_inner_eq_zero Z _ (V.sub_mem hPZ hest')
    have e3 := norm_add_sq_real (Z - V.starProjection Z) (V.starProjection Z - est)
    rw [ho, mul_zero, add_zero, sub_add_sub_cancel] at e3
    rw [e3]
    exact le_add_of_nonneg_right (sq_nonneg _)

end
end MindFormal.A705SharedDescriptions
