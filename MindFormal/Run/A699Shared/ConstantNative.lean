import MindFormal.Run.A699Shared.ScalarNative
import MindFormal.Tools.A699Shared.ConstantRows
import MindFormal.Tools.A699Shared.ConstantDriver
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld GivenCompleteHistory ItoFiltration
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Takes a supplied complete native experiment and a primitive coordinate
whose amplitude row is constant on its complete state/input/mode domain.
Identifies that coordinate's original localized stochastic integral with
the stopped linear combination of the original finite Brownian sources.
Other coordinates may retain adapted state-dependent loading; all writers,
native events, receipts and physical boundaries remain those of `E`.
This is the native coefficient adapter for constant-row scalar consumers. -/
theorem native_constant_innovation (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (r : J → ℝ)
    (hr : ∀ q j, (E.observed.member a).amplitude q c j = r j) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ t : ℝ≥0, t ≤ (E.equations.window k).time ω →
      innovation E k a c ω t = ∑ j, r j * (B j t ω - B j 0 ω) := by
  have hrow (k : ℕ) (j : J) :
      ∀ᵐ z ∂predMeasure ℱ μ k, (E.equations.window k).rows a c j z =
        if z.1 ≤ (E.equations.window k).time z.2 then r j else 0 := by
    let w := E.equations.window k
    let f : ℝ≥0 × Ω → ℝ := fun z ↦ if z.1 ≤ w.time z.2 then r j else 0
    have hf : Measurable[ℱ.predictable] f := by
      have hm := (measurable_const : Measurable[ℱ.predictable]
        (fun _ : ℝ≥0 × Ω ↦ r j)).indicator (measurableSet_stopSet w.stopping)
      convert hm using 1
      ext z
      simp only [f, stopSet, indicator_apply, mem_ofPred_eq, WithTop.coe_le_coe]
    have hg : Measurable[ℱ.predictable] (w.rows a c j) :=
      (Lp.stronglyMeasurable (w.rows a c j)).measurable
    have hm := measurableSet_eq_fun (hg.mono ℱ.predictable_le_prod le_rfl)
      (hf.mono ℱ.predictable_le_prod le_rfl)
    apply ae_eq_trim_of_measurable ℱ.predictable_le_prod hg hf
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply (Measure.ae_ae_comm hm).mpr
    filter_upwards [w.rows_native] with ω hn
    filter_upwards [hn] with t ht
    simpa only [f, hr] using ht a c j
  have he (k : ℕ) := stopped_constant_row hB k r
    ((E.equations.window k).rows a c) (E.equations.window k).stopping (hrow k)
  filter_upwards [ae_all_iff.mpr he] with ω hω k t ht
  have htk : t ≤ (k : ℝ≥0) := ht.trans ((E.equations.window k).time_le ω)
  simpa only [innovation, Real.toNNReal_coe, min_eq_left ht, min_eq_left htk]
    using hω k t

/-- Extracts a scalar equation on any finite horizon of the complete
native experiment when this activity coordinate has a constant primitive
row. Localization is removed using the experiment's actual covering
windows. The driver is constructed from its original Brownian sources;
no independence of the native state, target or writers is required. -/
theorem native_constant_activity_dynamics (a : A) (i : Fin (N a)) (r : J → ℝ)
    (hr : ∀ q j, (E.observed.member a).amplitude q (.inr (.inl i)) j = r j)
    (H : ℝ≥0) (hlo : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (hup : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ScalarDynamics H.coe_nonneg (nativeActivityPath E a i H ω)
      (constantDriver hB r H ω)
      (fun s ↦ (E.observed.member a).activity.ν *
        (target E.observed a s.toNNReal ω i -
          (nativeActivityPath E a i H ω).IccExtend H.coe_nonneg s)) := by
  filter_upwards [native_scalar_dynamics E, E.equations.coverage,
    native_constant_innovation E a (.inr (.inl i)) r hr,
    constantDriver_original hB r H] with ω hd hc hn hw
  obtain ⟨k, hk⟩ := hc H
  obtain ⟨w, he, hx, _⟩ := hd k a H hk i hlo hup
  have hew : w = constantDriver hB r H ω := by
    ext t
    rw [he t, hw t]
    have ht : t.val.toNNReal ≤ (E.equations.window k).time ω :=
      (Real.toNNReal_le_iff_le_coe.mpr t.property.2).trans hk
    simpa only [innovation, Real.toNNReal_coe] using hn k t.val.toNNReal ht
  rwa [hew] at hx

omit [Fintype J] in
/-- Measurability of the actual compact activity path, used to read its
native first-arrival event on the original probability space. -/
theorem nativeActivityPath_measurable (a : A) (i : Fin (N a)) (H : ℝ≥0) :
    Measurable (nativeActivityPath E a i H) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((activity_adapted E.observed a i t.val.toNNReal).mono
    (ℱ.le t.val.toNNReal)).measurable

end
end MindFormal.A699Shared
