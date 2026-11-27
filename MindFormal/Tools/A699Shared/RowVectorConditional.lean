import MindFormal.Tools.A699Shared.BandGaussian
import MindFormal.Tools.A699Shared.GaussianRows
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology ItoFiltration GroupsWorld
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal

variable {Ω J I : Type*} [mΩ : MeasurableSpace Ω] [Finite J] [Fintype I]
  {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : J → ℝ≥0 → Ω → ℝ}

omit [Finite J] in
theorem rowCont_linear_sum (hB : BrownianFiltration μ ℱ B) (T t : ℝ≥0)
    (f : I → OriginalRow ℱ μ T J) (a : I → ℝ) :
    rowCont hB T (∑ i, a i • f i) t =ᵐ[μ]
      fun ω ↦ ∑ i, a i * rowCont hB T (f i) t ω := by
  have h := rowCont_version hB T t (∑ i, a i • f i)
  have he : rowSlice hB T t (∑ i, a i • f i) = ∑ i, a i • rowSlice hB T t (f i) := by
    simp only [rowSlice, map_sum, map_smul]
  rw [he] at h
  filter_upwards [h,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ a i • rowSlice hB T t (f i)),
    ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul (a i) (rowSlice hB T t (f i))),
    ae_all_iff.mpr (fun i ↦ rowCont_version hB T t (f i))] with ω he hs hm hv
  rw [he, hs]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hm i, Pi.smul_apply, smul_eq_mul, ← hv i]

omit [Fintype I] in
/-- A finite vector of bounded original row increments with deterministic
cross-energy at both ends has the same joint distribution after any event
in the full entering past. Every linear projection is proved conditionally
Gaussian by the event-supported exponential identity. -/
theorem row_vector_increment_conditional [Finite I] (hB : BrownianFiltration μ ℱ B)
    {T s : ℝ≥0} (hs : s ≤ T) (f : I → OriginalRow ℱ μ T J)
    (K : ℝ) (hK : 0 ≤ K) (hf : ∀ i j, ∀ᵐ p ∂predMeasure ℱ μ T, |f i j p| ≤ K)
    (C D : I → I → ℝ)
    (hC : ∀ i k, rowCovPath (f i) (f k) T =ᵐ[μ] fun _ ↦ C i k)
    (hD : ∀ i k, rowCovPath (f i) (f k) s =ᵐ[μ] fun _ ↦ D i k)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) (hpos : μ A ≠ 0) :
    IdentDistrib (fun ω i ↦ rowCont hB T (f i) T ω - rowCont hB T (f i) s ω)
      (fun ω i ↦ rowCont hB T (f i) T ω - rowCont hB T (f i) s ω) μ[|A] μ := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let := cond_isProbabilityMeasure hpos
  let X := fun ω i ↦ rowCont hB T (f i) T ω - rowCont hB T (f i) s ω
  have hm (i : I) (t : ℝ≥0) : Measurable (rowCont hB T (f i) t) :=
    ((rowCont_martingale hB T (f i)).stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl
  have hx : AEMeasurable X μ := .of_eval fun i ↦ ((hm i T).sub (hm i s)).aemeasurable
  have hxa := hx.mono_ac (cond_absolutelyContinuous (μ := μ) (s := A))
  refine ⟨hxa, hx, Measure.ext_of_charFunDual ?_⟩
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hxa,
    AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hx]
  let a : I → ℝ := fun i ↦ L (Pi.single i 1)
  let g := ∑ i, a i • f i
  let q := ∑ i, ∑ k, a i * a k * (C i k - D i k)
  have hq : (fun ω ↦ rowEnergyPath g T ω - rowEnergyPath g s ω) =ᵐ[μ]
      fun _ ↦ q := by
    filter_upwards [row_sum_energy T f a,
      ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr fun k ↦ hC i k),
      ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr fun k ↦ hD i k)] with ω he hc hd
    rw [he T, he s, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hc i k, hd i k, mul_sub]
  have hq0 : 0 ≤ q := by
    obtain ⟨ω, hi, he⟩ := (hq.and (rowEnergyPath_increment hs le_rfl g)).exists
    change rowEnergyPath g T ω - rowEnergyPath g s ω = q at hi
    rw [← hi, ← he]
    exact integral_nonneg fun _ ↦ rowEnergyDensity_nonneg g _
  have hg := row_sum_bound T f a K hf
  have hb : 0 ≤ ∑ i, |a i| * K := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) hK
  have hlin : (fun ω ↦ rowCont hB T g T ω - rowCont hB T g s ω) =ᵐ[μ] L ∘ X := by
    filter_upwards [rowCont_linear_sum hB T T f a, rowCont_linear_sum hB T s f a]
      with ω ht hsω
    rw [ht, hsω, Function.comp_apply, DeterministicBrownianShift.Joint.projection_sum]
    simp only [X, a, mul_sub, Finset.sum_sub_distrib]
  have hlinA : (fun ω ↦ rowCont hB T g T ω - rowCont hB T g s ω) =ᵐ[μ[|A]] L ∘ X :=
    (cond_absolutelyContinuous (μ := μ) (s := A)).ae_le hlin
  have hla := (band_gaussian_conditional hB hs le_rfl g _ hb hg ⟨q, hq0⟩ hq hA hpos).congr
    hlinA.symm
  have hlu := band_gaussian_conditional hB hs le_rfl g _ hb hg ⟨q, hq0⟩ hq
    (MeasurableSet.univ : MeasurableSet[ℱ s] (univ : Set Ω)) (by simp)
  rw [cond_univ] at hlu
  have hl := hlu.congr hlin.symm
  rw [hla.map_eq, hl.map_eq]

end
end MindFormal.A699Shared
