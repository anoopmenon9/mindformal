import MindFormal.Tools.A709SequenceResponse.NormLimit

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A709SequenceResponse
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology KernelPoisson

variable {X 𝒱 : Type*} [MeasurableSpace X]
  [SeminormedAddCommGroup 𝒱] [NormedSpace ℝ 𝒱]

/-- The actual response integrand, retaining both mark rows, both free
rows and both kernels acting on the represented norm limit. -/
def responseRead (P Q : Kernel X X) (G G' w w' : X → ℝ) (r : ℝ)
    (H : X → ℝ) (x : X) : ℝ :=
  G' x - G x - r * (w' x - w x) +
    ((∫ y, H y ∂Q x) - ∫ y, H y ∂P x)

/-- Changing representatives preserves the actual response when their
versions agree at the primed law and in the original kernel at that law.
The primed kernel version follows from its invariance. An equality only
at the original invariant law is deliberately insufficient here. -/
theorem responseRead_congr (P Q : Kernel X X) (ρ : Measure X)
    (hq : Q ∘ₘ ρ = ρ) (G G' w w' : X → ℝ) (r : ℝ) {H H' : X → ℝ}
    (hρ : H =ᵐ[ρ] H') (hP : ∀ᵐ x ∂ρ, H =ᵐ[P x] H') :
    responseRead P Q G G' w w' r H =ᵐ[ρ] responseRead P Q G G' w w' r H' := by
  have hcomp : H =ᵐ[Q ∘ₘ ρ] H' := by
    rw [hq]
    exact hρ
  have hQ : ∀ᵐ x ∂ρ, H =ᵐ[Q x] H' :=
    Measure.ae_ae_of_ae_comp (p := fun y ↦ H y = H' y) hcomp
  filter_upwards [hP, hQ] with x hp hq'
  simp only [responseRead, integral_congr_ae hp, integral_congr_ae hq']

/-- Fubini for an integrable, possibly unbounded, actual kernel read. -/
theorem integral_kernel (P : Kernel X X) [IsMarkovKernel P]
    (ρ : Measure X) [IsProbabilityMeasure ρ] {f : X → ℝ}
    (hf : Integrable f (P ∘ₘ ρ)) :
    (∫ x, (∫ y, f y ∂P x) ∂ρ) = ∫ y, f y ∂(P ∘ₘ ρ) := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact (Kernel.integral_comp hf).symm

theorem kernel_integrable (P : Kernel X X) [IsMarkovKernel P]
    (ρ : Measure X) [IsProbabilityMeasure ρ] {f : X → ℝ}
    (hf : Integrable f (P ∘ₘ ρ)) :
    Integrable (fun x ↦ ∫ y, f y ∂P x) ρ := by
  rw [Measure.comp_eq_comp_const_apply] at hf
  exact hf.integral_comp

/-- Norm convergence and the declared actual-operation compatibility
derive the Poisson identity, then the full response. Only the represented
limit's expectation under the primed law is supplied; its kernel-domain
integrability and the response integrand's integrability are conclusions.
Primed invariance gives the unbounded Fubini identity. No centered mean
of H, mixing, absolute series convergence or uniform bound is assumed. -/
theorem response_of_norm_limit (P Q : Kernel X X) [IsMarkovKernel P] [IsMarkovKernel Q]
    (π ρ : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hp : P ∘ₘ π = π) (hq : Q ∘ₘ ρ = ρ)
    (G G' w w' : X → ℝ) (hG : Measurable G) (hG' : Measurable G')
    (hw : Measurable w) (hw' : Measurable w')
    (bG : ∀ x, ‖G x‖ ≤ 1) (bG' : ∀ x, ‖G' x‖ ≤ 1)
    (bw : ∀ x, ‖w x‖ ≤ 1) (bw' : ∀ x, ‖w' x‖ ≤ 1)
    (pos : 0 < ∫ x, w x ∂π) (pos' : 0 < ∫ x, w' x ∂ρ)
    (read : 𝒱 →ₗ[ℝ] (X → ℝ)) (u : ℕ → 𝒱) (H : 𝒱)
    (hu : ∀ j, read (u j) = term P (fun x ↦ G x - freeRatio π G w * w x) j)
    (hs : Tendsto (partialSum u) atTop (𝓝 H))
    (hc : CompatibleLimit P ρ read u H) (hH : Integrable (read H) ρ) :
    let r := freeRatio π G w
    let num := ∫ x, responseRead P Q G G' w w' r (read H) x ∂ρ
    Tendsto u atTop (𝓝 0) ∧
      (∀ j, (∫ x, read (u j) x ∂π) = 0) ∧
      (∀ᵐ x ∂ρ, Integrable (read H) (P x)) ∧
      Integrable (fun x ↦ ∫ y, read H y ∂P x) ρ ∧
      ((fun x ↦ read H x - ∫ y, read H y ∂P x) =ᵐ[ρ] fun x ↦ G x - r * w x) ∧
      Integrable (responseRead P Q G G' w w' r (read H)) ρ ∧
      freeRatio ρ G' w' - r = num / (∫ x, w' x ∂ρ) ∧
      (0 < freeRatio ρ G' w' - r ↔ 0 < num) ∧
      (freeRatio ρ G' w' - r = 0 ↔ num = 0) ∧
      (freeRatio ρ G' w' - r < 0 ↔ num < 0) := by
  let r := freeRatio π G w
  let g := fun x ↦ G x - r * w x
  have hg : Measurable g := hG.sub (hw.const_mul r)
  have bg (x) : ‖g x‖ ≤ 1 + |r| := by
    calc
      _ ≤ ‖G x‖ + ‖r * w x‖ := norm_sub_le _ _
      _ ≤ 1 + |r| * 1 := by
        rw [norm_mul, Real.norm_eq_abs r]
        exact add_le_add (bG x) (mul_le_mul_of_nonneg_left (bw x) (abs_nonneg r))
      _ = _ := by ring
  obtain ⟨ht, hiP, he⟩ := poisson_of_norm_limit P ρ read u H hg bg hu hs hc
  have hPrw : (fun x ↦ ∫ y, read H y ∂P x) =ᵐ[ρ] fun x ↦ read H x - g x := by
    filter_upwards [he] with x hx
    linarith
  have hPi : Integrable (fun x ↦ ∫ y, read H y ∂P x) ρ :=
    (hH.sub (MinorizedInvariant.bounded_integrable ρ hg bg)).congr hPrw.symm
  have hz : (∫ x, g x ∂π) = 0 := freeRatio_centered π hG hw bG bw pos
  have hcj (j) : (∫ x, read (u j) x ∂π) = 0 := by
    rw [hu j]
    exact term_centered P π hp hg bg hz j
  have hiQ : Integrable (read H) (Q ∘ₘ ρ) := by simpa only [hq] using hH
  have hQi := kernel_integrable Q ρ hiQ
  have hQ : (∫ x, (∫ y, read H y ∂Q x) ∂ρ) = ∫ x, read H x ∂ρ := by
    rw [integral_kernel Q ρ hiQ, hq]
  have iG := MinorizedInvariant.bounded_integrable ρ hG' bG'
  have iw := (MinorizedInvariant.bounded_integrable ρ hw' bw').const_mul r
  have hrw : responseRead P Q G G' w w' r (read H) =ᵐ[ρ]
      (fun x ↦ (G' x - r * w' x) + (∫ y, read H y ∂Q x) - read H x) := by
    filter_upwards [he] with x hx
    change read H x - (∫ y, read H y ∂P x) = G x - r * w x at hx
    dsimp only [responseRead]
    linarith
  have hnumI : Integrable (responseRead P Q G G' w w' r (read H)) ρ :=
    (((iG.sub iw).add hQi).sub hH).congr hrw.symm
  have hnum : (∫ x, responseRead P Q G G' w w' r (read H) x ∂ρ) =
      (∫ x, G' x ∂ρ) - r * ∫ x, w' x ∂ρ := by
    have hsub := integral_sub ((iG.sub iw).add hQi) hH
    have hadd := integral_add (iG.sub iw) hQi
    have hdiff := integral_sub iG iw
    simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd hdiff
    rw [integral_congr_ae hrw, hsub, hadd, hdiff, integral_const_mul, hQ]
    ring
  have hresp : freeRatio ρ G' w' - r =
      (∫ x, responseRead P Q G G' w w' r (read H) x ∂ρ) / (∫ x, w' x ∂ρ) := by
    rw [hnum]
    dsimp only [freeRatio]
    field_simp [ne_of_gt pos']
  refine ⟨ht, hcj, hiP, hPi, he, hnumI, hresp, ?_, ?_, ?_⟩
  · rw [hresp]
    exact div_pos_iff_of_pos_right pos'
  · rw [hresp, div_eq_zero_iff, or_iff_left (ne_of_gt pos')]
  · rw [hresp]
    rw [div_lt_iff₀ pos', zero_mul]

end
end MindFormal.A709SequenceResponse
