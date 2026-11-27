import MindFormal.Tools.A630EncounterLaws.ChoiceIntegral
import MindFormal.Tools.A630EncounterLaws.Calendar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory A617Market
open scoped BigOperators Topology NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C : Type*} [Fintype C] [Nonempty C] [LinearOrder C]

theorem gaussian_choice_standard (u : C → ℝ) {σ : ℝ≥0} (hs : 0 < σ) (a : C) :
    Quantal.response (gaussianErrors σ) u a =
      ∫ z : ℝ, ∏ b : {b : C // b ≠ a},
        normalCDF (z+(u a-u b)/(σ:ℝ)) ∂gaussianReal 0 1 := by
  rw [gaussian_choice_integral u hs a,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  rfl

theorem gaussian_response_tendsto (u : ℕ → C → ℝ) (v : C → ℝ)
    (σ : ℕ → ℝ≥0) {s : ℝ≥0} (hs : 0 < s) (hσ : ∀ n, 0 < σ n)
    (hu : Tendsto u atTop (𝓝 v)) (hscale : Tendsto σ atTop (𝓝 s)) :
    Tendsto (fun n ↦ Quantal.response (gaussianErrors (σ n)) (u n)) atTop
      (𝓝 (Quantal.response (gaussianErrors s) v)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  simp_rw [gaussian_choice_standard _ (hσ _) a]
  rw [gaussian_choice_standard _ hs a]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
  · intro n
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro b _
    exact normalCDF_continuous.measurable.comp (measurable_id.add_const _)
  · exact integrable_const _
  · intro n
    filter_upwards [] with z
    rw [Real.norm_eq_abs,abs_of_nonneg]
    · calc
        _ ≤ ∏ _b : {b : C // b ≠ a}, (1:ℝ) := Finset.prod_le_prod₀
          (fun _ _ ↦ (normalCDF_pos _).le) (fun _ _ ↦ cdf_le_one _ _)
        _ = 1 := by simp
    · exact Finset.prod_nonneg fun b _ ↦ (normalCDF_pos _).le
  · filter_upwards [] with z
    apply tendsto_finsetProd
    intro b _
    apply normalCDF_continuous.tendsto _ |>.comp
    apply tendsto_const_nhds.add
    exact ((tendsto_pi_nhds.mp hu a).sub (tendsto_pi_nhds.mp hu b)).div
      ((NNReal.continuous_coe.tendsto _).comp hscale) (by exact_mod_cast hs.ne')

theorem gaussian_response_continuous {s : ℝ≥0} (hs : 0 < s) :
    Continuous (Quantal.response (gaussianErrors s) : (C → ℝ) → C → ℝ) := by
  apply continuous_iff_seqContinuous.mpr
  intro u v hu
  exact gaussian_response_tendsto u v (fun _ ↦ s) hs (fun _ ↦ hs) hu tendsto_const_nhds

theorem gaussian_rescale (u : C → ℝ) {s : ℝ≥0} (hs : 0 < s) :
    Quantal.response (gaussianErrors s) u =
      Quantal.response (gaussianErrors 1) (fun a ↦ u a/(s:ℝ)) := by
  funext a
  rw [gaussian_choice_standard u hs a,
    gaussian_choice_standard _ (by norm_num : (0:ℝ≥0)<1) a]
  apply integral_congr_ae
  filter_upwards [] with z
  apply Finset.prod_congr rfl
  intro b _
  simp only [NNReal.coe_one,div_one]
  congr 2
  ring

def centered (u : C → ℝ) : Prop := ∑ a, u a=0

theorem centered_identifies {u v : C → ℝ} (hu : centered u) (hv : centered v)
    (hp : Quantal.response (gaussianErrors 1) u = Quantal.response (gaussianErrors 1) v) : u=v := by
  have hc := (Quantal.gaussian_response_identifies (fun _ : C ↦ (1:ℝ≥0))
    (fun _ ↦ by norm_num) u v).mp (by simpa [gaussianErrors] using hp)
  have hd (a : C) : (Fintype.card C:ℝ)*(u a-v a)=0 := by
    calc
      _ = ∑ b : C, ((u a-u b)-(v a-v b)) := by
        simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        dsimp [centered] at hu hv
        rw [hu,hv]
        ring
      _ = 0 := by simp only [hc,sub_self,Finset.sum_const_zero]
  funext a
  have hcard : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp (hd a)).resolve_left hcard)

/-- On any compact centered set the Gaussian response has a continuous
inverse on its image. Existence of the limiting mean is obtained from
compactness; it is not supplied as a premise. -/
theorem compact_response_convergence (K : Set (C → ℝ)) (hK : IsCompact K)
    (center : ∀ u ∈ K, centered u) (u : ℕ → C → ℝ) (hu : ∀ n, u n ∈ K) :
    (∃ p, Tendsto (fun n ↦ Quantal.response (gaussianErrors 1) (u n)) atTop (𝓝 p)) ↔
      ∃ v, Tendsto u atTop (𝓝 v) := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨v,hv,φ,hφ,hvlim⟩ := hK.tendsto_subseq hu
    have hvp : Quantal.response (gaussianErrors 1) v=p :=
      tendsto_nhds_unique
        ((gaussian_response_continuous (by norm_num : (0:ℝ≥0)<1)).tendsto v |>.comp hvlim)
        (hp.comp hφ.tendsto_atTop)
    refine ⟨v,hK.tendsto_nhds_of_unique_mapClusterPt (.of_forall hu) ?_⟩
    intro w hw hc
    have hwp : Quantal.response (gaussianErrors 1) w=p := by
      have hcl := hc.continuousAt_comp
        (gaussian_response_continuous (by norm_num : (0:ℝ≥0)<1)).continuousAt
      let l := 𝓝 (Quantal.response (gaussianErrors 1) w) ⊓
        map (fun n ↦ Quantal.response (gaussianErrors 1) (u n)) atTop
      have : l.NeBot := hcl
      exact tendsto_nhds_unique (f:=id) (l:=l)
        (tendsto_id.mono_left inf_le_left)
        (tendsto_id.mono_left (inf_le_right.trans hp))
    exact centered_identifies (center w hw) (center v hv) (hwp.trans hvp.symm)
  · rintro ⟨v,hv⟩
    exact ⟨_,(gaussian_response_continuous (by norm_num : (0:ℝ≥0)<1)).tendsto v |>.comp hv⟩

omit [Fintype C] [Nonempty C] [LinearOrder C] in
theorem filter_tendsto (h z : ℕ → C → ℝ) {q b : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (step : ∀ n a, z (n+1) a=q*z n a+(1-q)*b*h (n+1) a)
    (v : C → ℝ) (hv : Tendsto h atTop (𝓝 v)) :
    Tendsto z atTop (𝓝 (fun a ↦ b*v a)) := by
  apply tendsto_pi_nhds.mpr
  intro a
  let e := fun n ↦ |z n a-b*v a|
  let δ := fun n ↦ |(1-q)*b*(h (n+1) a-v a)|
  have hs (n : ℕ) : e (n+1) ≤ q*e n+δ n := by
    dsimp [e,δ]
    rw [step]
    have he : q*z n a+(1-q)*b*h (n+1) a-b*v a=
        q*(z n a-b*v a)+(1-q)*b*(h (n+1) a-v a) := by ring
    rw [he]
    simpa only [abs_mul,abs_of_nonneg hq] using abs_add_le
      (q*(z n a-b*v a)) ((1-q)*b*(h (n+1) a-v a))
  have hd : Tendsto δ atTop (𝓝 0) := by
    have hshift := ((tendsto_pi_nhds.mp hv a).comp (tendsto_add_atTop_nat 1))
    simpa [δ] using ((hshift.sub_const (v a)).const_mul ((1-q)*b)).abs
  have he := recurrence_tendsto e δ hq hq1 (fun _ ↦ abs_nonneg _) hs hd
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [e,Real.norm_eq_abs] using he)

omit [Fintype C] [Nonempty C] [LinearOrder C] in
theorem filter_convergence_iff (h z : ℕ → C → ℝ) {q b : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hb : 0 < b)
    (step : ∀ n a, z (n+1) a=q*z n a+(1-q)*b*h (n+1) a) :
    (∃ v, Tendsto h atTop (𝓝 v)) ↔ ∃ v, Tendsto z atTop (𝓝 v) := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨_,filter_tendsto h z hq hq1 step v hv⟩
  · rintro ⟨v,hv⟩
    refine ⟨fun a ↦ (v a-q*v a)/((1-q)*b), ?_⟩
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply tendsto_pi_nhds.mpr
    intro a
    have ht := (((tendsto_pi_nhds.mp hv a).comp (tendsto_add_atTop_nat 1)).sub
      ((tendsto_pi_nhds.mp hv a).const_mul q)).div_const ((1-q)*b)
    convert ht using 1
    funext n
    dsimp only [Function.comp_apply]
    rw [step]
    have hn : (1-q)*b ≠ 0 := mul_ne_zero (by linarith) hb.ne'
    apply (eq_div_iff hn).mpr
    ring

omit [Fintype C] [Nonempty C] [LinearOrder C] in
theorem filter_bounded (h z : ℕ → C → ℝ) {q b H R : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hb : 0 ≤ b)
    (bounds : ∀ n a, |h n a| ≤ H) (hR : b*H ≤ R) (initial : ∀ a, |z 0 a| ≤ R)
    (step : ∀ n a, z (n+1) a=q*z n a+(1-q)*b*h (n+1) a) :
    ∀ n a, |z n a| ≤ R := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih =>
    intro a
    rw [step]
    calc
      _ ≤ |q*z n a|+|(1-q)*b*h (n+1) a| := abs_add_le _ _
      _ = q*|z n a|+(1-q)*b*|h (n+1) a| := by
        simp only [abs_mul,abs_of_nonneg hq,abs_of_nonneg (sub_nonneg.mpr hq1),
          abs_of_nonneg hb]
      _ ≤ q*R+(1-q)*(b*H) := by
        nlinarith [mul_le_mul_of_nonneg_left (ih a) hq,
          mul_le_mul_of_nonneg_left (bounds (n+1) a) (mul_nonneg (sub_nonneg.mpr hq1) hb)]
      _ ≤ R := by nlinarith [mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hq1)]

/-- Bounded centered means and a convergent positive noise scale give
the full converse from act convergence, including a scale that changes
at every finite-start exposure. -/
theorem scaled_response_convergence_iff (z : ℕ → C → ℝ) (σ : ℕ → ℝ≥0)
    {s : ℝ≥0} {lo R : ℝ} (hs : 0 < s) (hlo : 0 < lo)
    (lower : ∀ n, lo ≤ (σ n:ℝ)) (hscale : Tendsto σ atTop (𝓝 s))
    (center : ∀ n, centered (z n)) (bound : ∀ n a, |z n a| ≤ R) :
    (∃ p, Tendsto (fun n ↦ Quantal.response (gaussianErrors (σ n)) (z n)) atTop (𝓝 p)) ↔
      ∃ v, Tendsto z atTop (𝓝 v) := by
  have hσ (n : ℕ) : 0 < σ n := by exact_mod_cast hlo.trans_le (lower n)
  let u := fun n a ↦ z n a/(σ n:ℝ)
  let K : Set (C → ℝ) := {v | centered v} ∩ Icc (fun _ ↦ -R/lo) (fun _ ↦ R/lo)
  have hK : IsCompact K := by
    apply IsCompact.inter_left isCompact_Icc
    exact isClosed_eq (by fun_prop) continuous_const
  have hu (n : ℕ) : u n ∈ K := by
    refine ⟨?_,?_⟩
    · dsimp [centered,u]
      rw [← Finset.sum_div,center n,zero_div]
    · have hR : 0 ≤ R := (abs_nonneg (z n (Classical.choice inferInstance))).trans
          (bound n _)
      constructor <;> intro a
      · have he : |u n a| ≤ R/lo := by
          dsimp [u]
          rw [abs_div,abs_of_pos (show (0:ℝ)<σ n from hσ n)]
          exact div_le_div₀ hR (bound n a) hlo (lower n)
        simpa only [neg_div] using (abs_le.mp he).1
      · dsimp [u]
        apply (le_abs_self _).trans
        rw [abs_div,abs_of_pos (show (0:ℝ)<σ n from hσ n)]
        exact div_le_div₀ hR (bound n a) hlo (lower n)
  have he (n : ℕ) : Quantal.response (gaussianErrors (σ n)) (z n)=
      Quantal.response (gaussianErrors 1) (u n) := gaussian_rescale _ (hσ n)
  simp_rw [he]
  rw [compact_response_convergence K hK (fun _ hv ↦ hv.1) u hu]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun a ↦ v a*(s:ℝ),tendsto_pi_nhds.mpr fun a ↦ ?_⟩
    have ht := (tendsto_pi_nhds.mp hv a).mul ((NNReal.continuous_coe.tendsto _).comp hscale)
    have he (n : ℕ) : u n a*(σ n:ℝ)=z n a :=
      div_mul_cancel₀ _ (by exact_mod_cast (hσ n).ne')
    convert ht using 1
    funext n
    exact (he n).symm
  · rintro ⟨v,hv⟩
    refine ⟨fun a ↦ v a/(s:ℝ),tendsto_pi_nhds.mpr fun a ↦ ?_⟩
    exact (tendsto_pi_nhds.mp hv a).div ((NNReal.continuous_coe.tendsto _).comp hscale)
      (by exact_mod_cast hs.ne')

end
end MindFormal.A630EncounterLaws
