import MindFormal.Chapters.Ch07.CoupledRecall
import MindFormal.Chapters.Ch07Concepts.FiniteProtocols
import MindFormal.Tools.FiniteMargins
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Finite-exposure spacing kernel and the final binding tail. Presentation
measures are finite weighted durations, shared by both histories. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators
namespace SpacingKernel

def kernel (beta z : ℝ) := Real.exp (-z)*(beta/18+((1-beta)/3+beta/18)*z)
def peak (beta : ℝ) := 6*(1-beta)/(6-5*beta)

theorem kernel_deriv (beta z : ℝ) : HasDerivAt (kernel beta)
    (Real.exp (-z)*(6*(1-beta)-(6-5*beta)*z)/18) z := by
  convert (((hasDerivAt_id z).neg.exp).mul
    ((((hasDerivAt_id z).const_mul ((1-beta)/3+beta/18)).const_add (beta/18)))) using 1
  · rfl
  · dsimp only [id_eq,Pi.neg_apply]
    ring

theorem increasing {beta : ℝ} (hb : beta < 1) :
    StrictMonoOn (kernel beta) (Iio (peak beta)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio _) (by unfold kernel; fun_prop)
  intro z hz
  rw [interior_Iio] at hz
  rw [(kernel_deriv beta z).deriv]
  have hd : 0 < 6-5*beta := by linarith
  have h := (lt_div_iff₀ hd).mp hz
  exact div_pos (mul_pos (Real.exp_pos _) (by linarith)) (by norm_num)

theorem age_decreases : AntitoneOn (fun t : ℝ ↦ t*Real.exp (-t)) (Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by fun_prop) (by fun_prop)
  intro t ht
  have hd := (hasDerivAt_id t).mul (hasDerivAt_id t).neg.exp
  have hd' : HasDerivAt (fun t : ℝ ↦ t*Real.exp (-t))
      (Real.exp (-t)-t*Real.exp (-t)) t := by
    convert hd using 1
    · rfl
    · dsimp only [id_eq,Pi.neg_apply]
      ring
  rw [hd'.deriv]
  rw [interior_Ici] at ht
  have ht' : 1 < t := ht
  nlinarith [Real.exp_pos (-t)]

/-- Finite exposure plus compact support derives all kernel integrability. -/
theorem compact_integrable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] (mu : Measure X) [IsFiniteMeasure mu] (S : Set X)
    (hS : IsCompact S) (hm : MeasurableSet S) (hs : ∀ᵐ x ∂mu, x ∈ S)
    (f : X → ℝ) (hf : Continuous f) : Integrable f mu := by
  have hi := hf.continuousOn.integrableOn_of_subset_isCompact hS hm
    (Subset.refl S) (measure_ne_top mu S)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi

theorem positive_integral {X : Type*} [MeasurableSpace X] (mu : Measure X)
    {f : X → ℝ} (hm : 0 < mu univ) (hi : Integrable f mu)
    (hp : ∀ᵐ x ∂mu, 0 < f x) : 0 < ∫ x, f x ∂mu := by
  have hn : 0 ≤ᵐ[mu] f := hp.mono fun _ h ↦ h.le
  have hne : (∫ x, f x ∂mu) ≠ 0 := by
    intro hz
    have hae := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
    have hf : ∀ᵐ x ∂mu, False := by
      filter_upwards [hp,hae] with x hx hzero
      exact hx.ne' hzero
    have hz' : mu univ=0 := by simpa using (ae_iff.mp hf)
    exact hm.ne' hz'
  exact lt_of_le_of_ne (integral_nonneg_of_ae hn) (Ne.symm hne)

def activityEnd (first second : Measure ℝ) (B d ell : ℝ) :=
  ((∫ s, Real.exp (-(ell+B+d-s)) ∂first)+
    (∫ s, Real.exp (-(B+d-s)) ∂second))/3

def traceEnd (first second : Measure ℝ) (B d ell : ℝ) :=
  ((∫ s, (ell+B+d-s)*Real.exp (-(ell+B+d-s)) ∂first)+
    (∫ s, (B+d-s)*Real.exp (-(B+d-s)) ∂second))/3

def tail (first second : Measure ℝ) (B d ell : ℝ) :=
  activityEnd first second B d ell*traceEnd first second B d ell/2+
    (activityEnd first second B d ell)^2/4

def coefficient (first second : Measure ℝ) (beta B d within ell : ℝ) :=
  within+(∫ p : ℝ×ℝ, kernel beta (ell+p.2-p.1) ∂first.prod second)-
    beta*tail first second B d ell

theorem tail_nonincreasing (first second : Measure ℝ)
    [IsFiniteMeasure first] [IsFiniteMeasure second] {A B d m s : ℝ}
    (hfirst : ∀ᵐ t ∂first, t ∈ Icc (-A) 0)
    (hsecond : ∀ᵐ t ∂second, t ∈ Icc 0 B)
    (hB : 0 ≤ B) (hd : 1 ≤ d) (hm : 0 ≤ m) (hms : m ≤ s) :
    tail first second B d s ≤ tail first second B d m := by
  have i1 (f : ℝ → ℝ) (hf : Continuous f) : Integrable f first :=
    compact_integrable first (Icc (-A) 0) isCompact_Icc measurableSet_Icc hfirst f hf
  have i2 (f : ℝ → ℝ) (hf : Continuous f) : Integrable f second :=
    compact_integrable second (Icc 0 B) isCompact_Icc measurableSet_Icc hsecond f hf
  have hx : activityEnd first second B d s ≤ activityEnd first second B d m := by
    unfold activityEnd
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add _ le_rfl
    apply integral_mono_ae (i1 _ (by fun_prop)) (i1 _ (by fun_prop))
    filter_upwards with t
    exact Real.exp_le_exp.mpr (by linarith)
  have hr : traceEnd first second B d s ≤ traceEnd first second B d m := by
    unfold traceEnd
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply add_le_add _ le_rfl
    apply integral_mono_ae (i1 _ (by fun_prop)) (i1 _ (by fun_prop))
    filter_upwards [hfirst] with t ht
    apply age_decreases
    · change 1 ≤ m+B+d-t
      linarith [ht.2]
    · change 1 ≤ s+B+d-t
      linarith [ht.2]
    · linarith
  have hx0 (ell : ℝ) : 0 ≤ activityEnd first second B d ell := by
    unfold activityEnd
    positivity
  have hr0 : 0 ≤ traceEnd first second B d s := by
    unfold traceEnd
    apply div_nonneg _ (by norm_num)
    apply add_nonneg
    · apply integral_nonneg_of_ae
      filter_upwards [hfirst] with t ht
      exact mul_nonneg (by linarith [ht.2]) (Real.exp_pos _).le
    · apply integral_nonneg_of_ae
      filter_upwards [hsecond] with t ht
      exact mul_nonneg (by linarith [ht.2]) (Real.exp_pos _).le
  unfold tail
  have hp := mul_le_mul hx hr hr0 (hx0 m)
  have hsq : (activityEnd first second B d s)^2 ≤ (activityEnd first second B d m)^2 :=
    sq_le_sq₀ (hx0 s) (hx0 m) |>.mpr hx
  linarith

/-- Equal finite blocks, common d≥1 and every spaced separation below
z*: the complete finite-delay coefficient gap is strictly positive. -/
theorem finite_advantage (first second : Measure ℝ)
    [IsFiniteMeasure first] [IsFiniteMeasure second] {A B d m s beta within : ℝ}
    (hfirst : ∀ᵐ t ∂first, t ∈ Icc (-A) 0)
    (hsecond : ∀ᵐ t ∂second, t ∈ Icc 0 B)
    (hpositive : 0 < (first.prod second) univ)
    (hB : 0 ≤ B) (hd : 1 ≤ d) (hm : 0 ≤ m) (hms : m < s)
    (hb0 : 0 ≤ beta) (hb1 : beta < 1)
    (interval : ∀ᵐ p : ℝ×ℝ ∂first.prod second, s+p.2-p.1 < peak beta) :
    coefficient first second beta B d within m < coefficient first second beta B d within s ∧
    coefficient first second beta B d within s-coefficient first second beta B d within m =
      (∫ p : ℝ×ℝ, (kernel beta (s+p.2-p.1)-kernel beta (m+p.2-p.1))
        ∂first.prod second)+beta*(tail first second B d m-tail first second B d s) := by
  have hsupp : ∀ᵐ p : ℝ×ℝ ∂first.prod second, p ∈ (Icc (-A) 0)×ˢ(Icc 0 B) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).mpr
    filter_upwards [hfirst] with x hx
    filter_upwards [hsecond] with y hy using ⟨hx,hy⟩
  have hi (ell : ℝ) : Integrable (fun p : ℝ×ℝ ↦ kernel beta (ell+p.2-p.1))
      (first.prod second) :=
    compact_integrable _ _ (isCompact_Icc.prod isCompact_Icc)
      (measurableSet_Icc.prod measurableSet_Icc) hsupp _ (by unfold kernel; fun_prop)
  have hp : 0 < ∫ p : ℝ×ℝ, (kernel beta (s+p.2-p.1)-kernel beta (m+p.2-p.1))
      ∂first.prod second := by
    apply positive_integral _ hpositive ((hi s).sub (hi m))
    filter_upwards [interval] with p hp
    apply sub_pos.mpr
    exact increasing hb1 (by linarith : m+p.2-p.1 < peak beta) hp (by linarith)
  have ht := tail_nonincreasing first second hfirst hsecond hB hd hm hms.le
  have hnon := mul_nonneg hb0 (sub_nonneg.mpr ht)
  have heq : coefficient first second beta B d within s-coefficient first second beta B d within m =
      (∫ p : ℝ×ℝ, (kernel beta (s+p.2-p.1)-kernel beta (m+p.2-p.1))
        ∂first.prod second)+beta*(tail first second B d m-tail first second B d s) := by
    rw [integral_sub (hi s) (hi m)]
    unfold coefficient
    ring
  exact ⟨by linarith,heq⟩

end SpacingKernel
end
end MindFormal
