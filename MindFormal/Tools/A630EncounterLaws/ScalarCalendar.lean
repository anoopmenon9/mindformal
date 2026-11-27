import MindFormal.Tools.A630EncounterLaws.ResponseConvergence
import MindFormal.Tools.A617Market.AuctionPractice

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630EncounterLaws
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory A617Market
open scoped BigOperators Topology NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {C : Type*} [Fintype C] [Nonempty C] [LinearOrder C]

def average (u : C → ℝ) : ℝ := (∑ a,u a)/(Fintype.card C:ℝ)
def centerVector (u : C → ℝ) : C → ℝ := fun a ↦ u a-average u

omit [LinearOrder C] in
theorem centerVector_centered (u : C → ℝ) : centered (centerVector u) := by
  have hc : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered,centerVector,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,average]
  field_simp
  ring

omit [Fintype C] [Nonempty C] [LinearOrder C] in
def retainedMean (q b : ℝ) (h : ℕ → C → ℝ) (initial : C → ℝ) : ℕ → C → ℝ
  | 0 => initial
  | n+1 => fun a ↦ q*retainedMean q b h initial n a+(1-q)*b*h (n+1) a

omit [LinearOrder C] [Nonempty C] in
theorem retainedMean_centered (q b : ℝ) (h : ℕ → C → ℝ) (initial : C → ℝ)
    (hi : centered initial) (hh : ∀ n, centered (h n)) :
    ∀ n, centered (retainedMean q b h initial n) := by
  intro n
  induction n with
  | zero => exact hi
  | succ n ih =>
    simp only [centered,retainedMean,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [ih,hh (n+1)]
    ring

def retainedVariance (q : ℝ) (blank : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  Auction.practiceVariance q blank (n+1)

omit [Fintype C] [Nonempty C] [LinearOrder C] in
theorem retainedVariance_lower (q : ℝ) (blank : ℝ≥0) (n : ℕ) :
    blank ≤ retainedVariance q blank n := by
  have hj : n ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have hh := Finset.single_le_sum (f:=fun j ↦
    NNReal.mk ((q^((n+1)-1-j))^2) (sq_nonneg _)*blank) (fun _ _ ↦ by positivity) hj
  simpa only [retainedVariance,Auction.practiceVariance,Nat.add_sub_cancel,
    Nat.sub_self,pow_zero,one_pow,show NNReal.mk 1 (by positivity)=1 from rfl,one_mul] using hh

omit [Fintype C] [Nonempty C] [LinearOrder C] in
theorem retention_square {q : ℝ} (hq : 0 ≤ q) (hq1 : q<1) : 0 ≤ q^2 ∧ q^2<1 :=
  ⟨sq_nonneg _,by nlinarith⟩

omit [Fintype C] [Nonempty C] [LinearOrder C] in
theorem retainedVariance_tendsto {q : ℝ} (hq : 0 ≤ q) (hq1 : q<1) (blank : ℝ≥0) :
    Tendsto (fun n ↦ (retainedVariance q blank n:ℝ)) atTop
      (𝓝 ((blank:ℝ)/(1-q^2))) := by
  have hq2 := retention_square hq hq1
  have hp : Tendsto (fun n : ℕ ↦ q^(2*(n+1))) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hq2.1 hq2.2).comp (tendsto_add_atTop_nat 1)
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub hp).const_mul ((blank:ℝ)/(1-q^2))
  simpa only [retainedVariance,Auction.practiceVariance_formula q blank _ (ne_of_lt hq2.2),
    sub_zero,mul_one] using ht

/-- The finite-start noise is computed from all retained blank increments.
Its positive lower bound is derived, rather than assumed for inversion. -/
theorem scalar_calendar_iff (h : ℕ → C → ℝ) (initial : C → ℝ)
    (center : ∀ n, centered (h n)) (hi : centered initial)
    {q b H : ℝ} (hq : 0 ≤ q) (hq1 : q<1) (hb : 0<b)
    (bounded : ∀ n a, |h n a| ≤ H) (blank : ℝ≥0) (hblank : 0<blank) :
    let z := retainedMean q b h initial
    let σ := fun n ↦ NNReal.sqrt (retainedVariance q blank n)
    ((∃ v, Tendsto h atTop (𝓝 v)) ↔ ∃ v, Tendsto z atTop (𝓝 v)) ∧
      ((∃ v, Tendsto z atTop (𝓝 v)) ↔
        ∃ p, Tendsto (fun n ↦ Quantal.response (gaussianErrors (σ n)) (z (n+1))) atTop (𝓝 p)) := by
  dsimp only
  let z := retainedMean q b h initial
  have hstep (n : ℕ) (a : C) : z (n+1) a=q*z n a+(1-q)*b*h (n+1) a := rfl
  refine ⟨filter_convergence_iff h z hq hq1 hb hstep,?_⟩
  let v : ℝ≥0 := ⟨(blank:ℝ)/(1-q^2),by
    exact div_nonneg blank.coe_nonneg (sub_pos.mpr (retention_square hq hq1).2).le⟩
  have hv : 0<v := by
    change (0:ℝ) < (blank:ℝ)/(1-q^2)
    exact div_pos hblank (sub_pos.mpr (retention_square hq hq1).2)
  have hvar : Tendsto (retainedVariance q blank) atTop (𝓝 v) := by
    exact NNReal.isEmbedding_coe.tendsto_nhds_iff.mpr (retainedVariance_tendsto hq hq1 blank)
  have hs := NNReal.continuous_sqrt.tendsto v |>.comp hvar
  have hlo : (0:ℝ)<NNReal.sqrt blank := by exact_mod_cast NNReal.sqrt_pos.mpr hblank
  have hl (n : ℕ) : (NNReal.sqrt blank:ℝ) ≤ NNReal.sqrt (retainedVariance q blank n) := by
    exact_mod_cast NNReal.sqrt_le_sqrt.mpr (retainedVariance_lower q blank n)
  let R := max ‖initial‖ (b*H)
  have hin (a : C) : |z 0 a| ≤ R := by
    have hh : |initial a| ≤ ‖initial‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm initial a
    exact hh.trans (le_max_left _ _)
  have hbnd := filter_bounded h z hq hq1.le hb.le bounded (le_max_right _ _) hin hstep
  have hc := retainedMean_centered q b h initial hi center
  have he := scaled_response_convergence_iff (fun n ↦ z (n+1))
    (fun n ↦ NNReal.sqrt (retainedVariance q blank n)) (NNReal.sqrt_pos.mpr hv) hlo hl hs
      (fun n ↦ hc (n+1)) (fun n a ↦ hbnd (n+1) a)
  rw [he]
  constructor <;> rintro ⟨w,hw⟩
  · exact ⟨w,hw.comp (tendsto_add_atTop_nat 1)⟩
  · exact ⟨w,(tendsto_add_atTop_iff_nat 1).mp hw⟩

end
end MindFormal.A630EncounterLaws
