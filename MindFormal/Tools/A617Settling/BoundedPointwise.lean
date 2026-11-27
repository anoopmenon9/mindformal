import MindFormal.Tools.A617Market.ErgodicPointwise
set_option linter.style.header false

/-! Pointwise convergence without assuming the desired ergodic component. -/
namespace MindFormal.A617Settling.ErgodicComponents
noncomputable section
open Set MeasureTheory Filter Topology
open A617Market.ErgodicAverage
attribute [local instance] Classical.propDecidable
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

def upper (T : S → S) (f : S → ℝ) (x : S) : ℝ :=
  limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop

theorem upper_measurable {T : S → S} {f : S → ℝ}
    (hT : Measurable T) (hf : Measurable f) : Measurable (upper T f) :=
  Measurable.limsup (fun n ↦ average_measurable hT hf n)

omit [MeasurableSpace S] in
theorem upper_bound (T : S → S) (f : S → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) (x : S) : |upper T f x| ≤ C := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ birkhoffAverage ℝ T f n x) :=
    isBoundedUnder_of ⟨C, fun n ↦ (le_abs_self _).trans (average_bound T f hC hb n x)⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ birkhoffAverage ℝ T f n x) :=
    isBoundedUnder_of ⟨-C, fun n ↦ (abs_le.mp (average_bound T f hC hb n x)).1⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_limsup_of_le hu fun b hh ↦ by
      obtain ⟨n, hn⟩ := hh.exists
      exact (abs_le.mp (average_bound T f hC hb n x)).1.trans hn
  · exact limsup_le_of_le hl.isCobounded_flip
      (.of_forall fun n ↦ (abs_le.mp (average_bound T f hC hb n x)).2)

omit [MeasurableSpace S] in
theorem upper_invariant (T : S → S) (f : S → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) : upper T f ∘ T = upper T f := by
  funext x
  exact limsup_invariant T f hC hb x

theorem integral_upper_le {T : S → S} {f : S → ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hf : Measurable f) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    (∫ x, upper T f x ∂μ) ≤ ∫ x, f x ∂μ := by
  let g := upper T f
  have hg : Measurable g := upper_measurable hT.measurable hf
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using upper_bound T f hC hb x)
  have hiter (n : ℕ) (x : S) : g (T^[n] x) = g x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', show g (T (T^[n] x)) = g (T^[n] x) from
        congrFun (upper_invariant T f hC hb) (T^[n] x), ih]
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hevent : ∀ x, ∃ n, 0 < birkhoffSum T (fun y ↦ f y-g y+δ) n x := by
    intro x
    have hl : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ birkhoffAverage ℝ T f n x) :=
      isBoundedUnder_of ⟨-C, fun n ↦ (abs_le.mp (average_bound T f hC hb n x)).1⟩
    have hh := frequently_lt_of_lt_limsup hl.isCobounded_flip
      (show g x-δ < limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop by
        change g x-δ < g x
        linarith)
    obtain ⟨n, hn, hp⟩ := (hh.and_eventually (eventually_ge_atTop 1)).exists
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hp
    refine ⟨n, ?_⟩
    have hsum : birkhoffSum T (fun y ↦ f y-g y+δ) n x =
        birkhoffSum T f n x-(n : ℝ)*g x+(n : ℝ)*δ := by
      simp [birkhoffSum, hiter, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsum]
    have hav : g x-δ < birkhoffSum T f n x/(n : ℝ) := by
      simpa only [birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul] using hn
    have hh' := (lt_div_iff₀ hn0).mp hav
    nlinarith
  have hh := maximal hT ((hi.sub hgi).add (integrable_const δ))
    ((hf.sub hg).add measurable_const)
  have heq : ({x | ∃ n, 0 < birkhoffSum T (fun y ↦ f y-g y+δ) n x}).indicator
      (fun y ↦ f y-g y+δ) = fun y ↦ f y-g y+δ := by
    funext x
    exact Set.indicator_of_mem
      (show x ∈ {x | ∃ n, 0 < birkhoffSum T (fun y ↦ f y-g y+δ) n x} from hevent x) _
  change 0 ≤ ∫ x, ({x | ∃ n, 0 < birkhoffSum T (fun y ↦ f y-g y+δ) n x}).indicator
    (fun y ↦ f y-g y+δ) x ∂μ at hh
  rw [heq] at hh
  change 0 ≤ ∫ x, (f-g) x+δ ∂μ at hh
  rw [integral_add (hi.sub hgi) (integrable_const δ)] at hh
  change 0 ≤ (∫ x, f x-g x ∂μ)+(∫ _x : S, δ ∂μ) at hh
  rw [integral_sub hi hgi, integral_const] at hh
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hh
  linarith

/-- Bounded Birkhoff convergence for an arbitrary invariant probability.
The maximal inequality is applied to f minus its own invariant limsup. -/
theorem bounded_pointwise {T : S → S} {f : S → ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hf : Measurable f) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (upper T f x)) := by
  have hn : ∀ x, |(-f) x| ≤ C := fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hb x
  let g := upper T f
  let k := upper T (-f)
  have hgi : Integrable g μ := Integrable.of_bound
    (upper_measurable hT.measurable hf).aestronglyMeasurable C
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using upper_bound T f hC hb x)
  have hki : Integrable k μ := Integrable.of_bound
    (upper_measurable hT.measurable hf.neg).aestronglyMeasurable C
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using upper_bound T (-f) hC hn x)
  have hnon (x : S) : 0 ≤ g x+k x := by
    have hu : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ birkhoffAverage ℝ T f n x) :=
      isBoundedUnder_of ⟨C, fun n ↦ (le_abs_self _).trans (average_bound T f hC hb n x)⟩
    have hl : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ birkhoffAverage ℝ T f n x) :=
      isBoundedUnder_of ⟨-C, fun n ↦ (abs_le.mp (average_bound T f hC hb n x)).1⟩
    have hnu : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ birkhoffAverage ℝ T (-f) n x) :=
      isBoundedUnder_of ⟨C, fun n ↦ (le_abs_self _).trans (average_bound T (-f) hC hn n x)⟩
    have hnl : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ birkhoffAverage ℝ T (-f) n x) :=
      isBoundedUnder_of ⟨-C, fun n ↦ (abs_le.mp (average_bound T (-f) hC hn n x)).1⟩
    have hh := limsup_add_le hl hu hnl.isCobounded_flip hnu
    change limsup (fun n ↦ birkhoffAverage ℝ T f n x+birkhoffAverage ℝ T (-f) n x) atTop ≤
      upper T f x+upper T (-f) x at hh
    simpa only [birkhoffAverage_neg_apply, add_neg_cancel, limsup_const] using hh
  have hz : (∫ x, g x+k x ∂μ) = 0 := by
    apply le_antisymm
    · rw [integral_add hgi hki]
      have h1 := integral_upper_le hT hf hC hb
      have h2 := integral_upper_le hT hf.neg hC hn
      simp only [Pi.neg_apply] at h2
      rw [integral_neg] at h2
      change (∫ x, g x ∂μ) ≤ _ at h1
      change (∫ x, k x ∂μ) ≤ _ at h2
      linarith
    · exact integral_nonneg hnon
  have hae := (integral_eq_zero_iff_of_nonneg hnon (hgi.add hki)).mp hz
  filter_upwards [hae] with x hx
  have he : k x = -g x := by change g x+k x=0 at hx; linarith
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hh : limsup (fun n ↦ birkhoffAverage ℝ T (-f) n x) atTop < -a := by
      change k x < -a
      rw [he]
      linarith
    have hu : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ birkhoffAverage ℝ T (-f) n x) :=
      isBoundedUnder_of ⟨C, fun n ↦ (le_abs_self _).trans (average_bound T (-f) hC hn n x)⟩
    filter_upwards [eventually_lt_of_limsup_lt hh hu] with n hh'
    simp only [birkhoffAverage_neg_apply] at hh'
    linarith
  · intro a ha
    have hu : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ birkhoffAverage ℝ T f n x) :=
      isBoundedUnder_of ⟨C, fun n ↦ (le_abs_self _).trans (average_bound T f hC hb n x)⟩
    exact eventually_lt_of_limsup_lt ha hu

end
end MindFormal.A617Settling.ErgodicComponents
