import MindFormal.Tools.A617Market.ErgodicMaximal

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.A617Market.ErgodicAverage
noncomputable section
open Set MeasureTheory Filter Topology
attribute [local instance] Classical.propDecidable

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

omit [MeasurableSpace S] in
theorem average_bound (T : S → S) (f : S → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x,|f x| ≤ C) (n : ℕ) (x : S) :
    |birkhoffAverage ℝ T f n x| ≤ C := by
  cases n with
  | zero => simpa using hC
  | succ n =>
    have hn : (0:ℝ) < n+1 := by positivity
    have hs : |birkhoffSum T f (n+1) x| ≤ ((n+1:ℕ):ℝ)*C := by
      unfold birkhoffSum
      calc
        _ ≤ ∑ k ∈ Finset.range (n+1),|f (T^[k] x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range (n+1),C := Finset.sum_le_sum fun k _ ↦ hb _
        _ = _ := by simp
    change |((n+1:ℕ):ℝ)⁻¹*birkhoffSum T f (n+1) x| ≤ C
    rw [← div_eq_inv_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (n+1): (0:ℝ) ≤ (n+1:ℕ)),
      div_le_iff₀ (by positivity)]
    simpa only [mul_comm] using hs

theorem average_measurable {T : S → S} {f : S → ℝ}
    (hT : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (birkhoffAverage ℝ T f n) := by
  unfold birkhoffAverage birkhoffSum
  exact (Finset.measurable_sum _ fun k _ ↦ hf.comp (hT.iterate k)).const_smul ((n:ℝ)⁻¹)

omit [MeasurableSpace S] in
theorem limsup_invariant (T : S → S) (f : S → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ x,|f x| ≤ C) (x : S) :
    limsup (fun n ↦ birkhoffAverage ℝ T f n (T x)) atTop =
      limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop := by
  let u := fun n ↦ birkhoffAverage ℝ T f n x
  let d := fun n ↦ birkhoffAverage ℝ T f n (T x)-u n
  have hu : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of ⟨C,fun n ↦ (le_abs_self _).trans (average_bound T f hC hb n x)⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of ⟨-C,fun n ↦ (abs_le.mp (average_bound T f hC hb n x)).1⟩
  have hfbound : Bornology.IsBounded (range f) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.2
      ⟨C,by rintro _ ⟨y,rfl⟩; simpa [Real.dist_eq] using hb y⟩
  have hd : Tendsto d atTop (𝓝 0) :=
    tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hfbound T x
  have h1 := le_limsup_add hu hl.isCobounded_flip hd.isBoundedUnder_le hd.isBoundedUnder_ge
  have h2 := limsup_add_le hl hu hd.isCoboundedUnder_le hd.isBoundedUnder_le
  rw [hd.liminf_eq,add_zero] at h1
  rw [hd.limsup_eq,add_zero] at h2
  have he : u+d=(fun n ↦ birkhoffAverage ℝ T f n (T x)) := by funext n; simp [u,d]
  rw [he] at h1 h2
  exact le_antisymm h2 h1

theorem ae_limsup_le_mean {T : S → S} {f : S → ℝ} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x,|f x| ≤ C) :
    ∀ᵐ x ∂μ,limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop ≤ ∫ y,f y ∂μ := by
  let g := fun x ↦ limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop
  have hgm : Measurable g := Measurable.limsup
    (fun n ↦ average_measurable hT.toMeasurePreserving.measurable hf n)
  have hgi : g ∘ T =ᵐ[μ] g := .of_forall (limsup_invariant T f hC hb)
  obtain ⟨c,hc⟩ := hT.ae_eq_const_of_ae_eq_comp₀ hgm.nullMeasurable hgi
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hb x)
  have hcle : c ≤ ∫ y,f y ∂μ := by
    by_contra hnc
    obtain ⟨a,hma,hac⟩ := exists_between (lt_of_not_ge hnc)
    have hevent : ∀ᵐ x ∂μ,∃ n,0 < birkhoffSum T (fun y ↦ f y-a) n x := by
      filter_upwards [hc] with x hx
      change limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop = c at hx
      have hl : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ birkhoffAverage ℝ T f n x) :=
        isBoundedUnder_of ⟨-C,fun n ↦ (abs_le.mp (average_bound T f hC hb n x)).1⟩
      have hh := frequently_lt_of_lt_limsup hl.isCobounded_flip
        (show a < limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop from by rw [hx]; exact hac)
      obtain ⟨n,hn,hpos⟩ := (hh.and_eventually (eventually_ge_atTop 1)).exists
      have hn0 : (0:ℝ) < n := by exact_mod_cast hpos
      refine ⟨n,?_⟩
      have hsum : birkhoffSum T (fun y ↦ f y-a) n x =
          birkhoffSum T f n x-(n:ℝ)*a := by
        simp [birkhoffSum,Finset.sum_sub_distrib]
      rw [hsum]
      have hav : a < birkhoffSum T f n x/(n:ℝ) := by
        simpa only [birkhoffAverage,smul_eq_mul,← div_eq_inv_mul] using hn
      exact sub_pos.mpr (by simpa only [mul_comm] using (lt_div_iff₀ hn0).mp hav)
    have hh := maximal hT.toMeasurePreserving (hi.sub (integrable_const a))
      (hf.sub measurable_const)
    change 0 ≤ ∫ x,({x | ∃ n,0 < birkhoffSum T (fun y ↦ f y-a) n x}).indicator
      (fun y ↦ f y-a) x ∂μ at hh
    have heq : ({x | ∃ n,0 < birkhoffSum T (fun y ↦ f y-a) n x}).indicator
        (fun y ↦ f y-a) =ᵐ[μ] fun y ↦ f y-a :=
      hevent.mono fun x hx ↦ Set.indicator_of_mem
        (show x ∈ {x | ∃ n,0 < birkhoffSum T (fun y ↦ f y-a) n x} from hx) _
    rw [integral_congr_ae heq,integral_sub hi (integrable_const a),integral_const] at hh
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    linarith
  filter_upwards [hc] with x hx
  change limsup (fun n ↦ birkhoffAverage ℝ T f n x) atTop = c at hx
  rw [hx]
  exact hcle

/-- The bounded pointwise ergodic theorem, with convergence proved from
measure preservation and ergodicity via the maximal inequality above. -/
theorem bounded_pointwise {T : S → S} {f : S → ℝ} [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x,|f x| ≤ C) :
    ∀ᵐ x ∂μ,Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop
      (𝓝 (∫ y,f y ∂μ)) := by
  have hneg : ∀ x,|(-f) x| ≤ C := fun x ↦ by simpa only [Pi.neg_apply,abs_neg] using hb x
  filter_upwards [ae_limsup_le_mean hT hf hC hb,
    ae_limsup_le_mean hT hf.neg hC hneg] with x hx hn
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    have he : limsup (fun n ↦ birkhoffAverage ℝ T (-f) n x) atTop < -a := by
      simp only [Pi.neg_apply] at hn
      rw [integral_neg] at hn
      linarith
    have hl : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ birkhoffAverage ℝ T (-f) n x) :=
      isBoundedUnder_of ⟨C,fun n ↦ (le_abs_self _).trans (average_bound T (-f) hC hneg n x)⟩
    filter_upwards [eventually_lt_of_limsup_lt he hl] with n hh
    simp only [birkhoffAverage_neg_apply] at hh
    linarith
  · intro a ha
    have hu : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ birkhoffAverage ℝ T f n x) :=
      isBoundedUnder_of ⟨C,fun n ↦ (le_abs_self _).trans (average_bound T f hC hb n x)⟩
    exact eventually_lt_of_limsup_lt (hx.trans_lt ha) hu

end
end MindFormal.A617Market.ErgodicAverage
