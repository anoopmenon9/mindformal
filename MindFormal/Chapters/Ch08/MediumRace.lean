import MindFormal.Chapters.Ch08.ValueCurves
import MindFormal.Chapters.Ch07.CouplingReads
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
13.20's first-race tools: the target comparison (MX3) for a scalar activity path, the first-crossing
certificate (MX4) on the reference, the read corner's crossing quantities (MX5)–(MX7), the
population identity (MX8) for two arms' choice events, and the evaluated margin at h=11/20. Nothing
here is tagged.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators Topology

/-- 13.20 (MX3): an activity path solving x=x(0)+∫ν(𝒯−x) with its target enclosed by 𝒯⁻ ≤ 𝒯 ≤ 𝒯⁺ on
[0,h] and its entering value by x⁻ ≤ x(0) ≤ x⁺ stays between X⁻(t)=𝒯⁻+(x⁻−𝒯⁻)e^{−νt} and
X⁺(t)=𝒯⁺+(x⁺−𝒯⁺)e^{−νt}, and X⁺ never exceeds max{x⁺,X⁺(h)} on [0,h]. -/
theorem target_comparison {ν h Tm TM xm xM : ℝ} (hν : 0 < ν) (x Tg : ℝ → ℝ)
    (hT : IntervalIntegrable Tg volume 0 h) (hx : ContinuousOn x (Icc 0 h))
    (heq : ∀ s ∈ Icc 0 h, x s = x 0 + ∫ w in (0:ℝ)..s, ν * (Tg w - x w))
    (hTb : ∀ w ∈ Icc 0 h, Tm ≤ Tg w ∧ Tg w ≤ TM) (hx0 : xm ≤ x 0 ∧ x 0 ≤ xM) :
    (∀ t ∈ Icc 0 h, Tm + (xm - Tm) * Real.exp (-ν * t) ≤ x t ∧
      x t ≤ TM + (xM - TM) * Real.exp (-ν * t)) ∧
    ∀ t ∈ Icc 0 h, TM + (xM - TM) * Real.exp (-ν * t) ≤
      max xM (TM + (xM - TM) * Real.exp (-ν * h)) := by
  constructor
  · intro t ht
    have hTt : IntervalIntegrable Tg volume 0 t :=
      hT.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
                      exact Icc_subset_Icc le_rfl ht.2)
    have hr := trace_retention ht.1 Tg x hTt (hx.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs ↦ heq s ⟨hs.1, hs.2.trans ht.2⟩)
    have hk : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w))) volume 0 t :=
      (by fun_prop : Continuous fun w ↦ Real.exp (-ν * (t - w))).intervalIntegrable _ _
    have hkT : IntervalIntegrable (fun w ↦ Real.exp (-ν * (t - w)) * Tg w) volume 0 t :=
      hTt.continuousOn_mul (by fun_prop)
    have hI := integral_exp_decay (γ := ν) (t := t) hν.ne'
    have hlo : (∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * Tm) ≤
        ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * Tg w :=
      intervalIntegral.integral_mono_on ht.1 (hk.mul_const _) hkT fun w hw ↦
        mul_le_mul_of_nonneg_left (hTb w ⟨hw.1, hw.2.trans ht.2⟩).1 (Real.exp_pos _).le
    have hhi : (∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * Tg w) ≤
        ∫ w in (0:ℝ)..t, Real.exp (-ν * (t - w)) * TM :=
      intervalIntegral.integral_mono_on ht.1 hkT (hk.mul_const _) fun w hw ↦
        mul_le_mul_of_nonneg_left (hTb w ⟨hw.1, hw.2.trans ht.2⟩).2 (Real.exp_pos _).le
    rw [intervalIntegral.integral_mul_const, hI] at hlo hhi
    have he := (Real.exp_pos (-ν * t)).le
    rw [hr]
    constructor
    · have h1 : ν * (Tm * ((1 - Real.exp (-ν * t)) / ν)) = Tm * (1 - Real.exp (-ν * t)) := by
        field_simp
      have h2 : xm * Real.exp (-ν * t) ≤ x 0 * Real.exp (-ν * t) :=
        mul_le_mul_of_nonneg_right hx0.1 he
      have h3 := mul_le_mul_of_nonneg_left hlo hν.le
      rw [mul_comm ((1 - Real.exp (-ν * t)) / ν) Tm, h1] at h3
      nlinarith
    · have h1 : ν * (TM * ((1 - Real.exp (-ν * t)) / ν)) = TM * (1 - Real.exp (-ν * t)) := by
        field_simp
      have h2 : x 0 * Real.exp (-ν * t) ≤ xM * Real.exp (-ν * t) :=
        mul_le_mul_of_nonneg_right hx0.2 he
      have h3 := mul_le_mul_of_nonneg_left hhi hν.le
      rw [mul_comm ((1 - Real.exp (-ν * t)) / ν) TM, h1] at h3
      nlinarith
  · intro t ht
    rcases le_total TM xM with hc | hc
    · have : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have : (xM - TM) * Real.exp (-ν * t) ≤ xM - TM := by nlinarith
      exact le_max_of_le_left (by linarith)
    · have : Real.exp (-ν * h) ≤ Real.exp (-ν * t) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
      have : (xM - TM) * Real.exp (-ν * t) ≤ (xM - TM) * Real.exp (-ν * h) := by nlinarith
      exact le_max_of_le_right (by linarith)

/-- 13.20 (MX4) on the reference: a continuous winner score below ω at the start and at least ω+m at
h, with every rival at most ω−m throughout [0,h], first reaches ω at some t* ≤ h, stays below ω
before t*, and no rival reaches ω on [0,t*]. -/
theorem first_crossing_certificate {ι : Type*} {h ω m : ℝ} (hh : 0 ≤ h) (hm : 0 < m)
    (Ow : ℝ → ℝ) (Or : ι → ℝ → ℝ) (hc : ContinuousOn Ow (Icc 0 h)) (h0 : Ow 0 < ω)
    (hw : ω + m ≤ Ow h) (hr : ∀ j, ∀ t ∈ Icc 0 h, Or j t ≤ ω - m) :
    ∃ ts ∈ Icc 0 h, Ow ts = ω ∧ (∀ s ∈ Ico 0 ts, Ow s < ω) ∧ ∀ j, ∀ s ∈ Icc 0 ts, Or j s < ω := by
  set S := Icc 0 h ∩ Ow ⁻¹' Ici ω
  have hS : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨h, ⟨hh, le_rfl⟩, show ω ≤ Ow h by linarith⟩
  have hb : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  set ts := sInf S
  have hts : ts ∈ S := hS.csInf_mem hne hb
  have hbelow : ∀ s ∈ Ico 0 ts, Ow s < ω := by
    intro s hs
    by_contra hcon; push Not at hcon
    have : ts ≤ s := csInf_le hb ⟨⟨hs.1, hs.2.le.trans hts.1.2⟩, hcon⟩
    linarith [hs.2]
  have heq : Ow ts = ω := by
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc hts.1.1 (hc.mono (Icc_subset_Icc le_rfl hts.1.2))
      ⟨h0.le, hts.2⟩
    have hcS : c ∈ S := ⟨⟨hc1.1, hc1.2.trans hts.1.2⟩, show ω ≤ Ow c by rw [hc2]⟩
    have : ts ≤ c := csInf_le hb hcS
    rw [le_antisymm hc1.2 this] at hc2
    exact hc2
  exact ⟨ts, hts.1, heq, hbelow, fun j s hs ↦ by
    have := hr j s ⟨hs.1, hs.2.trans hts.1.2⟩; linarith⟩

/-- 13.20 (MX5)–(MX6): from x⁰<ϑ<𝒯 the path 𝒯+(x⁰−𝒯)e^{−νt} reaches ϑ at t=−ν^{−1}log𝒜,
𝒜=(𝒯−ϑ)/(𝒯−x⁰) ∈ (0,1); the larger 𝒜 crosses strictly earlier; from zero entering activity,
𝒯_i=ℐ_i/𝒫−g and positive requirements, 𝒜₇>𝒜₆ exactly when 𝒵=ϑ₆(ℐ₇−g𝒫)−ϑ₇(ℐ₆−g𝒫)>0, and the change of
𝒵 under input and pool changes is ϑ₆Δℐ₇−ϑ₇Δℐ₆−g(ϑ₆−ϑ₇)Δ𝒫. -/
theorem crossing_quantities :
    (∀ {ν Tg x0 th : ℝ}, 0 < ν → x0 < th → th < Tg →
      0 < (Tg - th) / (Tg - x0) ∧ (Tg - th) / (Tg - x0) < 1 ∧
      Tg + (x0 - Tg) * Real.exp (-ν * (-(1 / ν) * Real.log ((Tg - th) / (Tg - x0)))) = th) ∧
    (∀ {ν A6 A7 : ℝ}, 0 < ν → 0 < A6 → 0 < A7 →
      (-(1 / ν) * Real.log A7 < -(1 / ν) * Real.log A6 ↔ A6 < A7)) ∧
    (∀ {P g I6 I7 th6 th7 : ℝ}, 0 < P → 0 < th6 → 0 < th7 → th6 < I6 / P - g →
      th7 < I7 / P - g →
      ((I6 / P - g - th6) / (I6 / P - g - 0) < (I7 / P - g - th7) / (I7 / P - g - 0) ↔
        0 < th6 * (I7 - g * P) - th7 * (I6 - g * P))) ∧
    (∀ P g I6 I7 th6 th7 dP dI6 dI7 : ℝ,
      (th6 * ((I7 + dI7) - g * (P + dP)) - th7 * ((I6 + dI6) - g * (P + dP))) -
        (th6 * (I7 - g * P) - th7 * (I6 - g * P)) =
      th6 * dI7 - th7 * dI6 - g * (th6 - th7) * dP) := by
  refine ⟨fun {ν Tg x0 th} hν h1 h2 ↦ ?_, fun {ν A6 A7} hν h6 h7 ↦ ?_,
    fun {P g I6 I7 th6 th7} hP h6 h7 hT6 hT7 ↦ ?_, fun _ _ _ _ _ _ _ _ _ ↦ by ring⟩
  · have hA : 0 < (Tg - th) / (Tg - x0) := div_pos (by linarith) (by linarith)
    refine ⟨hA, (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
    rw [show -ν * (-(1 / ν) * Real.log ((Tg - th) / (Tg - x0))) =
      Real.log ((Tg - th) / (Tg - x0)) by field_simp, Real.exp_log hA]
    have : Tg - x0 ≠ 0 := by linarith
    field_simp
    ring
  · have hν' : 0 < 1 / ν := by positivity
    constructor
    · intro h
      have : Real.log A6 < Real.log A7 := by nlinarith
      exact (Real.log_lt_log_iff h6 h7).mp this
    · intro h
      have := Real.log_lt_log h6 h
      nlinarith
  · have hT6p : 0 < I6 / P - g := by linarith
    have hT7p : 0 < I7 / P - g := by linarith
    rw [sub_zero, sub_zero, div_lt_div_iff₀ hT6p hT7p]
    have e6 : I6 / P - g = (I6 - g * P) / P := by field_simp
    have e7 : I7 / P - g = (I7 - g * P) / P := by field_simp
    rw [e6, e7]
    rw [show ((I6 - g * P) / P - th6) * ((I7 - g * P) / P) <
        ((I7 - g * P) / P - th7) * ((I6 - g * P) / P) ↔
        0 < (th6 * (I7 - g * P) - th7 * (I6 - g * P)) / P from by
      constructor <;> intro h
      · have : ((I7 - g * P) / P - th7) * ((I6 - g * P) / P) -
            ((I6 - g * P) / P - th6) * ((I7 - g * P) / P) =
            (th6 * (I7 - g * P) - th7 * (I6 - g * P)) / P := by field_simp; ring
        linarith
      · have : ((I7 - g * P) / P - th7) * ((I6 - g * P) / P) -
            ((I6 - g * P) / P - th6) * ((I7 - g * P) / P) =
            (th6 * (I7 - g * P) - th7 * (I6 - g * P)) / P := by field_simp; ring
        linarith]
    exact div_pos_iff_of_pos_right hP

/-- 13.20 (MX1.6), 12.30 (RC10.12): the crossing time t=−ν^{−1}log[(𝒯−ϑ)/(𝒯−x⁰)] from x⁰<ϑ<𝒯 has
∂t/∂ϑ=1/[ν(𝒯−ϑ)]>0, ∂t/∂x⁰=−1/[ν(𝒯−x⁰)]<0 and ∂t/∂𝒯=(x⁰−ϑ)/[ν(𝒯−ϑ)(𝒯−x⁰)]<0. -/
theorem crossing_time_partials {ν Tg x0 th : ℝ} (hν : 0 < ν) (h1 : x0 < th) (h2 : th < Tg) :
    HasDerivAt (fun y ↦ -(1 / ν) * Real.log ((Tg - y) / (Tg - x0))) (1 / (ν * (Tg - th))) th ∧
    HasDerivAt (fun y ↦ -(1 / ν) * Real.log ((Tg - th) / (Tg - y))) (-(1 / (ν * (Tg - x0)))) x0 ∧
    HasDerivAt (fun y ↦ -(1 / ν) * Real.log ((y - th) / (y - x0)))
      ((x0 - th) / (ν * (Tg - th) * (Tg - x0))) Tg := by
  refine ⟨?_, ?_, ?_⟩
  · have hne : (Tg - th) / (Tg - x0) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hd := ((((hasDerivAt_id th).const_sub Tg).div_const (Tg - x0)).log hne).const_mul
      (-(1 / ν))
    have : Tg - th ≠ 0 := by linarith
    have : Tg - x0 ≠ 0 := by linarith
    exact hd.congr_deriv (by simp only [id]; field_simp)
  · have hne : Tg - x0 ≠ 0 := by linarith
    have hq := (hasDerivAt_const x0 (Tg - th)).div ((hasDerivAt_id x0).const_sub Tg) hne
    have hne2 : (Tg - th) / (Tg - x0) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hd := (hq.log hne2).const_mul (-(1 / ν))
    have : Tg - th ≠ 0 := by linarith
    exact hd.congr_deriv (by simp only [id, Pi.div_apply]; field_simp; ring)
  · have hne : Tg - x0 ≠ 0 := by linarith
    have hq := ((hasDerivAt_id Tg).sub_const th).div ((hasDerivAt_id Tg).sub_const x0) hne
    have hne2 : (Tg - th) / (Tg - x0) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hd := (hq.log hne2).const_mul (-(1 / ν))
    have : Tg - th ≠ 0 := by linarith
    exact hd.congr_deriv (by simp only [id, Pi.div_apply]; field_simp; ring)


/-- e^{−11/20} lies in (0.5769, 0.57695): the eighth Taylor polynomial with its remainder. -/
theorem exp_neg_eleven_twentieths :
    (5769 / 10000 : ℝ) < Real.exp (-(11 / 20)) ∧ Real.exp (-(11 / 20)) < 57695 / 100000 := by
  have h := Real.exp_bound (x := -(11 / 20)) (by norm_num [abs_of_neg]) (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num [abs_of_neg] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- 13.20 (MX8): for measurable seven-choice events of two arms (actual A_d, A_p; reference B_d,
B_p) in a probability space, the actual increase differs from the reference's forward minus reverse
reversal mass by at most the two disagreement masses. -/
theorem population_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Ad Ap Bd Bp : Set Ω} (hAd : MeasurableSet Ad)
    (hAp : MeasurableSet Ap) (hBd : MeasurableSet Bd) (hBp : MeasurableSet Bp) :
    |μ.real Ap - μ.real Ad - (μ.real (Bp \ Bd) - μ.real (Bd \ Bp))| ≤
      μ.real (symmDiff Ap Bp) + μ.real (symmDiff Ad Bd) := by
  have hdiff : ∀ {X Y : Set Ω}, MeasurableSet X → MeasurableSet Y →
      |μ.real X - μ.real Y| ≤ μ.real (symmDiff X Y) := by
    intro X Y hX hY
    have h1 : μ.real X ≤ μ.real Y + μ.real (X \ Y) := by
      calc μ.real X ≤ μ.real (Y ∪ X \ Y) := measureReal_mono (by
            intro x hx; by_cases hy : x ∈ Y
            · exact Or.inl hy
            · exact Or.inr ⟨hx, hy⟩)
        _ ≤ μ.real Y + μ.real (X \ Y) := measureReal_union_le _ _
    have h2 : μ.real Y ≤ μ.real X + μ.real (Y \ X) := by
      calc μ.real Y ≤ μ.real (X ∪ Y \ X) := measureReal_mono (by
            intro x hx; by_cases hy : x ∈ X
            · exact Or.inl hy
            · exact Or.inr ⟨hx, hy⟩)
        _ ≤ μ.real X + μ.real (Y \ X) := measureReal_union_le _ _
    have h3 : μ.real (X \ Y) ≤ μ.real (symmDiff X Y) := measureReal_mono subset_union_left
    have h4 : μ.real (Y \ X) ≤ μ.real (symmDiff X Y) := measureReal_mono subset_union_right
    rw [abs_le]; constructor <;> linarith
  have hB : μ.real Bp - μ.real Bd = μ.real (Bp \ Bd) - μ.real (Bd \ Bp) := by
    have e1 := measureReal_inter_add_sdiff (μ := μ) (s := Bp) hBd
    have e2 := measureReal_inter_add_sdiff (μ := μ) (s := Bd) hBp
    rw [inter_comm] at e2
    linarith
  rw [← hB]
  have hp := hdiff hAp hBp
  have hd := hdiff hAd hBd
  rw [abs_le] at hp hd ⊢
  constructor <;> linarith [hp.1, hp.2, hd.1, hd.2]

end
end MindFormal
