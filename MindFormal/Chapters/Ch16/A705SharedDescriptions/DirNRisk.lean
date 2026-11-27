import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirNMind
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirBaseRisk
import MindFormal.Chapters.Ch16.A705SharedDescriptions.DirRisk
import MindFormal.Run.A641Awareness.ReflectionAllowance

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 19.29.38: the noise variant's risks. With every value coordinate loaded `10⁶` times as heavily,
at original loading `10⁻¹⁵` no mind sends by `25/4`, so a mind holding a one bit never learns its
partner's: risk at least `1/4 − 1/128`. At loading `10⁻⁹` a partner with a one bit sends whenever
its own value source has reached `3/5` at `25/4`, a Gaussian event of probability at least `2/5`
independent of fair bits that are independent of the sources: risk at most `1/4 − 1/10 + 1/128`. -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A630TwoRaces CountableContinuationRepair
  CountableScopeRepair PairChain A641Awareness
open scoped NNReal ENNReal

/-- A coordinate's loading weight in the direction family. -/
def dirW (lv : ℚ) : CoordinateIndex (Fin 3) 2 Unit Unit → ℚ
  | .inr (.inr (.inl _)) => lv
  | _ => 1

theorem pairLoading_sum_sq (k : Bool) (c : CoordinateIndex (Fin 3) 2 Unit Unit) :
    ∑ j : Fin 36, ((pairLoading k c j : ℚ) : ℝ) ^ 2 ≤ 1 := by
  unfold pairLoading
  split
  · next s _ =>
    let j0 : Fin 36 := ⟨s.val + (if k then 18 else 0), by have := s.isLt; split_ifs <;> omega⟩
    rw [Finset.sum_eq_single j0]
    · simp [j0]
    · intro j _ hj
      have : ¬ (j.val = s.val + (if k then 18 else 0)) := fun h ↦ hj (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp

/-- Each coordinate's row has squared norm at most `(e · weight)²`. -/
theorem dir_row_tight (Pm : DirParams) (a : Bool) (h : (dirData Pm a).Admissible) (e : ℝ)
    (z : InstanceArguments 3 2 Unit Unit) (c : CoordinateIndex (Fin 3) 2 Unit Unit) :
    (∑' j, ‖((dirData Pm a).toInstance h e).amplitude z c j‖ₑ ^ 2) ≤
      ENNReal.ofReal ((e * (dirW Pm.lv c : ℝ)) ^ 2) := by
  change (∑' j, ‖e * ((dirLoading Pm.lv a c j : ℚ) : ℝ)‖ₑ ^ 2) ≤ _
  rw [tsum_fintype]
  have hd : ∀ j, dirLoading Pm.lv a c j = dirW Pm.lv c * pairLoading a c j := fun j ↦ by
    unfold dirLoading dirW; rcases c with _ | _ | _ | _ <;> rfl
  have hr : (∑ j, (e * ((dirLoading Pm.lv a c j : ℚ) : ℝ)) ^ 2) ≤ (e * (dirW Pm.lv c : ℝ)) ^ 2 := by
    have he : (∑ j, (e * ((dirLoading Pm.lv a c j : ℚ) : ℝ)) ^ 2) =
        (e * (dirW Pm.lv c : ℝ)) ^ 2 * ∑ j : Fin 36, ((pairLoading a c j : ℚ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; congr 1; ext j; rw [hd]; push_cast; ring
    rw [he]
    have := pairLoading_sum_sq a c
    have h0 : 0 ≤ (e * (dirW Pm.lv c : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  calc
    _ = ENNReal.ofReal (∑ j, (e * ((dirLoading Pm.lv a c j : ℚ) : ℝ)) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hr

theorem rowPrice_le_small {b V : ℝ} (hV : 0 ≤ V) (h : 20 * V ≤ b ^ 2) : rowPrice b V ≤ 2 / 20000 := by
  unfold rowPrice
  split_ifs with h0
  · norm_num
  · have hV' : 0 < V := lt_of_le_of_ne hV (Ne.symm h0)
    have hx : -b ^ 2 / (2 * V) ≤ -10 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have := (Real.exp_le_exp.mpr hx).trans exp_neg_ten_le
    linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Fin 36 → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

/-- The noise variant's event: probability at least `1 − 1/128`, on which both realizations exist
from the prepared start and every innovation stays within its allowance through `19/2`. -/
theorem n_event (X : PairSetup ℱ) {pv : ℝ} (hpv0 : 0 < pv) (heX : X.e ≤ 1 / 10 ^ 9)
    (hv : (X.e * 10 ^ 6) ^ 2 * (19 / 2) * 20 ≤ pv ^ 2) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - 1 / 128 ≤ μ.real good ∧ ∀ ω ∈ good,
      (∀ a, (famExperiment hB hnull nFam X).observed.path a 0 ω = pairStart) ∧
      ∀ a, ∃ R : SharpRealization (famExperiment hB hnull nFam X) a ω,
        ∀ t ∈ Icc (0 : ℝ) pairH, ∀ c, |R.path.driver t.toNNReal c| ≤ nAllow pv c := by
  have he := X.e_pos
  have hall : ∀ c, 0 < nAllow pv c := by
    intro c; rcases c with _ | _ | _ | _ <;> simp only [nAllow] <;> first | exact hpv0 | norm_num
  obtain ⟨good, hgm, hmass, hgood⟩ := fam_noise_event (hB := hB) (hnull := hnull)
    (F := nFam) X pairH (nAllow pv) hall (fun _ c ↦ X.e * (dirW nParams.lv c : ℝ))
    (fun a c z ↦ dir_row_tight nParams a (nData_admissible a) X.e z c)
  refine ⟨good, hgm, ?_, hgood⟩
  have hcard : Fintype.card (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit) = 42 := by
    simp [Fintype.card_sigma, Fintype.card_sum, Fintype.card_prod]
  have hH : ((pairH : ℝ≥0) : ℝ) = 19 / 2 := pairH_coe
  have hprice : ∀ k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
      rowPrice (nAllow pv k.2) ((X.e * (dirW nParams.lv k.2 : ℝ)) ^ 2 * (pairH : ℝ)) ≤ 2 / 20000 := by
    intro k
    apply rowPrice_le_small (by rw [hH]; positivity)
    rw [hH]
    have he2 : X.e ^ 2 ≤ (1 / 10 ^ 9) ^ 2 := pow_le_pow_left₀ he.le heX 2
    rcases k with ⟨_, c⟩
    rcases c with _ | _ | _ | _ <;> simp only [nAllow, dirW, nParams] <;> push_cast <;> nlinarith
  have hsum : ∑ k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
      rowPrice (nAllow pv k.2) ((X.e * (dirW nParams.lv k.2 : ℝ)) ^ 2 * (pairH : ℝ)) ≤ 1 / 128 := by
    calc _ ≤ ∑ _k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit), (2 / 20000 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hprice k
      _ ≤ 1 / 128 := by
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; norm_num
  have := min_le_right 1 (∑ k : (Σ _ : Bool, CoordinateIndex (Fin 3) 2 Unit Unit),
    rowPrice (nAllow pv k.2) ((X.e * (dirW nParams.lv k.2 : ℝ)) ^ 2 * (pairH : ℝ)))
  linarith

/-- The value source of mind `a`'s content-`0`, kind-`1` value. -/
def nSrc (a : Bool) : Fin 36 := ⟨13 + (if a then 18 else 0), by split_ifs <;> norm_num⟩

/-- A noise-variant mind's content-`0`, kind-`1` value innovation is `10⁶ e` times its own source. -/
theorem n_value_innovation (X : PairSetup ℱ) (a : Bool) (H : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, CompleteProjection.coordinateInnovation (famExperiment hB hnull nFam X) a
      (.inr (.inr (.inl (0, 1, ())))) t ω = X.e * 10 ^ 6 * (B (nSrc a) t ω - B (nSrc a) 0 ω) := by
  classical
  have hh := windows_constant
    (CompleteProjection.window (famExperiment hB hnull nFam X) a
      (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b))
        (.inr (.inr (.inl (0, 1, ()))) : CoordinateIndex (Fin 3) 2 Unit Unit)) H)
    (CompleteProjection.window_covers (famExperiment hB hnull nFam X) a
      (@coordinateWeight _ (fun a b ↦ Classical.propDecidable (a = b))
        (.inr (.inr (.inl (0, 1, ()))) : CoordinateIndex (Fin 3) 2 Unit Unit)) H)
    (fun j ↦ X.e * ((dirLoading nParams.lv a (.inr (.inr (.inl (0, 1, ())))) j : ℚ) : ℝ))
    (by intro z j; rw [coordinate_loading]; rfl)
  simp only [coordinate_innovation] at hh
  filter_upwards [hh] with ω hω t ht
  rw [hω t ht, Finset.sum_eq_single (nSrc a)]
  · simp only [dirLoading, pairLoading, pairSource, nSrc, nParams]
    push_cast; simp
  · intro j _ hj
    have : ¬ (j.val = 13 + (if a = true then 18 else 0)) := by
      intro h; apply hj; exact Fin.ext (by simp only [nSrc]; split_ifs at h ⊢ <;> omega)
    simp [dirLoading, pairLoading, pairSource, this]
  · intro h; exact absurd (Finset.mem_univ _) h


set_option linter.unnecessarySeqFocus false in
omit [ℱ.IsRightContinuous] in
theorem bits_one {X : PairSetup ℱ} {ω : Ω} (a : Bool) (h : X.P ω * X.Q ω = 1) :
    X.bit a ω = 1 ∧ X.bit (!a) ω = 1 := by
  rcases X.P_binary ω with hp | hp <;> rcases X.Q_binary ω with hq | hq <;> rw [hp, hq] at h <;>
    norm_num at h <;> cases a <;> simp [PairSetup.bit, hp, hq]

set_option linter.unnecessarySeqFocus false in
omit [ℱ.IsRightContinuous] in
theorem bits_zero {X : PairSetup ℱ} {ω : Ω} (a : Bool) (h : X.P ω * X.Q ω = 0) :
    X.bit a ω = 0 ∨ (X.bit a ω = 1 ∧ X.bit (!a) ω = 0) := by
  rcases X.P_binary ω with hp | hp <;> rcases X.Q_binary ω with hq | hq <;> rw [hp, hq] at h <;>
    norm_num at h <;> cases a <;> simp [PairSetup.bit, hp, hq]

/-- A noise-variant mind's read is its answer content's awareness at `19/2`. -/
theorem n_read_eq (X : PairSetup ℱ) {ω : Ω} {a : Bool}
    (R : SharpRealization (famExperiment hB hnull nFam X) a ω) :
    famRead hB hnull nFam X pairH a ω =
      if (1 / 100000 : ℝ) ≤ mindActivity (R.path.state (19 / 2)) 2 then 1 else 0 := by
  have hs : (famExperiment hB hnull nFam X).observed.path a pairH ω = R.path.state (19 / 2) := by
    rw [R.state (19 / 2)]; congr 1; ext; rw [time_toNNReal _ (by norm_num), pairH_coe]
  unfold famRead
  rw [hs]
  have : (((nFam.D a).awarenessBar : ℚ) : ℝ) = 1 / 100000 := by
    change (((nParams.bar : ℚ)) : ℝ) = _
    norm_num [nParams]
  rw [this]

theorem fair_one_mass {P Q : Ω → ℝ} (hX : FairBits μ P Q) : μ.real {ω | P ω * Q ω = 1} = 1 / 4 := by
  have hc : {ω | P ω * Q ω = 1} = {ω | P ω * Q ω = 0}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff]; rcases hX.PQ01 ω with h | h <;> rw [h] <;> norm_num
  have hm : MeasurableSet {ω | P ω * Q ω = 0} := (hX.P_meas.mul hX.Q_meas) (measurableSet_singleton 0)
  rw [hc, measureReal_compl hm, probReal_univ, hX.zero_mass]
  norm_num

/-- At original loading at most `10⁻¹⁵` no noise-variant mind sends by `25/4`: a mind's risk is at
least `1/4 − 1/128`. -/
theorem n_risk_tiny (X : PairSetup ℱ) (hX : FairBits μ X.P X.Q) (heX : X.e ≤ 1 / 10 ^ 15) (a : Bool) :
    1 / 4 - 1 / 128 ≤ ∫ ω, (X.P ω * X.Q ω - famRead hB hnull nFam X pairH a ω) ^ 2 ∂μ := by
  have he := X.e_pos
  have hv : (X.e * 10 ^ 6) ^ 2 * (19 / 2) * 20 ≤ (1 / 10 ^ 6 : ℝ) ^ 2 := by
    have h1 : X.e * 10 ^ 6 ≤ 1 / 10 ^ 9 := by nlinarith
    have h0 : 0 ≤ X.e * 10 ^ 6 := by positivity
    have := pow_le_pow_left₀ h0 h1 2
    nlinarith
  obtain ⟨good, hgm, hmass, hgood⟩ := n_event (hB := hB) (hnull := hnull) X (pv := 1 / 10 ^ 6)
    (by norm_num) (by linarith [show (1 : ℝ) / 10 ^ 15 ≤ 1 / 10 ^ 9 by norm_num]) hv
  have hPQm : Measurable fun ω ↦ X.P ω * X.Q ω := hX.P_meas.mul hX.Q_meas
  have hPQ1 : MeasurableSet {ω | X.P ω * X.Q ω = 1} := hPQm (measurableSet_singleton 1)
  have hbad : ∀ ω ∈ good ∩ {ω | X.P ω * X.Q ω = 1},
      famRead hB hnull nFam X pairH a ω ≠ X.P ω * X.Q ω := by
    rintro ω ⟨hω, h1⟩
    obtain ⟨h0, hR⟩ := hgood ω hω
    obtain ⟨R, hξ⟩ := hR a
    obtain ⟨R', hξ'⟩ := hR (!a)
    have hH : (19 / 2 : ℝ) ≤ (pairH : ℝ) := by rw [pairH_coe]
    have hb := bits_one a (show X.P ω * X.Q ω = 1 from h1)
    have hA := n_answer hH R (h0 a) (pv := 1 / 10 ^ 6) (D := 4 / 10 ^ 5) (V := 1 / 1000) (by norm_num) hξ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hA' := n_answer hH R' (h0 (!a)) (pv := 1 / 10 ^ 6) (D := 4 / 10 ^ 5) (V := 1 / 1000) (by norm_num) hξ'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsil := hA'.2.2.1 (by norm_num) hb.2
    have hx := (hA.2.2.2.2 hA'.1).2.1 hb.1 hsil
    rw [n_read_eq X R, ite_eq_right (not_le.mpr hx), show X.P ω * X.Q ω = 1 from h1]
    norm_num
  have hrisk := risk_ge_of_bad (μ := μ) (famRead_measurable nFam X pairH a) hPQm
    (famRead_01 nFam X pairH a) hX.PQ01 (hgm.inter hPQ1) hbad
  have hsub : {ω | X.P ω * X.Q ω = 1} ⊆ (good ∩ {ω | X.P ω * X.Q ω = 1}) ∪ goodᶜ := by
    intro ω hω
    by_cases hg : ω ∈ good
    · exact Or.inl ⟨hg, hω⟩
    · exact Or.inr hg
  have h1 := measureReal_mono hsub (μ := μ)
  have h2 := measureReal_union_le (μ := μ) (good ∩ {ω | X.P ω * X.Q ω = 1}) goodᶜ
  have h3 : μ.real goodᶜ = 1 - μ.real good := by rw [measureReal_compl hgm, probReal_univ]
  rw [fair_one_mass hX] at h1
  linarith

/-- At original loading `10⁻⁹`, with fair bits independent of the original sources, a
noise-variant mind's risk is at most `1/4 − 1/10 + 1/128`: its partner with a one bit sends once
its own value source reaches `3/5` at `25/4`. -/
theorem n_risk_mod (X : PairSetup ℱ) (hX : FairBits μ X.P X.Q)
    (hind : IndepFun (fun ω ↦ (X.P ω, X.Q ω)) (fun ω (j : Fin 36) (t : ℝ≥0) ↦ B j t ω) μ)
    (heX : X.e = 1 / 10 ^ 9) (a : Bool) :
    ∫ ω, (X.P ω * X.Q ω - famRead hB hnull nFam X pairH a ω) ^ 2 ∂μ ≤ 1 / 4 - 1 / 10 + 1 / 128 := by
  have hv : (X.e * 10 ^ 6) ^ 2 * (19 / 2) * 20 ≤ (7 / 500 : ℝ) ^ 2 := by rw [heX]; norm_num
  obtain ⟨good, hgm, hmass, hgood⟩ := n_event (hB := hB) (hnull := hnull) X (pv := 7 / 500)
    (by norm_num) (by rw [heX]) hv
  set T : ℝ≥0 := (25 / 4 : ℝ).toNNReal with hTdef
  have hT : (T : ℝ) = 25 / 4 := Real.coe_toNNReal _ (by norm_num)
  have hTH : T ≤ pairH := by rw [← NNReal.coe_le_coe, hT, pairH_coe]; norm_num
  set j := nSrc (!a) with hjdef
  -- the partner's value innovation is its own source, almost surely
  have hae : ∀ᵐ ω ∂μ, CompleteProjection.coordinateInnovation (famExperiment hB hnull nFam X) (!a)
      (.inr (.inr (.inl (0, 1, ())))) T ω = X.e * 10 ^ 6 * B j T ω := by
    filter_upwards [n_value_innovation (hB := hB) (hnull := hnull) X (!a) pairH,
      (hB.brownian j).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h2
    rw [h1 T hTH, h2, sub_zero]
  set Nl := toMeasurable μ {ω | ¬ (CompleteProjection.coordinateInnovation (famExperiment hB hnull nFam X) (!a)
      (.inr (.inr (.inl (0, 1, ())))) T ω = X.e * 10 ^ 6 * B j T ω)} with hNl
  have hNm : MeasurableSet Nl := measurableSet_toMeasurable _ _
  have hN0 : μ Nl = 0 := by rw [hNl, measure_toMeasurable]; exact ae_iff.mp hae
  have hNsub : ∀ ω ∈ Nlᶜ, CompleteProjection.coordinateInnovation (famExperiment hB hnull nFam X) (!a)
      (.inr (.inr (.inl (0, 1, ())))) T ω = X.e * 10 ^ 6 * B j T ω := by
    intro ω hω
    by_contra hne
    exact hω (subset_toMeasurable _ _ hne)
  have hBm : Measurable (B j T) := ((hB.adapted j T).mono (ℱ.le T)).measurable
  have hPQm : Measurable fun ω ↦ X.P ω * X.Q ω := hX.P_meas.mul hX.Q_meas
  have hPQ0 : MeasurableSet {ω | X.P ω * X.Q ω = 0} := hPQm (measurableSet_singleton 0)
  have hPQ1 : MeasurableSet {ω | X.P ω * X.Q ω = 1} := hPQm (measurableSet_singleton 1)
  have hBset : MeasurableSet {ω | (3 / 5 : ℝ) ≤ B j T ω} := measurableSet_le measurable_const hBm
  set Gd := good ∩ Nlᶜ ∩ ({ω | X.P ω * X.Q ω = 0} ∪ {ω | (3 / 5 : ℝ) ≤ B j T ω}) with hGd
  have hGdm : MeasurableSet Gd := (hgm.inter hNm.compl).inter (hPQ0.union hBset)
  have hgd : ∀ ω ∈ Gd, famRead hB hnull nFam X pairH a ω = X.P ω * X.Q ω := by
    rintro ω ⟨⟨hω, hN⟩, hc⟩
    obtain ⟨h0, hR⟩ := hgood ω hω
    obtain ⟨R, hξ⟩ := hR a
    obtain ⟨R', hξ'⟩ := hR (!a)
    have hH : (19 / 2 : ℝ) ≤ (pairH : ℝ) := by rw [pairH_coe]
    have hA := n_answer hH R (h0 a) (pv := 7 / 500) (D := 16 / 10 ^ 5) (V := 1 / 70) le_rfl hξ
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hA' := n_answer hH R' (h0 (!a)) (pv := 7 / 500) (D := 16 / 10 ^ 5) (V := 1 / 70) le_rfl hξ'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hrd := hA.2.2.2.2 hA'.1
    rcases hX.PQ01 ω with hz | hz
    · rw [hz, n_read_eq X R]
      rcases bits_zero a hz with hb | ⟨hb, hb'⟩
      · rw [ite_eq_right (not_le.mpr (hrd.1 hb))]
      · rw [ite_eq_right (not_le.mpr (hrd.2.1 hb (hA'.2.1 hb')))]
    · have hBj : (3 / 5 : ℝ) ≤ B j T ω := by
        rcases hc with hc | hc
        · exact absurd (hc.symm.trans hz) (by norm_num)
        · exact hc
      have hb := bits_one a hz
      have hdr : 6 / 10000 ≤ R'.path.driver (25 / 4 : ℝ).toNNReal (.inr (.inr (.inl (0, 1, ())))) := by
        rw [R'.innovation, ← hTdef, hNsub ω hN, heX]
        nlinarith
      have hs1 := hA'.2.2.2.1 le_rfl hb.2 hdr
      rw [hz, n_read_eq X R, ite_eq_left (hrd.2.2 hb.1 hs1)]
  have hrisk := risk_le_of_good (μ := μ) (famRead_measurable nFam X pairH a) hPQm
    (famRead_01 nFam X pairH a) hX.PQ01 hGdm hgd
  -- the complement's mass
  have hsub : Gdᶜ ⊆ goodᶜ ∪ Nl ∪ ({ω | X.P ω * X.Q ω = 1} \ {ω | (3 / 5 : ℝ) ≤ B j T ω}) := by
    intro ω hω
    by_cases hg : ω ∈ good
    · by_cases hn : ω ∈ Nl
      · exact Or.inl (Or.inr hn)
      · right
        have hnot : ¬ (X.P ω * X.Q ω = 0 ∨ (3 / 5 : ℝ) ≤ B j T ω) := fun h ↦ hω ⟨⟨hg, hn⟩, h⟩
        push Not at hnot
        refine ⟨(hX.PQ01 ω).resolve_left hnot.1, ?_⟩
        simp only [mem_ofPred_eq, not_le]; exact hnot.2
    · exact Or.inl (Or.inl hg)
  have hm1 := measureReal_mono hsub (μ := μ)
  have hm2 := measureReal_union_le (μ := μ) (goodᶜ ∪ Nl) ({ω | X.P ω * X.Q ω = 1} \ {ω | (3 / 5 : ℝ) ≤ B j T ω})
  have hm3 := measureReal_union_le (μ := μ) goodᶜ Nl
  have hNr : μ.real Nl = 0 := by rw [measureReal_def, hN0]; rfl
  have hgc : μ.real goodᶜ = 1 - μ.real good := by rw [measureReal_compl hgm, probReal_univ]
  have hdiff : μ.real ({ω | X.P ω * X.Q ω = 1} \ {ω | (3 / 5 : ℝ) ≤ B j T ω}) =
      μ.real {ω | X.P ω * X.Q ω = 1} - μ.real ({ω | X.P ω * X.Q ω = 1} ∩ {ω | (3 / 5 : ℝ) ≤ B j T ω}) := by
    rw [← measureReal_sdiff_add_inter (s := {ω | X.P ω * X.Q ω = 1}) (μ := μ) hBset]; ring
  -- independence of the bits from the partner's source
  have hind' : μ.real ({ω | X.P ω * X.Q ω = 1} ∩ {ω | (3 / 5 : ℝ) ≤ B j T ω}) =
      μ.real {ω | X.P ω * X.Q ω = 1} * μ.real {ω | (3 / 5 : ℝ) ≤ B j T ω} := by
    have hsI : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = 1} :=
      (measurable_fst.mul measurable_snd) (measurableSet_singleton 1)
    have htI : MeasurableSet {w : Fin 36 → ℝ≥0 → ℝ | (3 / 5 : ℝ) ≤ w j T} :=
      measurableSet_le measurable_const ((measurable_pi_apply T).comp (measurable_pi_apply j))
    have hi := hind.measure_inter_preimage_eq_mul _ _ hsI htI
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hi
  -- the Gaussian tail of the partner's source at `25/4`
  have hgauss : 2 / 5 ≤ μ.real {ω | (3 / 5 : ℝ) ≤ B j T ω} := by
    have hL := (hB.brownian j).toIsPreBrownianReal.hasLaw_eval T
    have hlaw : μ.real {ω | (3 / 5 : ℝ) ≤ B j T ω} = (gaussianReal 0 T).real (Ici (3 / 5)) := by
      rw [← hL.map_eq, map_measureReal_apply hBm measurableSet_Ici]; rfl
    have hT0 : T ≠ 0 := by intro h; have := congrArg NNReal.toReal h; rw [hT] at this; norm_num at this
    have ht := gauss_tail_ge hT0 (c := 3 / 5) (by norm_num)
    have hsq : (6 : ℝ) ≤ √(2 * Real.pi * T) := by
      rw [hT]
      apply Real.le_sqrt_of_sq_le
      nlinarith [Real.pi_gt_three]
    have hd : (3 / 5 : ℝ) / √(2 * Real.pi * T) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hlaw]; linarith
  rw [fair_one_mass hX] at hdiff hind'
  have : μ.real Gdᶜ ≤ 1 / 128 + (1 / 4 - 1 / 4 * μ.real {ω | (3 / 5 : ℝ) ≤ B j T ω}) := by
    linarith
  linarith

end
end MindFormal.A705SharedDescriptions
