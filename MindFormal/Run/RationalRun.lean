import MindFormal.Run.NativeHeldFocus
import MindFormal.Run.RationalCorridor
import MindFormal.Run.ChapterBundles
set_option linter.style.header false
set_option linter.style.whitespace false
set_option synthInstance.maxSize 4096

/-!
02.12, 02.20: a mind given as rational data, run. Its admitted experiment at constant noise of a
chosen size: the data's instance and admission, a world that delivers the schedule's input and
ignores actions, the data's start. The data's own reference, with a checked certificate, gives the
held corridor's controls: the reference's bounds from the certificate, no input or start mismatch,
and the native focus margins from a rational check of the certificate's ranges. The noise's size is
chosen, from the drift's proved Lipschitz constant, so that the corridor's error is a given number.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.20: a product of two numbers each within r of a1, a2 lies within r(|a1|+|a2|)+r² of a1·a2. -/
theorem mul_near {y1 y2 a1 a2 r : ℝ} (h1 : |y1 - a1| ≤ r) (h2 : |y2 - a2| ≤ r) :
    |y1 * y2 - a1 * a2| ≤ r * (|a1| + |a2|) + r * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h1
  have e : y1 * y2 - a1 * a2 = (y1 - a1) * a2 + a1 * (y2 - a2) + (y1 - a1) * (y2 - a2) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have := mul_le_mul_of_nonneg_right h1 (abs_nonneg a2)
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg a1)
  have := mul_le_mul h1 h2 (abs_nonneg _) hr
  nlinarith

namespace RationalMind

variable {N n : ℕ} {T Λ J : Type} [Fintype T] [Fintype Λ] [Fintype J]
  (D : RationalMind N n T Λ J)

/-- 02.20: the schedule's input as a function of real time. -/
def scheduleInput : ℝ → Fin N → ℝ := schedRead inputRead D.schedule 0

omit [Fintype T] [Fintype Λ] [Fintype J] in
theorem scheduleInput_measurable : Measurable D.scheduleInput :=
  schedRead_measurable _ (fun _ ↦ continuous_pi fun _ ↦ reval_continuous _) _ _

/-- 02.20: the largest absolute row sum of the loading. -/
def loadMax : ℚ := listMax D.stateVars fun c ↦ ∑ j, |D.loading c j|

/-- 02.20: a bound on the certificate's state norm over all its pieces. -/
def certNorm (C : Certificate N n T Λ) : ℚ :=
  listMax (List.range D.schedule.length) (D.normAt C)

omit [Fintype J] in
/-- 02.20: the data's own reference meets the certificate's conditions. -/
theorem reference_certified (hD : D.Admissible) (hW : D.WellPosed) {C : Certificate N n T Λ}
    (hC : D.check C = true) : D.Certified C (D.reference hD hW) := by
  have hη : (0 : ℝ) ≤ C.η := by
    have h := hC
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1.2
  refine ⟨hD, hC, D.physicalRegular hD, D.represents_drift hD, le_rfl,
    fun c ↦ rfl, fun k hk t ht i ↦ ?_, fun k hk ↦ ?_, fun k hk t ht i ↦ ?_⟩
  · change |schedRead inputRead D.schedule 0 t i - _| ≤ _
    rw [D.schedRead_on_piece inputRead hW hk ht]
    simpa [inputRead] using hη
  · have hc : Continuous fun t : ℝ ↦ inputRead (D.pieceAt k) (t - D.breaks k) :=
      continuous_pi fun i ↦ (reval_continuous _).comp (continuous_id.sub continuous_const)
    refine hc.continuousOn.congr fun t ht ↦ ?_
    change schedRead inputRead D.schedule 0 t = _
    rw [D.schedRead_on_piece inputRead hW hk ht]
  · change schedRead focusRead D.schedule 0 t i = _
    rw [D.schedRead_on_piece focusRead hW hk ht]
    rfl

omit [Fintype J] in
/-- 02.20: the data's own reference stays within the certificate's norm bound. -/
theorem reference_norm_le (hD : D.Admissible) (hW : D.WellPosed) {C : Certificate N n T Λ}
    (hC : D.check C = true) (t : HorizonTime (D.horizon hW)) :
    ‖(D.reference hD hW).path t‖ ≤ D.certNorm C := by
  have hm : 0 < D.schedule.length := List.length_pos_of_ne_nil hW.schedule_nonempty
  obtain ⟨k, hk, hkt⟩ := D.exists_piece (t := t) t.property hm
  have h := ((D.certificate_margins (D.reference_certified hD hW hC)) k hk).2.1 t hkt
  rw [show (D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg t =
    (D.reference hD hW).path t from Set.IccExtend_val _ _ t] at h
  refine h.trans ?_
  exact_mod_cast le_listMax (f := D.normAt C) (List.mem_range.mpr hk)

/-- 02.20: the low and high ends of a content's attention read over piece k of the certificate,
every coordinate widened by E. -/
def attentionRange (C : Certificate N n T Λ) (E : ℚ) (k : ℕ) (i : Fin N) : ℚ × ℚ :=
  let lo := fun v ↦ D.lowerAt C k v - E
  let hi := fun v ↦ D.upperAt C k v + E
  (D.attentionActivity * lo (.inr (.inl i)) + ∑ b, ∑ t,
      min (D.attentionValue b t * lo (.inr (.inr (.inl (i, b, t)))))
        (D.attentionValue b t * hi (.inr (.inr (.inl (i, b, t))))),
    D.attentionActivity * hi (.inr (.inl i)) + ∑ b, ∑ t,
      max (D.attentionValue b t * lo (.inr (.inr (.inl (i, b, t)))))
        (D.attentionValue b t * hi (.inr (.inr (.inl (i, b, t))))))

/-- 02.12, 02.20: THE HELD MARGIN CHECK, by rational arithmetic only: on every piece of the
certificate, every state within E of the tube has the held content (if any) aware and its
attention read at its bar, and every other content unaware or its attention read below its bar. -/
def heldCheck (C : Certificate N n T Λ) (E : ℚ) (held : Option (Fin N)) : Bool :=
  (List.range D.schedule.length).all fun k ↦ (List.finRange N).all fun i ↦
    if held = some i then
      decide (D.awarenessBar ≤ D.lowerAt C k (.inr (.inl i)) - E) &&
        decide (D.attentionBar ≤ (D.attentionRange C E k i).1)
    else
      decide (D.upperAt C k (.inr (.inl i)) + E < D.awarenessBar) ||
        decide ((D.attentionRange C E k i).2 < D.attentionBar)

omit [Fintype Λ] [Fintype J] in
/-- 02.12: the attention read of a state whose coordinates lie in [lo, hi] lies in the range. -/
theorem attentionRange_sound (hD : D.Admissible) (C : Certificate N n T Λ) (E : ℚ) (k : ℕ)
    (i : Fin N) (y : PhysicalState N n T Λ)
    (hy : ∀ v, (D.lowerAt C k v : ℝ) - E ≤ y.val v ∧ y.val v ≤ (D.upperAt C k v : ℝ) + E) :
    ((D.attentionRange C E k i).1 : ℝ) ≤
        readMap D.attentionActivity D.attentionValue (physicalReadState i y) ∧
      readMap D.attentionActivity D.attentionValue (physicalReadState i y) ≤
        (D.attentionRange C E k i).2 := by
  have ha : (0 : ℝ) ≤ D.attentionActivity := by exact_mod_cast hD.attention_nonneg
  change _ ≤ linearRead _ _ _ ∧ linearRead _ _ _ ≤ _
  rw [linearRead_apply]
  simp only [attentionRange]
  push_cast
  have hx := hy (.inr (.inl i))
  have hterm (b : Fin n) (t : T) :
      min ((D.attentionValue b t : ℝ) * ((D.lowerAt C k (.inr (.inr (.inl (i, b, t)))) : ℝ) - E))
          ((D.attentionValue b t : ℝ) * ((D.upperAt C k (.inr (.inr (.inl (i, b, t)))) : ℝ) + E))
        ≤ (D.attentionValue b t : ℝ) * mindValue y.val i b t ∧
      (D.attentionValue b t : ℝ) * mindValue y.val i b t ≤
        max ((D.attentionValue b t : ℝ) * ((D.lowerAt C k (.inr (.inr (.inl (i, b, t)))) : ℝ) - E))
          ((D.attentionValue b t : ℝ) * ((D.upperAt C k (.inr (.inr (.inl (i, b, t)))) : ℝ) + E))
        := by
    have hv := hy (.inr (.inr (.inl (i, b, t))))
    change _ ≤ y.val _ ∧ y.val _ ≤ _ at hv
    change _ ≤ _ * y.val (.inr (.inr (.inl (i, b, t)))) ∧ _ * y.val _ ≤ _
    rcases le_total 0 (D.attentionValue b t : ℝ) with hw | hw
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv.1 hw),
        (mul_le_mul_of_nonneg_left hv.2 hw).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv.2 hw),
        (mul_le_mul_of_nonpos_left hv.1 hw).trans (le_max_left _ _)⟩
  change _ ≤ _ * mindActivity y.val i + _ ∧ _ * mindActivity y.val i + _ ≤ _
  change _ ≤ y.val _ ∧ y.val _ ≤ _ at hx
  constructor
  · exact add_le_add (mul_le_mul_of_nonneg_left hx.1 ha)
      (Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun t _ ↦ (hterm b t).1)
  · exact add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun t _ ↦ (hterm b t).2)

omit [Fintype J] in
/-- 02.12, 02.20: THE HELD MARGINS FROM THE CHECK. If the certificate and the held check pass, then
at every time of the schedule and every physical state within E of the data's own reference, a
content's focus guard is nonnegative exactly when it is the held content. -/
theorem heldCheck_sound (hD : D.Admissible) (hW : D.WellPosed) {C : Certificate N n T Λ}
    (hC : D.check C = true) {E : ℚ} (held : Option (Fin N)) (hh : D.heldCheck C E held = true)
    (e : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (D.horizon hW : ℝ)) (y : PhysicalState N n T Λ)
    (hy : ‖y.val - (D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg t‖ ≤ E)
    (i : Fin N) :
    (0 ≤ (D.toInstance hD e).reads.guards true y i ↔ held = some i) := by
  have hm : 0 < D.schedule.length := List.length_pos_of_ne_nil hW.schedule_nonempty
  obtain ⟨k, hk, hkt⟩ := D.exists_piece (t := t) ht hm
  have hmar := ((D.certificate_margins (D.reference_certified hD hW hC)) k hk).1 t hkt
  have hbox : ∀ v, (D.lowerAt C k v : ℝ) - E ≤ y.val v ∧ y.val v ≤ (D.upperAt C k v : ℝ) + E := by
    intro v
    have h1 := (norm_le_pi_norm (y.val - (D.reference hD hW).path.IccExtend _ t) v).trans hy
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    have h2 := hmar v
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, h2.1, h2.2]
  have hatt := D.attentionRange_sound hD C E k i y hbox
  have hcheck : (if held = some i then
      decide (D.awarenessBar ≤ D.lowerAt C k (.inr (.inl i)) - E) &&
        decide (D.attentionBar ≤ (D.attentionRange C E k i).1)
    else decide (D.upperAt C k (.inr (.inl i)) + E < D.awarenessBar) ||
        decide ((D.attentionRange C E k i).2 < D.attentionBar)) = true := by
    simp only [heldCheck, List.all_eq_true, List.mem_range, List.mem_finRange, forall_const]
      at hh
    exact hh k hk i
  have hact : (D.lowerAt C k (.inr (.inl i)) : ℝ) - E ≤ mindActivity y.val i ∧
      mindActivity y.val i ≤ (D.upperAt C k (.inr (.inl i)) : ℝ) + E := hbox (.inr (.inl i))
  change 0 ≤ min (mindActivity y.val i - (D.awarenessBar : ℝ))
    (readMap D.attentionActivity D.attentionValue (physicalReadState i y) -
      (D.attentionBar : ℝ)) ↔ _
  by_cases hi : held = some i
  · simp only [hi, ite_true] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have h1 : ((D.awarenessBar : ℚ) : ℝ) ≤ ((D.lowerAt C k (.inr (.inl i)) - E : ℚ) : ℝ) := by
      exact_mod_cast hcheck.1
    have h2 : ((D.attentionBar : ℚ) : ℝ) ≤ ((D.attentionRange C E k i).1 : ℝ) := by
      exact_mod_cast hcheck.2
    push_cast at h1
    simp only [hi, iff_true]
    exact le_min (by linarith [hact.1]) (by linarith [hatt.1])
  · simp only [hi, ite_false] at hcheck
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcheck
    simp only [hi, iff_false, not_le]
    rcases hcheck with h | h
    · have h1 : ((D.upperAt C k (.inr (.inl i)) + E : ℚ) : ℝ) < ((D.awarenessBar : ℚ) : ℝ) := by
        exact_mod_cast h
      push_cast at h1
      exact (min_le_left _ _).trans_lt (by linarith [hact.2])
    · have h1 : ((D.attentionRange C E k i).2 : ℝ) < ((D.attentionBar : ℚ) : ℝ) := by
        exact_mod_cast h
      exact (min_le_right _ _).trans_lt (by linarith [hatt.2])

/-- 02.20: the certificate path's value at the end of piece k. -/
def endValue (C : Certificate N n T Λ) (k : ℕ) (v : CoordinateIndex (Fin N) n T Λ) : ℚ :=
  qeval ((C.at k).path v) (D.pieceAt k).dur

omit [Fintype J] in
/-- 02.20: a state within E of the data's own reference lies, on each piece, in the piece's range
widened by E, and at the piece's end within ρ_k + E of the end value. -/
theorem near_reference_coordinates (hD : D.Admissible) (hW : D.WellPosed)
    {C : Certificate N n T Λ} (hC : D.check C = true) {E : ℝ} {k : ℕ}
    (hk : k < D.schedule.length) {t : ℝ} (y : MindState (Fin N) n T Λ)
    (hy : ‖y - (D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg t‖ ≤ E) :
    (t ∈ Icc (D.breaks k : ℝ) (D.breaks (k + 1)) → ∀ v,
      (D.lowerAt C k v : ℝ) - E ≤ y v ∧ y v ≤ (D.upperAt C k v : ℝ) + E) ∧
    (t = D.breaks (k + 1) → ∀ v, |y v - D.endValue C k v| ≤ (C.at k).ρ + E) := by
  have hmar := (D.certificate_margins (D.reference_certified hD hW hC)) k hk
  have hc (v : CoordinateIndex (Fin N) n T Λ) :
      |y v - (D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg t v| ≤ E := by
    have h := (norm_le_pi_norm (y - (D.reference hD hW).path.IccExtend _ t) v).trans hy
    rwa [Pi.sub_apply, Real.norm_eq_abs] at h
  refine ⟨fun ht v ↦ ?_, fun ht v ↦ ?_⟩
  · have h1 := hmar.1 t ht v
    have h2 := hc v
    constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]
  · subst ht
    have h1 := hmar.2.2 v
    have h2 := hc v
    calc |y v - D.endValue C k v| ≤
          |y v - (D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg
            (D.breaks (k + 1)) v| +
          |(D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg (D.breaks (k + 1)) v -
            D.endValue C k v| := abs_sub_le _ _ _
      _ ≤ E + (C.at k).ρ := by
          refine add_le_add h2 ?_
          simpa [endValue] using h1
      _ = _ := add_comm _ _

/-- 02.20: the box of states within r of the certificate's end of piece k, with the input u and
focus q fixed. -/
def endBox (C : Certificate N n T Λ) (k : ℕ) (r : ℚ) (u q : Fin N → ℚ) :
    Var N n T Λ → ℚ × ℚ :=
  Sum.elim (fun v ↦ (D.endValue C k v - r, D.endValue C k v + r))
    (Sum.elim (fun i ↦ (u i, u i)) (fun i ↦ (q i, q i)))

omit [Fintype J] in
/-- 02.12, 02.20: THE TARGET NEAR A PIECE'S END. If box arithmetic defines content i's target over
the end box, then at every state within r of the end of piece k, under input u and focus q, the
complete target of i lies in the box's range. -/
theorem target_endBox (hD : D.Admissible) (C : Certificate N n T Λ) (k : ℕ) (r : ℚ)
    (u q : Fin N → ℚ) (i : Fin N) (hok : ((D.targetE i).bound (D.endBox C k r u q)).ok = true)
    (y : MindState (Fin N) n T Λ) (hy : ∀ v, |y v - D.endValue C k v| ≤ r) :
    (((D.targetE i).bound (D.endBox C k r u q)).lo : ℝ) ≤
        normalizedTarget (D.drift hD).activity.σ (D.drift hD).activity.g
          (assembledInputs (D.drift hD) (fun j ↦ (u j : ℝ)) (fun j ↦ (q j : ℝ)) y) i ∧
      normalizedTarget (D.drift hD).activity.σ (D.drift hD).activity.g
          (assembledInputs (D.drift hD) (fun j ↦ (u j : ℝ)) (fun j ↦ (q j : ℝ)) y) i ≤
        ((D.targetE i).bound (D.endBox C k r u q)).hi := by
  have hin : RExpr.InBox (D.endBox C k r u q)
      (Sum.elim y (Sum.elim (fun j ↦ (u j : ℝ)) (fun j ↦ (q j : ℝ)))) := by
    intro v
    rcases v with v | (j | j)
    · have h := abs_le.mp (hy v)
      simp only [endBox, Sum.elim_inl]
      push_cast
      constructor <;> linarith [h.1, h.2]
    · simp [endBox]
    · simp [endBox]
  have h := (RExpr.bound_sound _ (D.targetE i) hok).1 _ hin
  rwa [D.eval_targetE hD] at h

/-- 02.20: eight-level excursions of eight sources over a positive horizon at most 9/4 fail with
probability at most 16e^{-128/9} ≤ 1/100. -/
theorem eight_source_failure {H : ℝ≥0} (hH0 : 0 < (H : ℝ)) (hH : (H : ℝ) ≤ 9/4) :
    min 1 (sourceExcursionFailure H (fun _ : Fin 8 ↦ 8)) ≤ 1/100 := by
  have hHne : H ≠ 0 := by intro h; rw [h] at hH0; norm_num at hH0
  have he : (1600 : ℝ) ≤ Real.exp 14 := by
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h14 : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h14]
    calc (1600 : ℝ) ≤ 2.7 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h1 14
  have hx : Real.exp (-((8 : ℝ) ^ 2) / (2 * H)) ≤ 1/1600 := by
    have h1 : -((8 : ℝ) ^ 2) / (2 * H) ≤ -14 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc Real.exp (-((8 : ℝ) ^ 2) / (2 * H)) ≤ Real.exp (-14) := Real.exp_le_exp.mpr h1
      _ = 1 / Real.exp 14 := by rw [Real.exp_neg, one_div]
      _ ≤ 1/1600 := one_div_le_one_div_of_le (by norm_num) he
  refine (min_le_right _ _).trans ?_
  simp only [sourceExcursionFailure, hHne, ite_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-- 02.20 (03.14 (D5)): eight sources at levels b/e over a horizon H > 0 fail with probability at
most 16exp(−b²/(2e²H)), the sum over the sources of 2exp(−b²/(2G_d²H)) at amplitude G_d = e. -/
theorem eight_source_bound {H : ℝ≥0} {h b e : ℝ} (hH : (H : ℝ) = h) (hh : 0 < h) (he : 0 < e) :
    1 - 16 * Real.exp (-b ^ 2 / (2 * e ^ 2 * h)) ≤
      1 - min 1 (sourceExcursionFailure H (fun _ : Fin 8 ↦ b / e)) := by
  have hH0 : H ≠ 0 := by intro h0; rw [h0] at hH; simp at hH; linarith
  have harg : -(b / e) ^ 2 / (2 * h) = -b ^ 2 / (2 * e ^ 2 * h) := by field_simp
  have hfail : sourceExcursionFailure H (fun _ : Fin 8 ↦ b / e) =
      16 * Real.exp (-b ^ 2 / (2 * e ^ 2 * h)) := by
    simp only [sourceExcursionFailure, hH0, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hH, harg]
    norm_num
    ring
  rw [hfail]
  linarith [min_le_right 1 (16 * Real.exp (-b ^ 2 / (2 * e ^ 2 * h)))]

open Filter Topology in
/-- 02.20 (03.14 (D5)): at a fixed allowance b > 0 and horizon h > 0, the bound
1 − 16exp(−b²/(2e²h)) tends to one as the amplitude e tends to zero. -/
theorem eight_source_limit {b h : ℝ} (hb : 0 < b) (hh : 0 < h) :
    Tendsto (fun e : ℝ ↦ 1 - 16 * Real.exp (-b ^ 2 / (2 * e ^ 2 * h))) (𝓝[>] 0) (𝓝 1) := by
  have hc : 0 < b ^ 2 / (2 * h) := by positivity
  have h1 : Tendsto (fun e : ℝ ↦ e ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun e : ℝ ↦ e ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he using pow_pos (mem_Ioi.mp he) 2
  have h2 : Tendsto (fun e : ℝ ↦ -(b ^ 2 / (2 * h)) * (e ^ 2)⁻¹) (𝓝[>] 0) atBot :=
    (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop_of_neg (by linarith)
  have h4 := ((Real.tendsto_exp_atBot.comp h2).const_mul 16).const_sub 1
  rw [mul_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  simp only [Function.comp_apply]
  congr 3
  have : e ≠ 0 := (mem_Ioi.mp he).ne'
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- 02.12: the schedule's world: it delivers the schedule's input and ignores actions. -/
def scheduleWorld (hD : D.Admissible) (hW : D.WellPosed) (hs : D.sensed = Finset.univ) (e : ℝ)
    (G : EquationGround Ω J) : ConstructedWorld (D.toInstance hD e) G where
  world := fun t _ _ ↦ D.scheduleInput t
  causal := {
    joint := by
      change Measurable (fun p : (ℝ≥0 × {h : FiniteActionHistory (Fin N) //
        ChronologicalHistory h}) × Ω ↦ D.scheduleInput p.1.1)
      exact D.scheduleInput_measurable.comp (measurable_coe_nnreal_real.comp measurable_fst.fst)
    history_progressive := fun H ↦ by
      exact D.scheduleInput_measurable.comp (measurable_coe_nnreal_real.comp
        (measurable_subtype_coe.comp measurable_fst.fst))
    common_bound := Filter.Eventually.of_forall (fun _ _ _ _ _ ↦
      ⟨D.inputBound, by exact_mod_cast listMax_nonneg _ _,
        fun t ht ↦ (D.schedRead_input_bound hW ht.1).1⟩) }
  nonnegative := fun _ _ _ t ht ↦ (D.schedRead_input_bound hW ht).2
  off_sensed := fun _ _ _ _ _ i hi ↦ False.elim (hi (by
    change i ∈ D.sensed; rw [hs]; exact Finset.mem_univ i))

/-- 02.12, 02.20: THE DATA RUN AS AN ADMITTED EXPERIMENT: the data's instance and admission at
constant noise e times the loading, the schedule's world and the data's start. Only a completed
Brownian ground is supplied. -/
def experiment (hD : D.Admissible) (hW : D.WellPosed) (hs : D.sensed = Finset.univ) {e : ℝ}
    (he : 0 < e) (G : EquationGround Ω J) (hG : CompletedEquationGround G) :
    AdmittedExperiment Ω N n T Λ J where
  mind := D.toInstance hD e
  admission := D.admission hD he
  constant := ⟨fun c j ↦ e * D.loading c j, fun _ ↦ rfl⟩
  ground := G
  completed := hG
  world := D.scheduleWorld hD hW hs e G
  start := ⟨fun _ ↦ (D.reference hD hW).start, measurable_const⟩

/-- 02.20: on the solver's common event the actual input is the schedule's. -/
theorem experiment_input (hD : D.Admissible) (hW : D.WellPosed) (hs : D.sensed = Finset.univ)
    {e : ℝ} (he : 0 < e) (G : EquationGround Ω J) (hG : CompletedEquationGround G) (z : Ω)
    (hz : (D.experiment hD hW hs he G hG).data.toPhysicalBrownianData.Good z) {t : ℝ}
    (ht : 0 ≤ t) :
    ((D.experiment hD hW hs he G hG).data.toPhysicalBrownianData.globalData z).input t =
      D.scheduleInput t := by
  simp only [PhysicalGlobalData.input, PhysicalNoiseData.globalData, hz, ite_true,
    max_eq_left ht]
  rfl

/-- 02.20: the drift's proved Lipschitz constant on the box of the schedule's input and the
certificate's state norm plus one. -/
def heldK (hD : D.Admissible) (C : Certificate N n T Λ) : ℝ :=
  fullBoxLipschitz (D.drift hD) (D.physicalRegular hD) D.inputBound (D.certNorm C + 1)

/-- 02.20: THE NOISE'S CHOSEN SIZE for a corridor error E: E/(16·loadMax·e^{2KH}). -/
def heldNoise (hD : D.Admissible) (hW : D.WellPosed) (C : Certificate N n T Λ) (E : ℚ) : ℝ :=
  E / (16 * D.loadMax * Real.exp (2 * D.heldK hD C * D.horizon hW))

theorem heldNoise_pos (hD : D.Admissible) (hW : D.WellPosed) (C : Certificate N n T Λ) {E : ℚ}
    (hE : 0 < E) (hL : 0 < D.loadMax) : 0 < D.heldNoise hD hW C E := by
  unfold heldNoise
  have : (0 : ℝ) < D.loadMax := by exact_mod_cast hL
  have : (0 : ℝ) < E := by exact_mod_cast hE
  positivity

/-- 02.20: the held run: the data's experiment at the chosen noise. -/
def heldExperiment (hD : D.Admissible) (hW : D.WellPosed) (hs : D.sensed = Finset.univ)
    (C : Certificate N n T Λ) {E : ℚ} (hE : 0 < E) (hL : 0 < D.loadMax) (G : EquationGround Ω J)
    (hG : CompletedEquationGround G) : AdmittedExperiment Ω N n T Λ J :=
  D.experiment hD hW hs (D.heldNoise_pos hD hW C hE hL) G hG

/-- 02.20: THE HELD CONTROLS of the data's run at noise size e from a checked certificate: input
radius the schedule's bound, reference radius the certificate's norm, clearance one, no start or
input mismatch, source levels 8e_E/e, with e_E the chosen size for error E, so that the driver bound
is 8·e_E·loadMax at every e; the held mode of the schedule's focus and the native margins from the
held check at error E < 1. -/
def heldControl (hD : D.Admissible) (hW : D.WellPosed) (hs : D.sensed = Finset.univ)
    {C : Certificate N n T Λ} (hC : D.check C = true) {E : ℚ} (hE : 0 < E) (hE1 : E < 1)
    (hL : 0 < D.loadMax) (held : Option (Fin N))
    (hfocus : ∀ p ∈ D.schedule, ∀ i, p.focus i = if held = some i then 1 else 0)
    (hh : D.heldCheck C E held = true) {e : ℝ} (he : 0 < e) (G : EquationGround Ω J)
    (hG : CompletedEquationGround G) :
    LearningHeldControl (D.experiment hD hW hs he G hG).data.toPhysicalBrownianData
      (fun _ ↦ D.reference hD hW) :=
  let e₀ := D.heldNoise hD hW C E
  have he₀ : 0 < e₀ := D.heldNoise_pos hD hW C hE hL
  have hLr : (0 : ℝ) < D.loadMax := by exact_mod_cast hL
  have herr : learningCorridorError (D.drift hD) (D.physicalRegular hD) (D.horizon hW)
      D.inputBound (D.certNorm C) 1 0 (8 * e₀ * D.loadMax) 0 0 = E := by
    unfold learningCorridorError
    change 2 * (0 + 8 * e₀ * D.loadMax + D.heldK hD C * (0 + 0)) *
      Real.exp (2 * D.heldK hD C * D.horizon hW) = E
    have hx := Real.exp_pos (2 * D.heldK hD C * D.horizon hW)
    simp only [e₀, heldNoise]
    field_simp
    ring
  { U := D.inputBound
    B := D.certNorm C
    C := 1
    d0 := 0
    dw := 8 * e₀ * D.loadMax
    Δu := 0
    εu := 0
    hU := by exact_mod_cast listMax_nonneg _ _
    hB := by exact_mod_cast listMax_nonneg _ _
    hC := zero_le_one
    hd0 := le_rfl
    hdw := by positivity
    hΔu := le_rfl
    levels := fun _ ↦ 8 * e₀ / e
    levels_pos := fun _ ↦ by positivity
    rows := fun c ↦ by
      change (∑ j, |e * (D.loading c j : ℝ)| * (8 * e₀ / e)) ≤ 8 * e₀ * D.loadMax
      have hrow : (∑ j, |(D.loading c j : ℝ)|) ≤ D.loadMax := by
        have h := le_listMax (f := fun c ↦ ∑ j, |D.loading c j|) (D.mem_stateVars hD c)
        exact_mod_cast h
      calc (∑ j, |e * (D.loading c j : ℝ)| * (8 * e₀ / e)) =
            8 * e₀ * ∑ j, |(D.loading c j : ℝ)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_pos he]
            field_simp
        _ ≤ 8 * e₀ * D.loadMax := mul_le_mul_of_nonneg_left hrow (by positivity)
    world := {z | (D.experiment hD hW hs he G hG).data.toPhysicalBrownianData.Good z}
    world_measurable :=
      ((D.experiment hD hW hs he G hG).data.toPhysicalBrownianData.filtration.le 0) _
        (physicalBrownian_good_measurable _)
    world_mass := by
      let S := (D.experiment hD hW hs he G hG).data.toPhysicalBrownianData
      have : IsProbabilityMeasure S.μ := G.probability
      change 1 - 0 ≤ S.μ.real {z | S.Good z}
      rw [measureReal_congr (ae_eq_univ.mpr (physicalBrownian_good_ae S))]
      simp
    reference_bound := fun _ t ↦ D.reference_norm_le hD hW hC t
    reference_input := fun _ t ht ↦ (D.schedRead_input_bound hW ht.1).1
    start_bound := fun _ ↦ by
      change ‖(D.reference hD hW).start.val - (D.reference hD hW).start.val‖ ≤ 0
      simp
    input_bound := fun z hz t ht ↦ by
      rw [D.experiment_input hD hW hs he G hG z hz ht.1]
      exact (D.schedRead_input_bound hW ht.1).1
    input_error := fun z hz t ↦ by
      have h0 : (∫ s in (0 : ℝ)..(t : ℝ),
          ‖((D.experiment hD hW hs he G hG).data.toPhysicalBrownianData.globalData
            z).input s - (D.reference hD hW).input s‖) = ∫ _s in (0 : ℝ)..(t : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs'
        rw [uIcc_of_le t.property.1] at hs'
        dsimp only
        rw [D.experiment_input hD hW hs he G hG z hz hs'.1]
        change ‖D.scheduleInput s - D.scheduleInput s‖ = 0
        simp
      rw [h0]
      simp
    held := held
    mode := fun _ t ht ↦ by
      funext i
      obtain ⟨k, hk, hkt⟩ := D.exists_piece_Ico (t := t) ht
      change schedRead focusRead D.schedule 0 t i = heldMode held i
      rw [D.schedRead_on_piece focusRead hW hk hkt]
      have hp : D.pieceAt k ∈ D.schedule := by
        simp only [pieceAt, List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_mem hk
      simp only [focusRead, hfocus _ hp i, heldMode]
      split_ifs <;> simp
    closure := by
      change learningCorridorError (D.drift hD) (D.physicalRegular hD) (D.horizon hW)
        D.inputBound (D.certNorm C) 1 0 (8 * e₀ * D.loadMax) 0 0 < 1
      rw [herr]; exact_mod_cast hE1
    margins := fun _ t ht y hy i ↦ by
      have hy' : ‖y.val - (D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg t‖ ≤ E :=
        hy.trans_eq herr
      exact D.heldCheck_sound hD hW hC held hh e ht y hy' i }

/-- 02.12, 02.20: THE DATA RUN'S EVENT AT ANY NOISE SIZE. For admissible, well-posed data with
every content sensed, a checked certificate, a schedule whose focus is the held mode throughout and
a passing held check at error E < 1: the data's run at every noise size e > 0 has a measurable
event of mass at least 1 − min(1, Σ_j 2exp(−b²/(2e²H))), b = 8e_E with e_E the chosen size for E,
on which, at every time of the schedule, the actual state is within E of the data's own reference,
its own native focus pulse is the held mode, and its input is the schedule's; it starts at the
data's start. -/
theorem noise_event (hD : D.Admissible) (hW : D.WellPosed) (hs : D.sensed = Finset.univ)
    {C : Certificate N n T Λ} (hC : D.check C = true) {E : ℚ} (hE : 0 < E) (hE1 : E < 1)
    (hL : 0 < D.loadMax) (held : Option (Fin N))
    (hfocus : ∀ p ∈ D.schedule, ∀ i, p.focus i = if held = some i then 1 else 0)
    (hh : D.heldCheck C E held = true) {e : ℝ} (he : 0 < e) (G : EquationGround Ω J)
    (hG : CompletedEquationGround G) :
    let S := (D.experiment hD hW hs he G hG).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (sourceExcursionFailure (D.horizon hW)
        (fun _ : J ↦ 8 * D.heldNoise hD hW C E / e)) ≤ G.μ.real good ∧
      ∀ z ∈ good, (S.globalData z).state 0 = (fun c ↦ (D.start c : ℝ)) ∧
        ∀ t ∈ Icc 0 (D.horizon hW : ℝ),
          ‖(S.globalData z).state t -
            (D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg t‖ ≤ E ∧
          (S.globalData z).pulse t = heldMode held ∧
          (S.globalData z).input t = D.scheduleInput t := by
  intro S
  have : IsProbabilityMeasure S.μ := G.probability
  let P := D.heldControl hD hW hs hC hE hE1 hL held hfocus hh he G hG
  obtain ⟨good, hmeas, hgood, hmass, hpath⟩ := physical_learning_held_event S _ P
  refine ⟨good, hmeas, ?_, fun z hz ↦ ⟨?_, fun t ht ↦ ⟨?_, (hpath z hz t ht).2, ?_⟩⟩⟩
  · change 1 - min 1 (0 + sourceExcursionFailure (D.horizon hW)
      (fun _ : J ↦ 8 * D.heldNoise hD hW C E / e)) ≤ G.μ.real good at hmass
    simpa using hmass
  · rw [physicalGlobal_state_zero]
    rfl
  · have h := (hpath z hz t ht).1
    have he' : P.error = E := by
      change learningCorridorError (D.drift hD) (D.physicalRegular hD) (D.horizon hW)
        D.inputBound (D.certNorm C) 1 0 (8 * D.heldNoise hD hW C E * D.loadMax) 0 0 = E
      unfold learningCorridorError
      change 2 * (0 + 8 * D.heldNoise hD hW C E * D.loadMax + D.heldK hD C * (0 + 0)) *
        Real.exp (2 * D.heldK hD C * D.horizon hW) = E
      have hLr : (0 : ℝ) < D.loadMax := by exact_mod_cast hL
      have hx := Real.exp_pos (2 * D.heldK hD C * D.horizon hW)
      simp only [heldNoise]
      field_simp
      ring
    rwa [he'] at h
  · exact D.experiment_input hD hW hs he G hG z (hgood hz) ht.1

/-- 02.12, 02.20: THE HELD RUN'S EVENT: the event at the chosen noise size for E, where the source
levels are eight, of mass at least 1 − min(1, the sources' eight-level excursion failure). -/
theorem held_event (hD : D.Admissible) (hW : D.WellPosed) (hs : D.sensed = Finset.univ)
    {C : Certificate N n T Λ} (hC : D.check C = true) {E : ℚ} (hE : 0 < E) (hE1 : E < 1)
    (hL : 0 < D.loadMax) (held : Option (Fin N))
    (hfocus : ∀ p ∈ D.schedule, ∀ i, p.focus i = if held = some i then 1 else 0)
    (hh : D.heldCheck C E held = true) (G : EquationGround Ω J) (hG : CompletedEquationGround G) :
    let S := (D.heldExperiment hD hW hs C hE hL G hG).data.toPhysicalBrownianData
    ∃ good : Set Ω, MeasurableSet good ∧
      1 - min 1 (sourceExcursionFailure (D.horizon hW) (fun _ : J ↦ 8)) ≤ G.μ.real good ∧
      ∀ z ∈ good, (S.globalData z).state 0 = (fun c ↦ (D.start c : ℝ)) ∧
        ∀ t ∈ Icc 0 (D.horizon hW : ℝ),
          ‖(S.globalData z).state t -
            (D.reference hD hW).path.IccExtend (D.horizon hW).coe_nonneg t‖ ≤ E ∧
          (S.globalData z).pulse t = heldMode held ∧
          (S.globalData z).input t = D.scheduleInput t := by
  have h8 : (fun _ : J ↦ 8 * D.heldNoise hD hW C E / D.heldNoise hD hW C E) = fun _ ↦ 8 := by
    funext
    have := (D.heldNoise_pos hD hW C hE hL).ne'
    field_simp
  have h := D.noise_event hD hW hs hC hE hE1 hL held hfocus hh (D.heldNoise_pos hD hW C hE hL) G hG
  rw [h8] at h
  exact h

end RationalMind

end
end MindFormal
