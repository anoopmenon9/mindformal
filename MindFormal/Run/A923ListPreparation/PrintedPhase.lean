import MindFormal.Run.A923ListPreparation.OpenPhase
import MindFormal.Run.A897RecallCompletion.PhysicalPreparation

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! 05.24's printed preparation for one serial position on one sample, and
its derivation of the read contract. The III credit (24.1), the attended
full-pool comparison with the all-content numerator bounds following (23.1),
the IV attention, the action clock and the reporting exclusions are stated as
the source prints them; the candidate's own numerator, its target error, the
attention mode and every V guard are derived from them. -/
namespace MindFormal.A923ListPreparation
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CompanionAttention CompanionBounds
  A881RecallReports A897RecallCompletion GivenCompleteHistory GivenHistoryDynamics
open scoped NNReal BigOperators

/-- The source's lower target `L_i` from complete numerator bounds: own lower
bound `Jlo`, every other content's upper bound `hi`. Numerators are
nonnegative, so a negative lower bound counts as zero. -/
def rangeLower {M : ℕ} (σ g Jlo : ℝ) (i : Fin M) (hi : Fin M → ℝ) : ℝ :=
  max (max Jlo 0 / (max Jlo 0 + (σ + ∑ l ∈ Finset.univ.erase i, hi l)) - g) 0

/-- The source's upper target `U_i`: own upper bound `Jhi`, every other
content's lower bound `lo`. -/
def rangeUpper {M : ℕ} (σ g Jhi : ℝ) (i : Fin M) (lo : Fin M → ℝ) : ℝ :=
  max (Jhi / (Jhi + (σ + ∑ l ∈ Finset.univ.erase i, max (lo l) 0)) - g) 0

/-- The attended drive reads the magnitude `|v|`. When the comparison value
`c = v₀ + A p` is nonnegative, `| |v| - c | ≤ |v - c|`, so the credit error
passes to the complete numerator without requiring `v` itself to be positive. -/
theorem credit_magnitude_error {v v₀ A p d₀ d₁ B R Ev eR : ℝ}
    (hd : 0 ≤ d₁) (hcredit : |v - (v₀ + A * p)| ≤ Ev) (hsign : 0 ≤ v₀ + A * p)
    (hremainder : |R - (B - d₀ - d₁ * v₀)| ≤ eR) (hinput : 0 ≤ B + d₁ * A * p) :
    |max (d₀ + d₁ * |v| + R) 0 - (B + d₁ * A * p)| ≤ d₁ * Ev + eR := by
  have hmag : |(|v| - (v₀ + A * p))| ≤ Ev := by
    calc |(|v| - (v₀ + A * p))| = |(|v| - |v₀ + A * p|)| := by rw [abs_of_nonneg hsign]
      _ ≤ |v - (v₀ + A * p)| := abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ Ev := hcredit
  have he : d₀ + d₁ * |v| + R - (B + d₁ * A * p) =
      d₁ * (|v| - (v₀ + A * p)) + (R - (B - d₀ - d₁ * v₀)) := by ring
  calc
    |max (d₀ + d₁ * |v| + R) 0 - (B + d₁ * A * p)| =
        |max (d₀ + d₁ * |v| + R) 0 - max (B + d₁ * A * p) 0| := by
          rw [max_eq_left hinput]
    _ ≤ |d₀ + d₁ * |v| + R - (B + d₁ * A * p)| := abs_max_sub_max_le_abs _ _ _
    _ = |d₁ * (|v| - (v₀ + A * p)) + (R - (B - d₀ - d₁ * v₀))| := by rw [he]
    _ ≤ |d₁ * (|v| - (v₀ + A * p))| + |R - (B - d₀ - d₁ * v₀)| := abs_add_le _ _
    _ ≤ d₁ * Ev + eR := by
      rw [abs_mul, abs_of_nonneg hd]
      exact add_le_add (mul_le_mul_of_nonneg_left hmag hd) hremainder

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

theorem targetPath_nonnegative (a : A) (i : Fin (N a)) (ω : Ω) (t : ℝ) :
    0 ≤ targetPath E a i ω t := by
  unfold targetPath GivenCompleteHistory.target normalizedTarget
  exact le_max_right _ _

/-- Complete numerator bounds place the actual full-pool target in the
source's range `[L_i, U_i]`. -/
theorem native_range_target (a : A) (i : Fin (N a)) (ω : Ω) (t Jlo Jhi : ℝ)
    (lo hi : Fin (N a) → ℝ)
    (hown : Jlo ≤ nativeNumerator E a ω t i ∧ nativeNumerator E a ω t i ≤ Jhi)
    (hothers : ∀ l, l ≠ i → lo l ≤ nativeNumerator E a ω t l ∧ nativeNumerator E a ω t l ≤ hi l) :
    rangeLower (E.observed.member a).activity.σ (E.observed.member a).activity.g Jlo i hi ≤
        targetPath E a i ω t ∧
      targetPath E a i ω t ≤
        rangeUpper (E.observed.member a).activity.σ (E.observed.member a).activity.g Jhi i lo := by
  have hσ := (E.observed.member a).activity.σ_pos
  have hJ := native_numerator_nonnegative E a ω t
  have hmem (l : Fin (N a)) (hl : l ∈ Finset.univ.erase i) : l ≠ i := Finset.ne_of_mem_erase hl
  constructor
  · by_cases hpos : 0 < Jlo
    · unfold rangeLower
      rw [max_eq_left hpos.le]
      apply native_pool_lower E a i ω t Jlo _ hpos hown.1
      unfold nativeOtherPool
      exact add_le_add le_rfl (Finset.sum_le_sum fun l hl ↦ (hothers l (hmem l hl)).2)
    · unfold rangeLower
      rw [max_eq_right (not_lt.mp hpos), zero_div, zero_sub,
        max_eq_right (neg_nonpos.mpr (E.observed.member a).activity.g_pos.le)]
      exact targetPath_nonnegative E a i ω t
  · apply native_pool_upper E a i ω t Jhi _ ?_ hown.2
    · unfold nativeOtherPool
      exact add_le_add le_rfl (Finset.sum_le_sum fun l hl ↦
        max_le (hothers l (hmem l hl)).1 (hJ l))
    · exact add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun l _ ↦ le_max_right _ _)

/-- On a window covering the test, the original-row value innovation is
the window-free accumulated noise of that coordinate. -/
theorem native_window_innovation : ∀ᵐ ω ∂μ, ∀ (k : ℕ) (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (t : ℝ≥0),
    t ≤ (E.equations.window k).time ω →
      innovation E k a c ω t = CountableScopeRepair.CompleteProjection.coordinateInnovation E a c t ω := by
  filter_upwards [ae_all_iff.mpr fun k ↦ CountableScopeRepair.CompleteProjection.window_innovation E k]
    with ω h k a c t ht
  have htk : t ≤ (k : ℝ≥0) := ht.trans ((E.equations.window k).time_le ω)
  have hh := h k a t htk c
  rw [min_eq_left ht] at hh
  unfold innovation
  rw [Real.toNNReal_coe]
  exact hh.symm

/-- 05.24's printed preparation for the candidate `i` at serial position
with assigned points `p`, phase `[s, e]` and comparison input `remaining`
(the source's `B_j`), on sample `ω`. Every field is a printed condition:
(24.1)'s scalar III credit at rate `η c_w a_n υ p` with its four error bounds
and the comparison value `v₀ + A ≥ 0` (implied by the printed
`v₀ + A - E_v > 0`); (24.2)'s `ψ = [·]₊`, attended drive `d₀ + d₁|v|`,
remaining input (residue and every signed incoming relation) and the
complete numerator bounds of every other content with the printed range of
full targets within `d_T` of the comparison; IV attention `q = 1` throughout
the target comparison by an actual selection while aware, qualified and
ahead of every other content at its permitted focus time; (24.3)'s action
clock; and the reporting exclusions. The target comparison runs on
`[s, stop)`, `stop` the first spoken word of any label or the phase end. -/
structure PrintedPhase (a : A) (i : Fin (N a)) (D : ListPhaseModel)
    (remaining K p s : ℝ) (e : ℝ≥0) (ω : Ω) where
  valueCoordinate : Fin (n a)
  valueLabel : V a
  creditStart : ℝ≥0
  creditEnd : ℝ≥0
  credit_order : creditStart ≤ creditEnd
  encoding_before : (creditEnd : ℝ) ≤ s
  presence : ℝ
  growth : ℝ
  calibration : ℝ
  presence_positive : 0 < presence
  growth_positive : 0 < growth
  calibration_positive : 0 < calibration
  v₀ : ℝ
  ev : ℝ
  rv : ℝ
  Bv : ℝ
  bv : ℝ
  value_initial : |mindValue (E.observed.path a creditStart ω) i valueCoordinate valueLabel - v₀| ≤ ev
  credit : ∀ u ∈ Icc (creditStart : ℝ) creditEnd,
    |valueForcing E a ω i valueCoordinate valueLabel u.toNNReal -
      (E.observed.member a).drift.η valueCoordinate * presence * growth * calibration * p| ≤ rv
  later : ∀ t ∈ Ico s (phaseStop (nativeClock E a e ω false) s),
    |∫ u in (creditEnd : ℝ)..t, writer E a ω u.toNNReal
      (.inr (.inr (.inl (i, valueCoordinate, valueLabel))))| ≤ Bv
  value_noise : ∀ t ∈ Ico s (phaseStop (nativeClock E a e ω false) s),
    |CountableScopeRepair.CompleteProjection.coordinateInnovation E a
        (.inr (.inr (.inl (i, valueCoordinate, valueLabel)))) t.toNNReal ω -
      CountableScopeRepair.CompleteProjection.coordinateInnovation E a
        (.inr (.inr (.inl (i, valueCoordinate, valueLabel)))) creditStart ω| ≤ bv
  value_sign : 0 ≤ v₀ + (E.observed.member a).drift.η valueCoordinate * presence * growth *
    calibration * ((creditEnd : ℝ) - creditStart)
  d₀ : ℝ
  d₁ : ℝ
  slope_positive : 0 < d₁
  scale : K = d₁ * ((E.observed.member a).drift.η valueCoordinate * presence * growth *
    calibration * ((creditEnd : ℝ) - creditStart))
  attended_drive : ∀ t ∈ Ico s (phaseStop (nativeClock E a e ω false) s),
    (E.observed.member a).drift.drive (E.observed.input t.toNNReal ω a i) 1
      (mindValue (E.observed.path a t.toNNReal ω) i) =
        d₀ + d₁ * |mindValue (E.observed.path a t.toNNReal ω) i valueCoordinate valueLabel|
  transform : ∀ t ∈ Ico s (phaseStop (nativeClock E a e ω false) s),
    (E.observed.member a).drift.transform.ψ (listRawInput E a i ω t.toNNReal) =
      max (listRawInput E a i ω t.toNNReal) 0
  remainderError : ℝ
  remainder : ∀ t ∈ Ico s (phaseStop (nativeClock E a e ω false) s),
    |listRemainder E a i ω t.toNNReal - (remaining - d₀ - d₁ * v₀)| ≤ remainderError
  otherLower : ℝ → Fin (N a) → ℝ
  otherUpper : ℝ → Fin (N a) → ℝ
  others : ∀ t ∈ Ico s (phaseStop (nativeClock E a e ω false) s), ∀ l, l ≠ i →
    otherLower t l ≤ nativeNumerator E a ω t l ∧ nativeNumerator E a ω t l ≤ otherUpper t l
  target_range : ∀ t ∈ Ico s (phaseStop (nativeClock E a e ω false) s),
    D.target remaining K p - D.dT ≤
        rangeLower (E.observed.member a).activity.σ (E.observed.member a).activity.g
          (remaining + K * p - (d₁ * (ev + ((creditEnd : ℝ) - creditStart) * rv + Bv + bv) +
            remainderError)) i (otherUpper t) ∧
      rangeUpper (E.observed.member a).activity.σ (E.observed.member a).activity.g
          (remaining + K * p + (d₁ * (ev + ((creditEnd : ℝ) - creditStart) * rv + Bv + bv) +
            remainderError)) i (otherLower t) ≤ D.target remaining K p + D.dT
  input_positive : 0 < remaining + K * p
  focus : ∀ t ∈ Ico s (phaseStop (nativeClock E a e ω false) s),
    FocusCoverage E a e ω i t.toNNReal
  starts : 12 ≤ s
  finishes : e ≤ 32
  duration : (e : ℝ) - s = D.h
  pause_room : s + (E.observed.member a).pause false < e
  carried_action : E.observed.release a ω false ≤ s + (E.observed.member a).pause false
  initial : |activityPath E a i ω s - D.x| ≤ D.e₀
  activity_noise : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s),
    |innovationPath E a i ω t - innovationPath E a i ω s| ≤ D.bx
  rivals : ∀ t ∈ Icc s (phaseStop (nativeClock E a e ω false) s), ∀ j, j ≠ i →
    (E.observed.member a).reads.outputs j = true →
      activityPath E a j ω t < (E.observed.member a).reads.actionBar
  outside : ∀ k t, t ∈ Icc (12 : ℝ) 32 → eligibleSlot E a ω k t → t ∉ Icc s (e : ℝ) →
    activityPath E a i ω t < (E.observed.member a).reads.actionBar

/-- With `O = x`, activity below the action bar closes the V guard. -/
theorem native_below_guard (a : A) (hO : ∀ z, (E.observed.member a).reads.output z = z.val.1) :
    ∀ᵐ ω ∂μ, ∀ (i : Fin (N a)) (t : ℝ),
      ((E.observed.member a).reads.outputs i = true →
        activityPath E a i ω t < (E.observed.member a).reads.actionBar) →
      nativeActionGuard E a ω i t.toNNReal < 0 := by
  filter_upwards [native_list_output_activity E a hO] with ω ho i t h
  rw [native_action_guard]
  split_ifs with hi
  · rw [ho i t]
    linarith [h hi]
  · norm_num

/-- The printed preparation derives the read contract. The attention mode,
the value at every comparison time, the candidate's own numerator, the
full-pool target error and every V guard are conclusions. -/
theorem native_printed_phase (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (hO : ∀ z, (E.observed.member a).reads.output z = z.val.1)
    (hk : ∀ δ, (E.observed.member a).drift.response δ = δ) :
    ∀ᵐ ω ∂μ, ∀ i D remaining K p s e,
      1 ≤ p → D.ν = (E.observed.member a).activity.ν →
      D.w = (E.observed.member a).reads.actionBar →
      (E.observed.member a).reads.outputs i = true →
      PrintedPhase E a i D remaining K p s e ω →
        OpenListPhaseBudget E a i D remaining K p s e ω := by
  filter_upwards [native_numeral_credit E floor, native_prepared_focus_coverage E,
    native_list_output_activity E a hO, native_below_guard E a hO, E.equations.coverage,
    native_window_innovation E]
    with ω hc hf ho hg hcover hwin i D rem K p s e hp hν hw hen C
  have hstart : 0 ≤ s := by linarith [C.starts]
  have hse : s ≤ e := by linarith [C.duration, D.h_positive]
  have hstop := phaseStop_bounds (nativeClock E a e ω false) hse
  obtain ⟨k, hk32⟩ := hcover 32
  refine ⟨hν, hw, C.starts, C.finishes, C.duration, C.pause_room, C.carried_action,
    C.input_positive, hen, C.initial, ?_, C.activity_noise, fun t _ ↦ ho i t, ?_, ?_⟩
  · intro t ht
    have ht0 : 0 ≤ t := hstart.trans ht.1
    have htcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
    have ht32 : t.toNNReal ≤ 32 := by
      have h : t ≤ 32 := ht.2.le.trans (hstop.2.trans (by exact_mod_cast C.finishes))
      exact_mod_cast (show (t.toNNReal : ℝ) ≤ (32 : ℝ) by rw [htcoe]; exact h)
    have henc : C.creditEnd ≤ t.toNNReal := by
      exact_mod_cast (show (C.creditEnd : ℝ) ≤ (t.toNNReal : ℝ) by
        rw [htcoe]; exact C.encoding_before.trans ht.1)
    let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) :=
      .inr (.inr (.inl (i, C.valueCoordinate, C.valueLabel)))
    let rate := (E.observed.member a).drift.η C.valueCoordinate * C.presence * C.growth *
      C.calibration
    let h := (C.creditEnd : ℝ) - C.creditStart
    have hrate : 0 < rate := by
      have hη : 0 < (E.observed.member a).drift.η C.valueCoordinate :=
        (E.admitted a).learning_positive C.valueCoordinate
      exact mul_pos (mul_pos (mul_pos hη C.presence_positive) C.growth_positive)
        C.calibration_positive
    have hh : 0 ≤ h := sub_nonneg.mpr (by exact_mod_cast C.credit_order)
    have hnoise : |innovation E k a c ω t.toNNReal - innovation E k a c ω C.creditStart| ≤ C.bv := by
      rw [hwin k a c t.toNNReal (ht32.trans hk32), hwin k a c C.creditStart
        ((C.credit_order.trans (henc.trans ht32)).trans hk32)]
      exact C.value_noise t ht
    have hlater : |∫ u in (C.creditEnd : ℝ)..(t.toNNReal : ℝ), writer E a ω u.toNNReal c| ≤ C.Bv := by
      rw [htcoe]; exact C.later t ht
    have hv := hc k a 32 hk32 i C.valueCoordinate C.valueLabel hk C.creditStart C.creditEnd
      t.toNNReal C.credit_order henc ht32 rate p C.v₀ C.ev C.rv C.Bv C.bv C.value_initial
      C.credit hlater hnoise
    have hsign : 0 ≤ C.v₀ + rate * h * p := by
      have hA : 0 ≤ rate * h := mul_nonneg hrate.le hh
      have hs0 := C.value_sign
      nlinarith
    have hmode := hf a e i t.toNNReal (C.focus t ht)
    have hdrive : (E.observed.member a).drift.drive (E.observed.input t.toNNReal ω a i)
        (E.observed.rawMode t.toNNReal ω a i) (mindValue (E.observed.path a t.toNNReal ω) i) =
          C.d₀ + C.d₁ * |mindValue (E.observed.path a t.toNNReal ω) i C.valueCoordinate C.valueLabel| := by
      rw [hmode]
      exact C.attended_drive t ht
    have hnum := native_affine_numerator E a i ω t.toNNReal C.valueCoordinate C.valueLabel
      C.d₀ C.d₁ (C.transform t ht) hdrive
    have hK : K * p = C.d₁ * (rate * h) * p := congrArg (· * p) C.scale
    have hin : 0 ≤ rem + C.d₁ * (rate * h) * p := by
      have h0 := C.input_positive.le
      rw [hK] at h0
      exact h0
    have hcd := credit_magnitude_error (B := rem) C.slope_positive.le hv hsign
      (C.remainder t ht) hin
    have hown : |nativeNumerator E a ω t i - (rem + K * p)| ≤
        C.d₁ * (C.ev + ((C.creditEnd : ℝ) - C.creditStart) * C.rv + C.Bv + C.bv) +
          C.remainderError := by
      have hnum' : nativeNumerator E a ω t i = nativeNumerator E a ω (t.toNNReal : ℝ) i := by
        rw [htcoe]
      rw [hnum', hnum, hK]
      exact hcd
    have hrange := native_range_target E a i ω t
      (rem + K * p - (C.d₁ * (C.ev + ((C.creditEnd : ℝ) - C.creditStart) * C.rv + C.Bv + C.bv) +
        C.remainderError))
      (rem + K * p + (C.d₁ * (C.ev + ((C.creditEnd : ℝ) - C.creditStart) * C.rv + C.Bv + C.bv) +
        C.remainderError))
      (C.otherLower t) (C.otherUpper t)
      ⟨by linarith [(abs_le.mp hown).1], by linarith [(abs_le.mp hown).2]⟩ (C.others t ht)
    have htr := C.target_range t ht
    rw [abs_le]
    constructor
    · linarith [htr.1, hrange.1]
    · linarith [htr.2, hrange.2]
  · intro t ht j hji
    exact hg j t (C.rivals t ht j hji)
  · intro k' t ht he hn
    exact hg i t (fun _ ↦ C.outside k' t ht he hn)

end
end MindFormal.A923ListPreparation
