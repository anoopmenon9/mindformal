import MindFormal.Run.A705SupportChoices.Enclosure
import MindFormal.Run.GroupsWorld.NativeMargins
import MindFormal.Tools.A617Choice.Held

set_option linter.style.header false

/-! 16.24 DW4.6--DW4.8 on the actual native V race. The local read is the
instance's own output read, within a separately proved routing discrepancy of
the affine read `x + ℓ(v)` (zero when it is exactly affine). Comparison banks
are fixed; every value coordinate of the actual bank is paid. The race uses the
actual carried release, never a reset clock, and every native output. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair A617Choice
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- The signed linear bank read `ℓ(v) = Σ_{b,τ} γ_{bτ} v^b(τ)`. -/
def bankRead (γ : Fin (n a) → V a → ℝ) (v : Fin (n a) → V a → ℝ) : ℝ :=
  ∑ b, ∑ τ, γ b τ * v b τ

/-- DW4.6's local-read data: fixed comparison banks, the coefficients `γ`, and a
separately proved routing discrepancy between the instance's output read and
`x + ℓ(v)` (zero for an exactly affine read). -/
structure Scores {D : Box E a H} (S : Supports D) where
  γ : Fin (n a) → V a → ℝ
  routing : ℝ
  affine : ∀ z : NativeReadState (n a) (V a),
    |(E.observed.member a).reads.output z - (z.val.1 + bankRead γ z.val.2)| ≤ routing
  vbar : Fin (N a) → Fin (n a) → V a → ℝ

namespace Scores
variable {D : Box E a H} {S : Supports D} (P : Scores S)

/-- DW4.6's requirement `𝔟_i = ω - ℓ(v̄_i)`. -/
def need (i : Fin (N a)) : ℝ := (E.observed.member a).reads.actionBar - bankRead P.γ (P.vbar i)

/-- DW4.6's zero-start score allowance `E_i` (plus the routing discrepancy). -/
def error (ω : Ω) (i : Fin (N a)) : ℝ :=
  |mindActivity (E.observed.path a 0 ω) i| + S.targetError i + 2 * D.allowance (.inr (.inl i)) +
    (∑ b, ∑ τ, |P.γ b τ| * (|mindValue (E.observed.path a 0 ω) i b τ - P.vbar i b τ| +
      H * D.Fv b τ + D.allowance (.inr (.inr (.inl (i, b, τ)))))) + P.routing

/-- The comparison score `Ō_i(t) = x̄_i(t) + ℓ(v̄_i)` from a zero start. -/
def reference (i : Fin (N a)) (t : ℝ) : ℝ :=
  held (E.observed.member a).activity.ν (S.targetBar i) t + bankRead P.γ (P.vbar i)

theorem nativeScore_eq (ω : Ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    E.observed.nativeScore H ω a false t i = (E.observed.member a).reads.output
      ⟨(max (mindActivity (E.observed.path a t.toNNReal ω) i) 0,
        mindValue (E.observed.path a t.toNNReal ω) i), le_max_right _ _⟩ := by
  unfold ObservedContinuation.nativeScore
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  rfl

theorem nativeGuard_eq (ω : Ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    E.observed.nativeGuard H ω a false t i =
      if (E.observed.member a).reads.outputs i = true then
        E.observed.nativeScore H ω a false t i - (E.observed.member a).reads.actionBar
      else -1 := by
  rw [nativeScore_eq ω ht]
  unfold ObservedContinuation.nativeGuard
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ ht]
  rfl

omit P in
theorem targetError_nonneg {ω : Ω} (h : D.Closed ω) (i : Fin (N a)) : 0 ≤ S.targetError i := by
  have hd (j : Fin (N a)) : 0 ≤ S.d j := (abs_nonneg _).trans (S.support 0 D.zero_box _ 0
    (E.observed.input_nonnegative 0 ω a) (D.input ω h.stream.1 0 zero_le) (fun _ ↦ by simp) j)
  unfold Supports.targetError comparisonTargetError
  apply div_nonneg _ (S.lowerPool_pos).le
  have hp : 0 ≤ S.zbar i / pool (E.observed.member a).activity.σ S.zbar :=
    div_nonneg (S.zbar_nonneg i) (pool_pos _ _ (E.observed.member a).activity.σ_pos
      S.zbar_nonneg).le
  exact add_nonneg (hd i) (mul_nonneg hp (Finset.sum_nonneg fun j _ ↦ hd j))

/-- DW4.6: the actual local score against its zero-start comparison, paying the
activity enclosure, every value-bank coordinate and the routing discrepancy. -/
theorem score_close {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    |E.observed.nativeScore H ω a false t i - P.reference i t| ≤ P.error ω i := by
  have htH := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have hx0 : 0 ≤ mindActivity (E.observed.path a t.toNNReal ω) i := ((h.box _ htH).1 i).1
  have hz : (⟨(max (mindActivity (E.observed.path a t.toNNReal ω) i) 0,
      mindValue (E.observed.path a t.toNNReal ω) i), le_max_right _ _⟩ :
        NativeReadState (n a) (V a)) = ⟨(mindActivity (E.observed.path a t.toNNReal ω) i,
      mindValue (E.observed.path a t.toNNReal ω) i), hx0⟩ :=
    Subtype.ext (by simp only [max_eq_left hx0])
  rw [nativeScore_eq ω ht, hz]
  have haff := P.affine ⟨(mindActivity (E.observed.path a t.toNNReal ω) i,
    mindValue (E.observed.path a t.toNNReal ω) i), hx0⟩
  simp only at haff
  -- activity part
  have hact := S.activity_close h 0 ht i
  have hcmp : S.comparison 0 i t = held (E.observed.member a).activity.ν (S.targetBar i) t := by
    unfold Supports.comparison held; ring
  rw [hcmp] at hact
  have hν := (E.observed.member a).activity.ν_pos
  have he0 : 0 ≤ Real.exp (-(E.observed.member a).activity.ν * t) := (Real.exp_pos _).le
  have he1 : Real.exp (-(E.observed.member a).activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hdT := targetError_nonneg (S := S) h i
  have hA : S.activityError 0 ω i t ≤ |mindActivity (E.observed.path a 0 ω) i| +
      S.targetError i + 2 * D.allowance (.inr (.inl i)) := by
    unfold Supports.activityError
    rw [sub_zero]
    nlinarith [abs_nonneg (mindActivity (E.observed.path a 0 ω) i)]
  -- value part
  have hFv : ∀ b τ, 0 ≤ D.Fv b τ := (D.stream_nonneg h.stream i).2
  have hval : |bankRead P.γ (mindValue (E.observed.path a t.toNNReal ω) i) -
      bankRead P.γ (P.vbar i)| ≤ ∑ b, ∑ τ, |P.γ b τ| *
        (|mindValue (E.observed.path a 0 ω) i b τ - P.vbar i b τ| +
          H * D.Fv b τ + D.allowance (.inr (.inr (.inl (i, b, τ))))) := by
    unfold bankRead
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hv := h.value i b τ t.toNNReal htH
    rw [Real.coe_toNNReal _ ht.1] at hv
    have hm := mul_le_mul_of_nonneg_right ht.2 (hFv b τ)
    have htri := abs_sub_le (mindValue (E.observed.path a t.toNNReal ω) i b τ)
      (mindValue (E.observed.path a 0 ω) i b τ) (P.vbar i b τ)
    linarith
  unfold error reference
  have htri : |(E.observed.member a).reads.output
      ⟨(mindActivity (E.observed.path a t.toNNReal ω) i,
        mindValue (E.observed.path a t.toNNReal ω) i), hx0⟩ -
      (held (E.observed.member a).activity.ν (S.targetBar i) t + bankRead P.γ (P.vbar i))| ≤
      |(E.observed.member a).reads.output
        ⟨(mindActivity (E.observed.path a t.toNNReal ω) i,
          mindValue (E.observed.path a t.toNNReal ω) i), hx0⟩ -
        (mindActivity (E.observed.path a t.toNNReal ω) i +
          bankRead P.γ (mindValue (E.observed.path a t.toNNReal ω) i))| +
      |mindActivity (E.observed.path a t.toNNReal ω) i -
        held (E.observed.member a).activity.ν (S.targetBar i) t| +
      |bankRead P.γ (mindValue (E.observed.path a t.toNNReal ω) i) - bankRead P.γ (P.vbar i)| := by
    have := abs_add_three
      ((E.observed.member a).reads.output ⟨(mindActivity (E.observed.path a t.toNNReal ω) i,
        mindValue (E.observed.path a t.toNNReal ω) i), hx0⟩ -
        (mindActivity (E.observed.path a t.toNNReal ω) i +
          bankRead P.γ (mindValue (E.observed.path a t.toNNReal ω) i)))
      (mindActivity (E.observed.path a t.toNNReal ω) i -
        held (E.observed.member a).activity.ν (S.targetBar i) t)
      (bankRead P.γ (mindValue (E.observed.path a t.toNNReal ω) i) - bankRead P.γ (P.vbar i))
    convert this using 2; ring
  linarith

/-- The guard version: `|guard_i - (held(T̄_i, t) - 𝔟_i)| ≤ E_i` for outputs. -/
theorem guard_close {ω : Ω} (h : D.Closed ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a))
    (hi : (E.observed.member a).reads.outputs i = true) :
    |E.observed.nativeGuard H ω a false t i -
      (held (E.observed.member a).activity.ν (S.targetBar i) t - P.need i)| ≤ P.error ω i := by
  rw [nativeGuard_eq ω ht]
  simp only [hi, ↓reduceIte]
  have hs := P.score_close h ht i
  unfold reference at hs
  unfold need
  convert hs using 2; ring

theorem error_nonneg {ω : Ω} (h : D.Closed ω) (i : Fin (N a)) : 0 ≤ P.error ω i :=
  (abs_nonneg _).trans (P.score_close h ⟨le_rfl, H.coe_nonneg⟩ i)

theorem guard_nonoutput (ω : Ω) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (j : Fin (N a))
    (hj : (E.observed.member a).reads.outputs j = false) :
    E.observed.nativeGuard H ω a false t j < 0 := by
  rw [nativeGuard_eq ω ht]
  simp only [hj, Bool.false_eq_true, ↓reduceIte]
  norm_num

/-- A rival output is either in the comparison with a product test (a zero
target is automatic), never reaches its lowered requirement by `H`, or is
excluded by a separately paid below-threshold certificate on the actual path. -/
def Rival (ω : Ω) (Err : ℝ) (w j : Fin (N a)) : Prop :=
  (0 < S.targetBar j → (P.need w + Err) * S.targetBar j < (P.need j - Err) * S.targetBar w) ∨
    held (E.observed.member a).activity.ν (S.targetBar j) H < P.need j - Err ∨
    ∀ t ∈ Icc 0 (H : ℝ), E.observed.nativeGuard H ω a false t j < 0

/-- DW4.7: with a common eligible start at zero (the actual carried release),
the raised own deadline and raised-own/lowered-rival products put the intended
winner first by `H` in the actual native V race. -/
theorem winner {ω : Ω} (h : D.Closed ω) {Err : ℝ}
    (hErr : ∀ i, (E.observed.member a).reads.outputs i = true → P.error ω i ≤ Err)
    (k : ℕ) (w : Fin (N a)) (hw : (E.observed.member a).reads.outputs w = true)
    (released : E.observed.nativeRelease H ω a false k = 0)
    (need_pos : ∀ j, (E.observed.member a).reads.outputs j = true → Err < P.need j)
    (deadline : P.need w + Err < held (E.observed.member a).activity.ν (S.targetBar w) H)
    (rivals : ∀ j, j ≠ w → (E.observed.member a).reads.outputs j = true → P.Rival ω Err w j) :
    ∃ t ∈ Icc 0 (H : ℝ), (E.observed.records H ω a false).val.val k = (t, Sum.inl w) := by
  have hν := (E.observed.member a).activity.ν_pos
  have hE0 : 0 ≤ Err := (P.error_nonneg h w).trans (hErr w hw)
  have hb : 0 < P.need w + Err := by linarith [need_pos w hw]
  have hT := fun j ↦ S.zbar_nonneg j
  have htarget : ∀ j, 0 ≤ S.targetBar j := fun j ↦ le_max_right _ _
  have hi : 0 < S.targetBar w := by
    by_contra hn
    have hz : S.targetBar w = 0 := le_antisymm (le_of_not_gt hn) (htarget w)
    rw [hz] at deadline
    simp only [held, zero_mul] at deadline
    linarith
  obtain ⟨u, hu, hit⟩ := held_crossing H.coe_nonneg hb deadline
  have huH : u ∈ Icc 0 (H : ℝ) := ⟨hu.1.le, hu.2.le⟩
  have quiet : ∀ t ∈ Icc 0 u, ∀ j, j ≠ w → E.observed.nativeGuard H ω a false t j < 0 := by
    intro t ht j hj
    have htH : t ∈ Icc 0 (H : ℝ) := ⟨ht.1, ht.2.trans hu.2.le⟩
    cases ho : (E.observed.member a).reads.outputs j with
    | false => exact guard_nonoutput (E := E) ω htH j ho
    | true =>
      have hg := (abs_le.mp (P.guard_close h htH j ho)).2
      have he := hErr j ho
      have hmono := held_monotone hν.le (htarget j) ht.2
      rcases rivals j hj ho with hp | hH | hx
      · have hju : held (E.observed.member a).activity.ν (S.targetBar j) u < P.need j - Err := by
          by_cases hpos : 0 < S.targetBar j
          · exact held_pair hi hit (hp hpos)
          · have hz : S.targetBar j = 0 := le_antisymm (le_of_not_gt hpos) (htarget j)
            simp only [hz, held, zero_mul]
            linarith [need_pos j ho]
        linarith
      · have hm2 := held_monotone hν.le (htarget j) hu.2.le
        linarith
      · exact hx t htH
  obtain ⟨t, ht, he⟩ := ObservedContinuation.RaceMargin.native_mark
    (r := E.observed) (H := H) (ω := ω) (a := a) (c := false) (k := k) (w := w) (L := 0) (U := u)
    ⟨by rw [released]; exact hu.1.le, hu.2.le,
      fun t ht htl ↦ False.elim (by rw [released] at ht; linarith),
      by
        have hg := (abs_le.mp (P.guard_close h huH w hw)).1
        rw [hit] at hg
        linarith [hErr w hw],
      fun t ht j hj hq ↦ False.elim ((not_lt_of_ge hq) (quiet t ht j hj))⟩
  exact ⟨t, ⟨ht.1, ht.2.trans hu.2.le⟩, he⟩

/-- DW4.6/DW4.7's comparison hit time for requirement `b`:
`ν⁻¹ log(T̄/(T̄-b))` for `0 < b < T̄`, and infinity otherwise. -/
def hitTime (ν T b : ℝ) : WithTop ℝ :=
  if 0 < b ∧ b < T then ((Real.log (T / (T - b)) / ν : ℝ) : WithTop ℝ) else ⊤

omit P in
theorem le_held_iff {ν T b t : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (hb : 0 < b) :
    b ≤ held ν T t ↔ hitTime ν T b ≤ (t : WithTop ℝ) := by
  unfold hitTime held
  by_cases hbT : b < T
  · have hc : 0 < b ∧ b < T := ⟨hb, hbT⟩
    simp only [hc, and_self, ↓reduceIte, WithTop.coe_le_coe]
    have hTp : 0 < T := hb.trans hbT
    have hq : 0 < (T - b) / T := div_pos (by linarith) hTp
    have hlog : Real.log (T / (T - b)) = -Real.log ((T - b) / T) := by
      rw [← Real.log_inv, inv_div]
    rw [div_le_iff₀ hν, hlog]
    constructor
    · intro hh
      have h1 : Real.exp (-ν * t) ≤ (T - b) / T := by
        rw [le_div_iff₀ hTp]; nlinarith
      have h2 := (Real.le_log_iff_exp_le hq).mpr h1
      linarith
    · intro hh
      have h2 : -ν * t ≤ Real.log ((T - b) / T) := by linarith
      have h1 := (Real.le_log_iff_exp_le hq).mp h2
      rw [le_div_iff₀ hTp] at h1
      nlinarith
  · have hc : ¬(0 < b ∧ b < T) := fun hh ↦ hbT hh.2
    simp only [hc, ↓reduceIte, top_le_iff, WithTop.coe_ne_top, iff_false, not_le]
    have hep : 0 < Real.exp (-ν * t) := Real.exp_pos _
    rcases hT.lt_or_eq with hTp | hTz
    · nlinarith
    · rw [← hTz]; simpa using hb

/-- DW4.8: actual eligibility in `[t₀⁻, t₀⁺]`; the winner's raised envelope
`max(t₀⁺, ĥ_w⁺)` lies by `H` and strictly before every rival's lowered envelope
`max(t₀⁻, ĥ_j⁻)` (or the rival is excluded). The native clock is not reset. -/
theorem window_winner {ω : Ω} (h : D.Closed ω) {Err : ℝ}
    (hErr : ∀ i, (E.observed.member a).reads.outputs i = true → P.error ω i ≤ Err)
    (k : ℕ) (w : Fin (N a)) (hw : (E.observed.member a).reads.outputs w = true) {t0m t0p : ℝ}
    (hrel : E.observed.nativeRelease H ω a false k ∈ Icc t0m t0p)
    (need_pos : ∀ j, (E.observed.member a).reads.outputs j = true → Err < P.need j)
    (deadline : max (t0p : WithTop ℝ)
      (hitTime (E.observed.member a).activity.ν (S.targetBar w) (P.need w + Err)) ≤ (H : ℝ))
    (rivals : ∀ j, j ≠ w → (E.observed.member a).reads.outputs j = true →
      max (t0p : WithTop ℝ)
          (hitTime (E.observed.member a).activity.ν (S.targetBar w) (P.need w + Err)) <
        max (t0m : WithTop ℝ)
          (hitTime (E.observed.member a).activity.ν (S.targetBar j) (P.need j - Err)) ∨
      ∀ t ∈ Icc 0 (H : ℝ), E.observed.nativeGuard H ω a false t j < 0) :
    ∃ t : ℝ, (t : WithTop ℝ) ≤ max (t0p : WithTop ℝ)
        (hitTime (E.observed.member a).activity.ν (S.targetBar w) (P.need w + Err)) ∧
      E.observed.nativeRelease H ω a false k ≤ t ∧
      (E.observed.records H ω a false).val.val k = (t, Sum.inl w) := by
  have hν := (E.observed.member a).activity.ν_pos
  have htarget : ∀ j, 0 ≤ S.targetBar j := fun j ↦ le_max_right _ _
  have hE0 : 0 ≤ Err := (P.error_nonneg h w).trans (hErr w hw)
  set tp := max (t0p : WithTop ℝ)
    (hitTime (E.observed.member a).activity.ν (S.targetBar w) (P.need w + Err)) with htp
  have hfin : tp ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top deadline
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hfin
  rw [← hu] at deadline
  have huH : u ≤ H := WithTop.coe_le_coe.mp deadline
  have hr0 : 0 ≤ E.observed.nativeRelease H ω a false k :=
    (E.observed.release a ω false).coe_nonneg.trans (le_max_right _ _)
  have hpu : t0p ≤ u := WithTop.coe_le_coe.mp (hu ▸ le_max_left _ _)
  have hru : E.observed.nativeRelease H ω a false k ≤ u := hrel.2.trans hpu
  have hu0 : 0 ≤ u := hr0.trans hru
  have hwhit : P.need w + Err ≤ held (E.observed.member a).activity.ν (S.targetBar w) u :=
    (le_held_iff hν (htarget w) (by linarith [need_pos w hw])).mpr (hu ▸ le_max_right _ _)
  obtain ⟨t, ht, he⟩ := ObservedContinuation.RaceMargin.native_mark
    (r := E.observed) (H := H) (ω := ω) (a := a) (c := false) (k := k) (w := w)
    (L := E.observed.nativeRelease H ω a false k) (U := u)
    ⟨hru, huH, fun t ht htl ↦ False.elim (not_lt_of_ge ht htl),
      by
        have hg := (abs_le.mp (P.guard_close h ⟨hu0, huH⟩ w hw)).1
        linarith [hErr w hw],
      fun t ht j hj hq ↦ by
        exfalso
        have htH : t ∈ Icc 0 (H : ℝ) := ⟨hr0.trans ht.1, ht.2.trans huH⟩
        cases ho : (E.observed.member a).reads.outputs j with
        | false => exact (not_lt_of_ge hq) (guard_nonoutput (E := E) ω htH j ho)
        | true =>
          rcases rivals j hj ho with hlt | hx
          · have hg := (abs_le.mp (P.guard_close h htH j ho)).2
            have hjhit : P.need j - Err ≤
                held (E.observed.member a).activity.ν (S.targetBar j) t := by
              linarith [hErr j ho]
            have hh := (le_held_iff hν (htarget j) (by linarith [need_pos j ho])).mp hjhit
            have hm : max (t0m : WithTop ℝ)
                (hitTime (E.observed.member a).activity.ν (S.targetBar j) (P.need j - Err)) ≤
                (t : WithTop ℝ) :=
              max_le (WithTop.coe_le_coe.mpr (hrel.1.trans ht.1)) hh
            rw [← hu] at hlt
            exact absurd (lt_of_lt_of_le hlt hm) (not_lt.mpr (WithTop.coe_le_coe.mpr ht.2))
          · exact (not_lt_of_ge hq) (hx t htH)⟩
  exact ⟨t, hu ▸ WithTop.coe_le_coe.mpr ht.2, ht.1, he⟩

/-- DW4.8, already qualified at release: the specified current-score bar and the
all-rival `2E` margins through the eligibility window make V choose `w` at the
actual release. -/
theorem release_winner {ω : Ω} (h : D.Closed ω) {Err : ℝ}
    (hErr : ∀ i, (E.observed.member a).reads.outputs i = true → P.error ω i ≤ Err)
    (k : ℕ) (w : Fin (N a)) (hw : (E.observed.member a).reads.outputs w = true) {t0m t0p : ℝ}
    (hrel : E.observed.nativeRelease H ω a false k ∈ Icc t0m t0p) (hH : t0p ≤ H)
    (bar : ∀ t ∈ Icc t0m t0p, (E.observed.member a).reads.actionBar + Err ≤ P.reference w t)
    (gap : ∀ t ∈ Icc t0m t0p, ∀ j, j ≠ w → (E.observed.member a).reads.outputs j = true →
      2 * Err < P.reference w t - P.reference j t) :
    (E.observed.records H ω a false).val.val k =
      (E.observed.nativeRelease H ω a false k, Sum.inl w) := by
  set r := E.observed.nativeRelease H ω a false k with hr
  have hr0 : 0 ≤ r := (E.observed.release a ω false).coe_nonneg.trans (le_max_right _ _)
  have hrH : r ∈ Icc 0 (H : ℝ) := ⟨hr0, hrel.2.trans hH⟩
  have hsw := abs_le.mp (P.score_close h hrH w)
  obtain ⟨t, ht, he⟩ := ObservedContinuation.RaceMargin.native_mark
    (r := E.observed) (H := H) (ω := ω) (a := a) (c := false) (k := k) (w := w) (L := r) (U := r)
    ⟨le_rfl, hrH.2, fun t ht htl ↦ False.elim (not_lt_of_ge ht htl),
      by
        rw [nativeGuard_eq ω hrH]
        simp only [hw, ↓reduceIte]
        linarith [bar r hrel, hErr w hw],
      fun t ht j hj hq ↦ by
        have htr : t = r := le_antisymm ht.2 ht.1
        rw [htr] at hq ⊢
        cases ho : (E.observed.member a).reads.outputs j with
        | false => exact False.elim ((not_lt_of_ge hq) (guard_nonoutput (E := E) ω hrH j ho))
        | true =>
          have hsj := abs_le.mp (P.score_close h hrH j)
          refine ⟨?_, ?_⟩
          · rw [nativeGuard_eq ω hrH]
            simp only [hw, ↓reduceIte]
            linarith [bar r hrel, hErr w hw]
          · linarith [gap r hrel j hj ho, hErr w hw, hErr j ho]⟩
  have htr : t = r := le_antisymm ht.2 ht.1
  rw [← htr]
  exact he

/-- The two directions DW4.8's envelopes rest on: an actual output hit forces a
lowered reference hit after the actual release, and a raised reference hit after
the actual release forces an actual hit by then. Exact ties are settled only by
V's actual priority rule. -/
theorem hit_directions {ω : Ω} (h : D.Closed ω) {Err : ℝ}
    (hErr : ∀ i, (E.observed.member a).reads.outputs i = true → P.error ω i ≤ Err) (k : ℕ) :
    (∀ t j, (E.observed.nativeSearch H ω a false k).event = some (t, j) →
      (E.observed.member a).reads.outputs j = true ∧
      E.observed.nativeRelease H ω a false k ≤ t ∧
      P.need j - Err ≤ held (E.observed.member a).activity.ν (S.targetBar j) t) ∧
    (∀ w t, (E.observed.member a).reads.outputs w = true → t ∈ Icc 0 (H : ℝ) →
      E.observed.nativeRelease H ω a false k ≤ t →
      P.need w + Err ≤ held (E.observed.member a).activity.ν (S.targetBar w) t →
      ∃ s j, s ≤ t ∧ (E.observed.records H ω a false).val.val k = (s, Sum.inl j)) ∧
    (∀ t j, (E.observed.nativeSearch H ω a false k).event = some (t, j) →
      ∀ i, 0 ≤ E.observed.nativeGuard H ω a false t i →
        E.observed.nativeScore H ω a false t i = E.observed.nativeScore H ω a false t j →
          j ≤ i) := by
  refine ⟨fun t j he ↦ ?_, fun w t hw ht hrt hhit ↦ ?_, fun t j he i hi hs ↦
    (E.observed.nativeSearch H ω a false k).priority t j he i hi hs⟩
  · obtain ⟨hrt, htH, hq⟩ := (E.observed.nativeSearch H ω a false k).attained t j he
    have hr0 : 0 ≤ E.observed.nativeRelease H ω a false k :=
      (E.observed.release a ω false).coe_nonneg.trans (le_max_right _ _)
    have htI : t ∈ Icc 0 (H : ℝ) := ⟨hr0.trans hrt, htH⟩
    have ho : (E.observed.member a).reads.outputs j = true := by
      cases hh : (E.observed.member a).reads.outputs j with
      | false => exact False.elim ((not_lt_of_ge hq) (guard_nonoutput (E := E) ω htI j hh))
      | true => rfl
    have hg := (abs_le.mp (P.guard_close h htI j ho)).2
    exact ⟨ho, hrt, by linarith [hErr j ho]⟩
  · have hq : 0 ≤ E.observed.nativeGuard H ω a false t w := by
      have hg := (abs_le.mp (P.guard_close h ht w hw)).1
      linarith [hErr w hw]
    cases he : (E.observed.nativeSearch H ω a false k).event with
    | none => exact False.elim ((not_lt_of_ge hq)
        ((E.observed.nativeSearch H ω a false k).deferred he t ⟨hrt, ht.2⟩ w))
    | some p =>
      refine ⟨p.1, p.2, ?_, ?_⟩
      · by_contra hn
        exact (not_lt_of_ge hq) ((E.observed.nativeSearch H ω a false k).earliest p.1 p.2 he t hrt
          (lt_of_not_ge hn) w)
      · rw [E.observed.native_record_slot, he]

end Scores
end
end MindFormal.A705SupportChoices
