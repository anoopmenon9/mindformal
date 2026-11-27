import MindFormal.Run.GivenHistoryRecords.Native
import MindFormal.Run.GivenHistoryRecords.ReferenceMath
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Complete restoration and cue-reserve companion proofs at unrestricted
original-source admission. All hypotheses are the named reference branches. -/
namespace MindFormal.GivenHistoryRecords
noncomputable section
open Set MeasureTheory Filter ReferenceMath
open scoped NNReal Topology
variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ]

theorem reference_11_12_clause_3 (I : EquationInstance N n T Λ J) {H : ℝ≥0}
    (R : LearningReference I.drift H) (i : Fin N)
    {need t t0 : ℝ} (hn : 0 < need) :
    let ϑ := I.drift.activity.g + need
    let D := ϑ * referenceRest R i t0 - (1 - ϑ) * referenceUseful R i t0
    let U := (1 - ϑ) * (referenceUseful R i t - referenceUseful R i t0)
    let L := ϑ * (referenceRest R i t0 - referenceRest R i t)
    (need < R.target i t ↔ 0 < (1 - ϑ) * referenceUseful R i t - ϑ * referenceRest R i t) ∧
    (need < R.target i t ↔ D < U + L) ∧
    (breakRoute U L D = .load ↔ D < U + L ∧ D < L ∧ U ≤ D) ∧
    (breakRoute U L D = .support ↔ D < U + L ∧ D < U ∧ L ≤ D) ∧
    (breakRoute U L D = .both ↔ D < U + L ∧ ((U ≤ D ∧ L ≤ D) ∨ (D < U ∧ D < L))) ∧
    (breakRoute U L D = .none ↔ U + L ≤ D) := by
  intro ϑ D U L
  have key : need < R.target i t ↔ 0 < (1 - ϑ) * referenceUseful R i t - ϑ * referenceRest R i t := by
    rw [referenceTarget_share R i t]
    exact signed_reserve_target (referenceUseful_nonneg R i t) (referenceRest_pos R i t) hn
  have hid : (1 - ϑ) * referenceUseful R i t - ϑ * referenceRest R i t = U + L - D := by
    simp only [U, L, D]
    ring
  refine ⟨key, ?_, break_four_way U L D⟩
  rw [key, hid, sub_pos]

theorem reference_11_12_clause_4_load (I : EquationInstance N n T Λ J)
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need J0 Hinf Hexc χ Hb : ℝ} (hn : 0 < need)
    (hexc : 0 < Hexc) (hχ : 0 < χ)
    (profile : ∀ s ∈ Icc 0 Hb, referenceUseful R i s = J0 ∧ referenceRest R i s = Hinf + Hexc * Real.exp (-χ * s)) :
    let ϑ := I.drift.activity.g + need
    let A := (1 - ϑ) * J0 / ϑ - Hinf
    (0 < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (Hexc / A) / χ < t)) ∧
    (A ≤ 0 → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) := by
  intro ϑ A
  have hg := I.drift.activity.g_pos
  have hϑ : 0 < ϑ := by positivity
  have key (t : ℝ) (ht : t ∈ Icc 0 Hb) : need < R.target i t ↔ Hexc * Real.exp (-χ * t) < A := by
    rw [referenceTarget_share R i t, signed_reserve_target (referenceUseful_nonneg R i t) (referenceRest_pos R i t) hn,
      (profile t ht).1, (profile t ht).2]
    change 0 < (1 - ϑ) * J0 - ϑ * (Hinf + Hexc * Real.exp (-χ * t)) ↔ _
    have hdiv : A = ((1 - ϑ) * J0 - ϑ * Hinf) / ϑ := by
      simp only [A]
      field_simp
    rw [hdiv, lt_div_iff₀ hϑ]
    constructor <;> intro h <;> nlinarith
  refine ⟨fun hA t ht ↦ (key t ht).trans (fading_load_clock hexc hA hχ), fun hA t ht ↦ ?_⟩
  rw [← not_lt, key t ht]
  exact not_lt.mpr (hA.trans (mul_nonneg hexc.le (Real.exp_pos _).le))

theorem reference_11_12_clause_4 (I : EquationInstance N n T Λ J) {H : ℝ≥0}
    (R : LearningReference I.drift H) (i : Fin N)
    {need Hb γUlo γUhi γLlo γLhi : ℝ} (hn : 0 < need) (dJ dH : ℝ → ℝ)
    (hJ : ∀ s ∈ Icc 0 Hb, HasDerivAt (referenceUseful R i) (dJ s) s)
    (hH : ∀ s ∈ Icc 0 Hb, HasDerivAt (referenceRest R i) (dH s) s)
    (rates : ∀ s ∈ Icc 0 Hb,
      γUlo ≤ (1 - (I.drift.activity.g + need)) * dJ s ∧
      (1 - (I.drift.activity.g + need)) * dJ s ≤ γUhi ∧
      γLlo ≤ -(I.drift.activity.g + need) * dH s ∧
      -(I.drift.activity.g + need) * dH s ≤ γLhi) :
    let ϑ := I.drift.activity.g + need
    let D := ϑ * referenceRest R i 0 - (1 - ϑ) * referenceUseful R i 0
    let U := fun t ↦ (1 - ϑ) * (referenceUseful R i t - referenceUseful R i 0)
    let L := fun t ↦ ϑ * (referenceRest R i 0 - referenceRest R i t)
    (∀ t ∈ Icc 0 Hb, γUlo * t ≤ U t ∧ U t ≤ γUhi * t ∧ γLlo * t ≤ L t ∧ L t ≤ γLhi * t) ∧
    (∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ D < U t + L t)) ∧
    (0 ≤ D → 0 < γUhi + γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / (γUhi + γLhi) → R.target i t ≤ need) ∧
    (0 < γUlo + γLlo → ∀ t ∈ Icc 0 Hb, D / (γUlo + γLlo) < t → need < R.target i t) ∧
    (0 ≤ D → 0 < γUhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γUhi → U t ≤ D) ∧
    (0 < γUlo → ∀ t ∈ Icc 0 Hb, D / γUlo < t → D < U t) ∧
    (0 ≤ D → 0 < γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γLhi → L t ≤ D) ∧
    (0 < γLlo → ∀ t ∈ Icc 0 Hb, D / γLlo < t → D < L t) := by
  intro ϑ D U L
  have eU := rate_envelope U (fun s ↦ (1 - ϑ) * dJ s) (by simp [U])
    (fun s hs ↦ ((hJ s hs).sub_const (referenceUseful R i 0)).const_mul (1 - ϑ))
    (fun s hs ↦ ⟨(rates s hs).1, (rates s hs).2.1⟩)
  have eL := rate_envelope L (fun s ↦ -ϑ * dH s) (by simp [L])
    (fun s hs ↦ by
      have h := ((hH s hs).const_sub (referenceRest R i 0)).const_mul ϑ
      convert h using 1
      ring)
    (fun s hs ↦ ⟨(rates s hs).2.2.1, (rates s hs).2.2.2⟩)
  have key (t : ℝ) : need < R.target i t ↔ D < U t + L t := by
    have h := (reference_11_12_clause_3 I R i (t := t) (t0 := 0) hn).2.1
    exact h
  refine ⟨fun t ht ↦ ⟨(eU t ht).1, (eU t ht).2, (eL t ht).1, (eL t ht).2⟩, fun t _ ↦ key t,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hD hs t ht hle
    rw [← not_lt, key]
    have h := (le_div_iff₀ hs).mp hle
    have := (eU t ht).2
    have := (eL t ht).2
    intro hc
    nlinarith
  · intro hs t ht hlt
    rw [key]
    have h := (div_lt_iff₀ hs).mp hlt
    have := (eU t ht).1
    have := (eL t ht).1
    nlinarith
  · intro hD hs t ht hle
    have h := (le_div_iff₀ hs).mp hle
    have := (eU t ht).2
    nlinarith
  · intro hs t ht hlt
    have h := (div_lt_iff₀ hs).mp hlt
    have := (eU t ht).1
    nlinarith
  · intro hD hs t ht hle
    have h := (le_div_iff₀ hs).mp hle
    have := (eL t ht).2
    nlinarith
  · intro hs t ht hlt
    have h := (div_lt_iff₀ hs).mp hlt
    have := (eL t ht).1
    nlinarith

theorem reference_11_12_clause_4_closed (I : EquationInstance N n T Λ J)
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need Jinf Jexc Hinf Hexc χ Hb : ℝ} (hn : 0 < need)
    (hq : I.drift.activity.g + need < 1)
    (hJe : 0 ≤ Jexc) (hHe : 0 ≤ Hexc) (hχ : 0 < χ)
    (profile : ∀ s ∈ Icc 0 Hb, referenceUseful R i s = Jinf - Jexc * Real.exp (-χ * s) ∧
      referenceRest R i s = Hinf + Hexc * Real.exp (-χ * s)) :
    let ϑ := I.drift.activity.g + need
    let D := ϑ * referenceRest R i 0 - (1 - ϑ) * referenceUseful R i 0
    let A := (1 - ϑ) * Jexc + ϑ * Hexc
    0 ≤ D → (D < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (A / (A - D)) / χ < t)) ∧
      (A ≤ D → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need) := by
  intro ϑ D A hD
  have hg := I.drift.activity.g_pos
  have hϑ1 : 0 ≤ 1 - ϑ := by simp only [ϑ]; linarith
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hϑ1 hJe) (mul_nonneg (by positivity) hHe)
  have key (t : ℝ) (ht : t ∈ Icc 0 Hb) :
      need < R.target i t ↔ D < A * (1 - Real.exp (-χ * t)) := by
    have hk := (reference_11_12_clause_3 I R i (t := t) (t0 := 0) hn).2.1
    rw [hk]
    have h0' := profile 0 ⟨le_rfl, ht.1.trans ht.2⟩
    have ht' := profile t ht
    simp only [D, A, ϑ, h0'.1, h0'.2, ht'.1, ht'.2, mul_zero, Real.exp_zero]
    constructor <;> intro h <;> nlinarith
  exact ⟨fun hDA t ht ↦ (key t ht).trans (exponential_gain_clock hD hDA hχ),
    fun hAD t ht ↦ by
      rw [← not_lt, key t ht]
      exact not_lt.mpr (exponential_gain_no_return hA hAD)⟩

/-! ### 11.13: the restoration test and the accumulated reserve -/

omit [Fintype T] in
theorem reference_11_13_clause_6 (I : EquationInstance N n T Λ J)
    {Γ : Type*} (u q : Γ → ℝ → Fin N → ℝ) (state : Γ → ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {need : ℝ} (hn : 0 < need)
    (hq : I.drift.activity.g + need < 1) :
    let d := I.drift
    let ϑ := d.activity.g + need
    let Jv := fun γ s ↦ assembledInputs d (u γ s) (q γ s) (state γ s)
    let rest := fun γ s ↦ d.activity.σ + ∑ j ∈ Finset.univ.erase i, Jv γ s j
    let target := fun γ s ↦ normalizedTarget d.activity.σ d.activity.g (Jv γ s) i
    (∀ γ s, need < target γ s ↔ 0 < (1 - ϑ) * Jv γ s i - ϑ * rest γ s) ∧
    (∀ γ s, 0 < Jv γ s i →
      (need < target γ s ↔ 0 < Real.log ((1 - ϑ) * Jv γ s i / (ϑ * rest γ s)))) ∧
    ((∀ γ s, target γ s ≤ need) ↔ ∀ γ s, (1 - ϑ) * Jv γ s i - ϑ * rest γ s ≤ 0) := by
  intro d ϑ Jv rest target
  have hg := d.activity.g_pos
  have hrest (γ : Γ) (s : ℝ) : 0 < rest γ s :=
    add_pos_of_pos_of_nonneg d.activity.σ_pos (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _)
  have hp (γ : Γ) (s : ℝ) : pool d.activity.σ (Jv γ s) = Jv γ s i + rest γ s := by
    simp only [rest]
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have key (γ : Γ) (s : ℝ) : need < target γ s ↔ 0 < (1 - ϑ) * Jv γ s i - ϑ * rest γ s := by
    simp only [target]
    unfold normalizedTarget
    rw [hp]
    exact signed_reserve_target (d.transform.nonneg _) (hrest γ s) hn
  refine ⟨key, fun γ s hJ ↦ ?_, ?_⟩
  · simp only [target]
    unfold normalizedTarget
    rw [hp]
    exact (reserve_target_sign hJ (hrest γ s) hn (by positivity) hq).symm
  · constructor
    · intro h γ s
      exact not_lt.mp fun hr ↦ (not_lt.mpr (h γ s)) ((key γ s).mpr hr)
    · intro h γ s
      exact not_lt.mp fun ht ↦ (not_lt.mpr (h γ s)) ((key γ s).mp ht)

/-! ### 11.14: the critical count, pullback and recruitment, the support tests -/

theorem reference_11_12_clause_4_events (I : EquationInstance N n T Λ J) (hI : GroupsWorld.HSInstanceAdmission I)
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (hLhi : IntervalIntegrable γLhi volume 0 (e K)) (jUlo jUhi jLlo jLhi : ℕ → ℝ)
    (rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (I.drift.activity.g + need)) *
          deriv (referencePathUseful R (w k) (q k) i) s ∧
      (1 - (I.drift.activity.g + need)) *
          deriv (referencePathUseful R (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(I.drift.activity.g + need) *
          deriv (referencePathRest R (w k) (q k) i) s ∧
      -(I.drift.activity.g + need) *
          deriv (referencePathRest R (w k) (q k) i) s ≤ γLhi s)
    (jumps : ∀ k, 0 < k → k < K →
      jUlo k ≤ (1 - (I.drift.activity.g + need)) *
          (referencePathUseful R (w k) (q k) i (e k) - referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (I.drift.activity.g + need)) *
          (referencePathUseful R (w k) (q k) i (e k) - referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jUhi k ∧
      jLlo k ≤ -(I.drift.activity.g + need) *
          (referencePathRest R (w k) (q k) i (e k) - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(I.drift.activity.g + need) *
          (referencePathRest R (w k) (q k) i (e k) - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jLhi k) :
    let d := I.drift
    let ϑ := d.activity.g + need
    let Tk := fun k t ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k t) (q k) (R.path.IccExtend H.coe_nonneg t)) i
    let J0 := referencePathUseful R (w 0) (q 0) i 0
    let H0 := referencePathRest R (w 0) (q 0) i 0
    let D := ϑ * H0 - (1 - ϑ) * J0
    let U := fun k t ↦ (1 - ϑ) * (referencePathUseful R (w k) (q k) i t - J0)
    let L := fun k t ↦ ϑ * (H0 - referencePathRest R (w k) (q k) i t)
    let Ulo := fun k t ↦ (∫ s in (0:ℝ)..t, γUlo s) + ∑ m ∈ Finset.Ioc 0 k, jUlo m
    let Uhi := fun k t ↦ (∫ s in (0:ℝ)..t, γUhi s) + ∑ m ∈ Finset.Ioc 0 k, jUhi m
    let Llo := fun k t ↦ (∫ s in (0:ℝ)..t, γLlo s) + ∑ m ∈ Finset.Ioc 0 k, jLlo m
    let Lhi := fun k t ↦ (∫ s in (0:ℝ)..t, γLhi s) + ∑ m ∈ Finset.Ioc 0 k, jLhi m
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (Ulo k t ≤ U k t ∧ U k t ≤ Uhi k t) ∧ (Llo k t ≤ L k t ∧ L k t ≤ Lhi k t) ∧
      (need < Tk k t ↔ D < U k t + L k t) ∧
      (Uhi k t + Lhi k t ≤ D → Tk k t ≤ need) ∧ (D < Ulo k t + Llo k t → need < Tk k t) ∧
      (R.input t = w k t ∧ R.mode t = q k → R.target i t = Tk k t) ∧
      (Uhi k t ≤ D → U k t ≤ D) ∧ (D < Ulo k t → D < U k t) ∧
      (Lhi k t ≤ D → L k t ≤ D) ∧ (D < Llo k t → D < L k t) := by
  intro d ϑ Tk J0 H0 D U L Ulo Uhi Llo Lhi
  have hreg := hI.physical_regular
  have hψ : LipschitzOnBalls I.drift.transform.ψ univ :=
    hI.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hmode (k : ℕ) (hk : k < K) : ∀ j, q k j ∈ ({0, 1} : Set ℝ) := by
    obtain ⟨s0, hs0⟩ : (Ioo (e k) (e (k + 1))).Nonempty := nonempty_Ioo.mpr (hlt k)
    have hs0H : s0 ∈ Icc 0 (H : ℝ) := ⟨(hpos k).trans hs0.1.le,
      hs0.2.le.trans ((emono (show k + 1 ≤ K by omega)).trans hK)⟩
    exact (fixed k hk s0 hs0).2 ▸ R.mode_binary s0 hs0H
  have hac (k : ℕ) (hk : k < K) := referencePath_ac R hreg hψ (hw k hk)
    (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (hmode k hk) (hpos k)
    (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
  have hacJ (k : ℕ) (hk : k < K) := (hac k hk).1 i
  have hacH (k : ℕ) (hk : k < K) := (hac k hk).2 i
  have hU := piecewise_accumulate e he0 (fun k ↦ (hlt k).le) U γUlo γUhi hUlo hUhi jUlo jUhi
    (fun k hk ↦ ((hacJ k hk).fun_sub (ac_const J0 _ _)).const_mul (1 - ϑ))
    (fun k hk ↦ by
      filter_upwards [rates k hk] with s hs hsI
      have h := hs hsI
      have hd : deriv (U k) s = (1 - ϑ) * deriv (referencePathUseful R (w k) (q k) i) s := by
        change deriv (fun t ↦ (1 - ϑ) * (referencePathUseful R (w k) (q k) i t - J0)) s = _
        rw [deriv_const_mul_field, deriv_sub_const]
      rw [hd]
      exact ⟨h.1, h.2.1⟩)
    (fun k hk0 hk ↦ by
      have h := jumps k hk0 hk
      change jUlo k ≤ (1 - ϑ) * (referencePathUseful R (w k) (q k) i (e k) - J0) -
          (1 - ϑ) * (referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k) - J0) ∧
        (1 - ϑ) * (referencePathUseful R (w k) (q k) i (e k) - J0) -
          (1 - ϑ) * (referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k) - J0) ≤ jUhi k
      constructor <;> nlinarith [h.1, h.2.1])
  have hL := piecewise_accumulate e he0 (fun k ↦ (hlt k).le) L γLlo γLhi hLlo hLhi jLlo jLhi
    (fun k hk ↦ ((ac_const H0 _ _).fun_sub (hacH k hk)).const_mul ϑ)
    (fun k hk ↦ by
      filter_upwards [rates k hk] with s hs hsI
      have h := hs hsI
      have hd : deriv (L k) s = -ϑ * deriv (referencePathRest R (w k) (q k) i) s := by
        change deriv (fun t ↦ ϑ * (H0 - referencePathRest R (w k) (q k) i t)) s = _
        rw [deriv_const_mul_field, deriv_const_sub]
        ring
      rw [hd]
      exact ⟨h.2.2.1, h.2.2.2⟩)
    (fun k hk0 hk ↦ by
      have h := jumps k hk0 hk
      change jLlo k ≤ ϑ * (H0 - referencePathRest R (w k) (q k) i (e k)) -
          ϑ * (H0 - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ∧
        ϑ * (H0 - referencePathRest R (w k) (q k) i (e k)) -
          ϑ * (H0 - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ≤ jLhi k
      constructor <;> nlinarith [h.2.2.1, h.2.2.2])
  have hU00 : U 0 0 = 0 := by simp [U, J0]
  have hL00 : L 0 0 = 0 := by simp [L, H0]
  intro k hk t ht
  have hu := hU k hk t ht
  have hl := hL k hk t ht
  rw [hU00] at hu
  rw [hL00] at hl
  simp only [zero_add] at hu hl
  have reach : need < Tk k t ↔ D < U k t + L k t := by
    have hJ : ∀ l, 0 ≤ assembledInputs d (w k t) (q k) (R.path.IccExtend H.coe_nonneg t) l :=
      fun _ ↦ d.transform.nonneg _
    change need < normalizedTarget d.activity.σ d.activity.g _ i ↔ _
    rw [target_reserve_iff d.activity.σ_pos _ hJ i hn]
    change ϑ * referencePathRest R (w k) (q k) i t < (1 - ϑ) * referencePathUseful R (w k) (q k) i t ↔
      ϑ * H0 - (1 - ϑ) * J0 < (1 - ϑ) * (referencePathUseful R (w k) (q k) i t - J0) +
        ϑ * (H0 - referencePathRest R (w k) (q k) i t)
    constructor <;> intro h <;> linarith
  refine ⟨⟨hu.1, hu.2⟩, ⟨hl.1, hl.2⟩, reach, fun hle ↦ ?_, fun hlt' ↦ ?_, fun hs ↦ ?_,
    fun h ↦ by linarith [hu.2], fun h ↦ by linarith [hu.1], fun h ↦ by linarith [hl.2],
    fun h ↦ by linarith [hl.1]⟩
  · by_contra hc
    push Not at hc
    have := reach.mp hc
    change Uhi k t + Lhi k t ≤ D at hle
    linarith [hu.2, hl.2]
  · exact reach.mpr (by linarith [hu.1, hl.1])
  · unfold LearningReference.target
    rw [hs.1, hs.2]

theorem reference_11_12_clause_4_actual (I : EquationInstance N n T Λ J) (hI : GroupsWorld.HSInstanceAdmission I)
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (hLhi : IntervalIntegrable γLhi volume 0 (e K))
    (aUlo aUhi aLlo aLhi bUlo bUhi bLlo bLhi : ℕ → ℝ)
    (rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (I.drift.activity.g + need)) *
          deriv (referencePathUseful R (w k) (q k) i) s ∧
      (1 - (I.drift.activity.g + need)) *
          deriv (referencePathUseful R (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(I.drift.activity.g + need) *
          deriv (referencePathRest R (w k) (q k) i) s ∧
      -(I.drift.activity.g + need) *
          deriv (referencePathRest R (w k) (q k) i) s ≤ γLhi s)
    (outJump : ∀ k < K,
      aUlo k ≤ (1 - (I.drift.activity.g + need)) *
          (referencePathUseful R (w k) (q k) i (e k) - referenceUseful R i (e k)) ∧
      (1 - (I.drift.activity.g + need)) *
          (referencePathUseful R (w k) (q k) i (e k) - referenceUseful R i (e k)) ≤ aUhi k ∧
      aLlo k ≤ -(I.drift.activity.g + need) *
          (referencePathRest R (w k) (q k) i (e k) - referenceRest R i (e k)) ∧
      -(I.drift.activity.g + need) *
          (referencePathRest R (w k) (q k) i (e k) - referenceRest R i (e k)) ≤ aLhi k)
    (inJump : ∀ k, 0 < k → k ≤ K →
      bUlo k ≤ (1 - (I.drift.activity.g + need)) *
          (referenceUseful R i (e k) - referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (I.drift.activity.g + need)) *
          (referenceUseful R i (e k) - referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k)) ≤ bUhi k ∧
      bLlo k ≤ -(I.drift.activity.g + need) *
          (referenceRest R i (e k) - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(I.drift.activity.g + need) *
          (referenceRest R i (e k) - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ≤ bLhi k) :
    let ϑ := I.drift.activity.g + need
    let D := ϑ * referenceRest R i 0 - (1 - ϑ) * referenceUseful R i 0
    let U := fun t ↦ (1 - ϑ) * (referenceUseful R i t - referenceUseful R i 0)
    let L := fun t ↦ ϑ * (referenceRest R i 0 - referenceRest R i t)
    let acc := fun (γ : ℝ → ℝ) (a b : ℕ → ℝ) (kA kB : ℕ) (t : ℝ) ↦
      (∫ s in (0:ℝ)..t, γ s) + ∑ m ∈ Finset.range kA, a m + ∑ m ∈ Finset.Ioc 0 kB, b m
    U 0 = 0 ∧ L 0 = 0 ∧ (∀ t, (need < R.target i t ↔ D < U t + L t)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)),
      (acc γUlo aUlo bUlo (k + 1) k t ≤ U t ∧ U t ≤ acc γUhi aUhi bUhi (k + 1) k t) ∧
      (acc γLlo aLlo bLlo (k + 1) k t ≤ L t ∧ L t ≤ acc γLhi aLhi bLhi (k + 1) k t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t + acc γLhi aLhi bLhi (k + 1) k t ≤ D →
        R.target i t ≤ need) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t + acc γLlo aLlo bLlo (k + 1) k t →
        need < R.target i t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t ≤ D → U t ≤ D) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t → D < U t) ∧
      (acc γLhi aLhi bLhi (k + 1) k t ≤ D → L t ≤ D) ∧
      (D < acc γLlo aLlo bLlo (k + 1) k t → D < L t)) ∧
    (∀ k, 0 < k → k ≤ K →
      (acc γUlo aUlo bUlo k k (e k) ≤ U (e k) ∧ U (e k) ≤ acc γUhi aUhi bUhi k k (e k)) ∧
      (acc γLlo aLlo bLlo k k (e k) ≤ L (e k) ∧ L (e k) ≤ acc γLhi aLhi bLhi k k (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) + acc γLhi aLhi bLhi k k (e k) ≤ D →
        R.target i (e k) ≤ need) ∧
      (D < acc γUlo aUlo bUlo k k (e k) + acc γLlo aLlo bLlo k k (e k) →
        need < R.target i (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) ≤ D → U (e k) ≤ D) ∧
      (D < acc γUlo aUlo bUlo k k (e k) → D < U (e k)) ∧
      (acc γLhi aLhi bLhi k k (e k) ≤ D → L (e k) ≤ D) ∧
      (D < acc γLlo aLlo bLlo k k (e k) → D < L (e k))) := by
  intro ϑ D U L acc
  have hreg := hI.physical_regular
  have hψ : LipschitzOnBalls I.drift.transform.ψ univ :=
    hI.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hmode (k : ℕ) (hk : k < K) : ∀ j, q k j ∈ ({0, 1} : Set ℝ) := by
    obtain ⟨s0, hs0⟩ : (Ioo (e k) (e (k + 1))).Nonempty := nonempty_Ioo.mpr (hlt k)
    have hs0H : s0 ∈ Icc 0 (H : ℝ) := ⟨(hpos k).trans hs0.1.le,
      hs0.2.le.trans ((emono (show k + 1 ≤ K by omega)).trans hK)⟩
    exact (fixed k hk s0 hs0).2 ▸ R.mode_binary s0 hs0H
  have hac (k : ℕ) (hk : k < K) := referencePath_ac R hreg hψ (hw k hk)
    (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (hmode k hk) (hpos k)
    (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
  have hreach := fun t ↦ (reference_11_12_clause_3 I R i (t := t) (t0 := 0) hn).2.1
  -- the support contribution
  have hUb := actual_accumulate e he0 hlt U (fun k t ↦ (1 - ϑ) *
      (referencePathUseful R (w k) (q k) i t - referenceUseful R i 0)) γUlo γUhi hUlo hUhi aUlo aUhi bUlo bUhi
    (fun k hk ↦ (((hac k hk).1 i).fun_sub (ac_const _ _ _)).const_mul (1 - ϑ))
    (fun k hk s hs ↦ by
      change (1 - ϑ) * (referenceUseful R i s - referenceUseful R i 0) = _
      rw [referenceUseful_eq_path R (fixed k hk s hs) i])
    (fun k hk ↦ by
      filter_upwards [rates k hk] with s hs hsI
      have h := hs hsI
      have hd : deriv (fun t ↦ (1 - ϑ) * (referencePathUseful R (w k) (q k) i t - referenceUseful R i 0)) s =
          (1 - ϑ) * deriv (referencePathUseful R (w k) (q k) i) s := by
        rw [deriv_const_mul_field, deriv_sub_const]
      rw [hd]
      exact ⟨h.1, h.2.1⟩)
    (fun k hk ↦ by
      have h := outJump k hk
      change aUlo k ≤ (1 - ϑ) * (referencePathUseful R (w k) (q k) i (e k) - referenceUseful R i 0) -
          (1 - ϑ) * (referenceUseful R i (e k) - referenceUseful R i 0) ∧
        (1 - ϑ) * (referencePathUseful R (w k) (q k) i (e k) - referenceUseful R i 0) -
          (1 - ϑ) * (referenceUseful R i (e k) - referenceUseful R i 0) ≤ aUhi k
      constructor <;> nlinarith [h.1, h.2.1])
    (fun k hk0 hkK ↦ by
      have h := inJump k hk0 hkK
      change bUlo k ≤ (1 - ϑ) * (referenceUseful R i (e k) - referenceUseful R i 0) -
          (1 - ϑ) * (referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k) - referenceUseful R i 0) ∧
        (1 - ϑ) * (referenceUseful R i (e k) - referenceUseful R i 0) -
          (1 - ϑ) * (referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k) - referenceUseful R i 0) ≤ bUhi k
      constructor <;> nlinarith [h.1, h.2.1])
  -- the load contribution
  have hLb := actual_accumulate e he0 hlt L (fun k t ↦ ϑ *
      (referenceRest R i 0 - referencePathRest R (w k) (q k) i t)) γLlo γLhi hLlo hLhi aLlo aLhi bLlo bLhi
    (fun k hk ↦ ((ac_const _ _ _).fun_sub ((hac k hk).2 i)).const_mul ϑ)
    (fun k hk s hs ↦ by
      change ϑ * (referenceRest R i 0 - referenceRest R i s) = _
      rw [referenceRest_eq_path R (fixed k hk s hs) i])
    (fun k hk ↦ by
      filter_upwards [rates k hk] with s hs hsI
      have h := hs hsI
      have hd : deriv (fun t ↦ ϑ * (referenceRest R i 0 - referencePathRest R (w k) (q k) i t)) s =
          -ϑ * deriv (referencePathRest R (w k) (q k) i) s := by
        rw [deriv_const_mul_field, deriv_const_sub]
        ring
      rw [hd]
      exact ⟨h.2.2.1, h.2.2.2⟩)
    (fun k hk ↦ by
      have h := outJump k hk
      change aLlo k ≤ ϑ * (referenceRest R i 0 - referencePathRest R (w k) (q k) i (e k)) -
          ϑ * (referenceRest R i 0 - referenceRest R i (e k)) ∧
        ϑ * (referenceRest R i 0 - referencePathRest R (w k) (q k) i (e k)) -
          ϑ * (referenceRest R i 0 - referenceRest R i (e k)) ≤ aLhi k
      constructor <;> nlinarith [h.2.2.1, h.2.2.2])
    (fun k hk0 hkK ↦ by
      have h := inJump k hk0 hkK
      change bLlo k ≤ ϑ * (referenceRest R i 0 - referenceRest R i (e k)) -
          ϑ * (referenceRest R i 0 - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ∧
        ϑ * (referenceRest R i 0 - referenceRest R i (e k)) -
          ϑ * (referenceRest R i 0 - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ≤ bLhi k
      constructor <;> nlinarith [h.2.2.1, h.2.2.2])
  have hU0 : U 0 = 0 := by simp [U]
  have hL0 : L 0 = 0 := by simp [L]
  rw [hU0] at hUb
  rw [hL0] at hLb
  simp only [zero_add] at hUb hLb
  refine ⟨hU0, hL0, hreach, fun k hk t ht ↦ ?_, fun k hk0 hkK ↦ ?_⟩
  · have hu := hUb.1 k hk t ht
    have hl := hLb.1 k hk t ht
    have hr := hreach t
    refine ⟨⟨hu.1, hu.2⟩, ⟨hl.1, hl.2⟩, fun h ↦ ?_, fun h ↦ hr.mpr (by
      change D < (∫ s in (0:ℝ)..t, γUlo s) + _ + _ + ((∫ s in (0:ℝ)..t, γLlo s) + _ + _) at h
      linarith [hu.1, hl.1]), fun h ↦ by linarith [hu.2], fun h ↦ by linarith [hu.1],
      fun h ↦ by linarith [hl.2], fun h ↦ by linarith [hl.1]⟩
    by_contra hc
    push Not at hc
    have := hr.mp hc
    change (∫ s in (0:ℝ)..t, γUhi s) + _ + _ + ((∫ s in (0:ℝ)..t, γLhi s) + _ + _) ≤ D at h
    linarith [hu.2, hl.2]
  · have hu := hUb.2 k hk0 hkK
    have hl := hLb.2 k hk0 hkK
    have hr := hreach (e k)
    refine ⟨⟨hu.1, hu.2⟩, ⟨hl.1, hl.2⟩, fun h ↦ ?_, fun h ↦ hr.mpr (by
      change D < (∫ s in (0:ℝ)..e k, γUlo s) + _ + _ + ((∫ s in (0:ℝ)..e k, γLlo s) + _ + _) at h
      linarith [hu.1, hl.1]), fun h ↦ by linarith [hu.2], fun h ↦ by linarith [hu.1],
      fun h ↦ by linarith [hl.2], fun h ↦ by linarith [hl.1]⟩
    by_contra hc
    push Not at hc
    have := hr.mp hc
    change (∫ s in (0:ℝ)..e k, γUhi s) + _ + _ + ((∫ s in (0:ℝ)..e k, γLhi s) + _ + _) ≤ D at h
    linarith [hu.2, hl.2]

theorem reference_11_13_clause_6_accumulated (I : EquationInstance N n T Λ J) (hI : GroupsWorld.HSInstanceAdmission I)
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s) :
    let d := I.drift
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let readk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦ assembledInputs d (w k s) (attendedMode j) (st s)
    let targetk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦
      normalizedTarget d.activity.σ d.activity.g (readk j k s) i
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * referencePathUseful R (w k) (attendedMode j) i t -
        ϑ * referencePathRest R (w k) (attendedMode j) i t
    let Lacc := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦ G j 0 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.Ioc 0 k, (G j m (e m) - G j (m - 1) (e m))
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (∀ j, G j k t = Lacc j k t) ∧ (∀ j, need < targetk j k t ↔ 0 < Lacc j k t) ∧
      (∀ (Q : Finset (Fin N)) (hQ : Q.Nonempty),
        ((∃ j ∈ Q, need < targetk j k t) ↔ 0 < Q.sup' hQ (fun j ↦ Lacc j k t))) ∧
      (R.input t = w k t → ∀ j, S j t = G j k t ∧ target j t = targetk j k t) := by
  intro d ϑ st read target S readk targetk G Lacc
  have hreg := hI.physical_regular
  have hψ : LipschitzOnBalls I.drift.transform.ψ univ :=
    hI.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hread (j : Fin N) (k : ℕ) (s : ℝ) (hs : R.input s = w k s) :
      S j s = G j k s ∧ target j s = targetk j k s := by
    have hr : read j s = readk j k s := by
      simp only [read, readk, hs]
    refine ⟨?_, by simp only [target, targetk, hr]⟩
    change (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l) =
      (1 - ϑ) * referencePathUseful R (w k) (attendedMode j) i s -
        ϑ * referencePathRest R (w k) (attendedMode j) i s
    rw [hr]
    rfl
  have hacc (j : Fin N) := accumulated_identity e he0 hlt (G j) (S j) (fun k hk ↦ by
      have hac := referencePath_ac R hreg hψ (hw k hk)
        (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (attendedMode_binary j)
        (hpos k) (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
      exact ((hac.1 i).const_mul (1 - ϑ)).fun_sub ((hac.2 i).const_mul ϑ))
    (fun k hk s hs ↦ (hread j k s (world k hk s hs)).1)
  refine ⟨fun j ↦ (hacc j).1, fun k hk t ht ↦ ?_⟩
  have hGL (j : Fin N) : G j k t = Lacc j k t := (hacc j).2 k hk t ht
  have htest (j : Fin N) : need < targetk j k t ↔ 0 < Lacc j k t := by
    rw [← hGL j]
    have hJ : ∀ l, 0 ≤ readk j k t l := fun _ ↦ d.transform.nonneg _
    change need < normalizedTarget d.activity.σ d.activity.g (readk j k t) i ↔ _
    rw [target_reserve_iff d.activity.σ_pos _ hJ i hn, ← sub_pos]
    rfl
  refine ⟨hGL, htest, fun Q hQ ↦ ?_, fun hs j ↦ hread j k t hs⟩
  rw [Finset.lt_sup'_iff]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (htest j).mp h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (htest j).mpr h⟩⟩

theorem reference_11_13_clause_6_actual (I : EquationInstance N n T Λ J) (hI : GroupsWorld.HSInstanceAdmission I)
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need : ℝ} (hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s) :
    let d := I.drift
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * referencePathUseful R (w k) (attendedMode j) i t -
        ϑ * referencePathRest R (w k) (attendedMode j) i t
    let jout := fun (j : Fin N) (m : ℕ) ↦ G j m (e m) - S j (e m)
    let jin := fun (j : Fin N) (m : ℕ) ↦ S j (e m) - G j (m - 1) (e m)
    let Lacc := fun (j : Fin N) (kA kB : ℕ) (t : ℝ) ↦ S j 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.range kA, jout j m + ∑ m ∈ Finset.Ioc 0 kB, jin j m
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ∀ j, S j t = Lacc j (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ∀ j, S j (e k) = Lacc j k k (e k)) ∧
    (∀ j t, need < target j t ↔ 0 < S j t) ∧
    (∀ t (Q : Finset (Fin N)) (hQ : Q.Nonempty),
      (∃ j ∈ Q, need < target j t) ↔ 0 < Q.sup' hQ (fun j ↦ S j t)) := by
  intro d ϑ st read target S G jout jin Lacc
  have hreg := hI.physical_regular
  have hψ : LipschitzOnBalls I.drift.transform.ψ univ :=
    hI.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hagree (j : Fin N) : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), S j s = G j k s := by
    intro k hk s hs
    have hr : read j s = assembledInputs d (w k s) (attendedMode j) (st s) := by
      simp only [read, world k hk s hs]
    change (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l) =
      (1 - ϑ) * referencePathUseful R (w k) (attendedMode j) i s -
        ϑ * referencePathRest R (w k) (attendedMode j) i s
    rw [hr]
    rfl
  have hac (j : Fin N) : ∀ k < K, AbsolutelyContinuousOnInterval (G j k) (e k) (e (k + 1)) := by
    intro k hk
    have hac := referencePath_ac R hreg hψ (hw k hk)
      (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (attendedMode_binary j)
      (hpos k) (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
    exact ((hac.1 i).const_mul (1 - ϑ)).fun_sub ((hac.2 i).const_mul ϑ)
  have hid (j : Fin N) := accumulated_identity e he0 hlt (G j) (S j) (hac j) (hagree j)
  have hderiv (j : Fin N) : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      deriv (S j) s ≤ deriv (G j k) s ∧ deriv (G j k) s ≤ deriv (S j) s := by
    intro k hk
    filter_upwards [ae_ne_point (e k), ae_ne_point (e (k + 1))] with s h1 h2 hs
    have hs' : s ∈ Ioo (e k) (e (k + 1)) := ⟨lt_of_le_of_ne hs.1 (Ne.symm h1),
      lt_of_le_of_ne hs.2 h2⟩
    have heq : deriv (G j k) s = deriv (S j) s := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
      exact (hagree j k hk r hr).symm
    rw [heq]
    exact ⟨le_rfl, le_rfl⟩
  have hb (j : Fin N) := actual_accumulate e he0 hlt (S j) (G j) (deriv (S j)) (deriv (S j))
    (hid j).1 (hid j).1 (jout j) (jout j) (jin j) (jin j) (hac j) (hagree j) (hderiv j)
    (fun k _ ↦ ⟨le_rfl, le_rfl⟩) (fun k _ _ ↦ ⟨le_rfl, le_rfl⟩)
  have htest (j : Fin N) (t : ℝ) : need < target j t ↔ 0 < S j t := by
    have hJ : ∀ l, 0 ≤ read j t l := fun _ ↦ d.transform.nonneg _
    change need < normalizedTarget d.activity.σ d.activity.g (read j t) i ↔ _
    rw [target_reserve_iff d.activity.σ_pos _ hJ i hn, ← sub_pos]
  refine ⟨fun j ↦ (hid j).1, fun k hk t ht j ↦ ?_, fun k hk0 hkK j ↦ ?_, htest,
    fun t Q hQ ↦ ?_⟩
  · exact le_antisymm ((hb j).1 k hk t ht).2 ((hb j).1 k hk t ht).1
  · exact le_antisymm ((hb j).2 k hk0 hkK).2 ((hb j).2 k hk0 hkK).1
  · rw [Finset.lt_sup'_iff]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (htest j t).mp h⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨j, hj, (htest j t).mpr h⟩⟩

theorem reference_11_13_clause_6_actual_log (I : EquationInstance N n T Λ J) (hI : GroupsWorld.HSInstanceAdmission I)
    {H : ℝ≥0} (R : LearningReference I.drift H) (i j : Fin N)
    {need : ℝ} (hn : 0 < need)
    (hq1 : I.drift.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < referencePathUseful R (w k) (attendedMode j) i t) :
    let d := I.drift
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let Jk := fun (k : ℕ) ↦ referencePathUseful R (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ referencePathRest R (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let jout := fun (m : ℕ) ↦ Gl m (e m) - ℓ (e m)
    let jin := fun (m : ℕ) ↦ ℓ (e m) - Gl (m - 1) (e m)
    let Lacc := fun (kA kB : ℕ) (t : ℝ) ↦ ℓ 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.range kA, jout m + ∑ m ∈ Finset.Ioc 0 kB, jin m
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ℓ t = Lacc (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ℓ (e k) = Lacc k k (e k)) ∧
    (∀ t, 0 < read t i → (need < target t ↔ 0 < ℓ t)) := by
  intro d ϑ st read target ℓ Jk Hk Gl jout jin Lacc
  have hreg := hI.physical_regular
  have hψ : LipschitzOnBalls I.drift.transform.ψ univ :=
    hI.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hepos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hϑ : 0 < ϑ := add_pos d.activity.g_pos hn
  have hHσ : ∀ k t, d.activity.σ ≤ Hk k t := fun k t ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _)
  have hacJH (k : ℕ) (hk : k < K) := referencePath_ac R hreg hψ (hw k hk)
    (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (attendedMode_binary j)
    (hepos k) (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
  have hlog (k : ℕ) (hk : k < K) := log_reserve_ac (hlt k).le d.activity.σ_pos hϑ hq1
    ((hacJH k hk).1 i) ((hacJH k hk).2 i) (hpos k hk) (fun t _ ↦ hHσ k t)
  have hagree : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), ℓ s = Gl k s := by
    intro k hk s hs
    have hr : read s = assembledInputs d (w k s) (attendedMode j) (st s) := by
      simp only [read, world k hk s hs]
    change Real.log ((1 - ϑ) * read s i / (ϑ * (d.activity.σ +
      ∑ l ∈ Finset.univ.erase i, read s l))) =
      Real.log ((1 - ϑ) * referencePathUseful R (w k) (attendedMode j) i s /
        (ϑ * referencePathRest R (w k) (attendedMode j) i s))
    rw [hr]
    rfl
  have hid := accumulated_identity e he0 hlt Gl ℓ (fun k hk ↦ (hlog k hk).1) hagree
  have hderiv : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      deriv ℓ s ≤ deriv (Gl k) s ∧ deriv (Gl k) s ≤ deriv ℓ s := by
    intro k hk
    filter_upwards [ae_ne_point (e k), ae_ne_point (e (k + 1))] with s h1 h2 hs
    have hs' : s ∈ Ioo (e k) (e (k + 1)) := ⟨lt_of_le_of_ne hs.1 (Ne.symm h1),
      lt_of_le_of_ne hs.2 h2⟩
    have heq : deriv (Gl k) s = deriv ℓ s := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
      exact (hagree k hk r hr).symm
    rw [heq]
    exact ⟨le_rfl, le_rfl⟩
  have hb := actual_accumulate e he0 hlt ℓ Gl (deriv ℓ) (deriv ℓ) hid.1 hid.1 jout jout jin jin
    (fun k hk ↦ (hlog k hk).1) hagree hderiv (fun k _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun k _ _ ↦ ⟨le_rfl, le_rfl⟩)
  refine ⟨hid.1, fun k hk ↦ ?_, fun k hk t ht ↦ le_antisymm (hb.1 k hk t ht).2 (hb.1 k hk t ht).1,
    fun k hk0 hkK ↦ le_antisymm (hb.2 k hk0 hkK).2 (hb.2 k hk0 hkK).1, fun t ht ↦ ?_⟩
  · filter_upwards [((hacJH k hk).1 i).ae_differentiableAt,
      ((hacJH k hk).2 i).ae_differentiableAt] with s h1 h2 hs
    have hsI : s ∈ uIcc (e k) (e (k + 1)) := by
      rw [uIcc_of_le (hlt k).le]; exact ⟨hs.1.le, hs.2.le⟩
    have hd := (hlog k hk).2.1 s ⟨hs.1.le, hs.2.le⟩ (h1 hsI) (h2 hsI)
    have heq : ℓ =ᶠ[𝓝 s] Gl k := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hagree k hk r hr
    rw [heq.deriv_eq]
    exact hd.deriv
  · exact (reference_11_13_clause_6 I (Γ := Unit) (fun _ _ ↦ R.input t)
      (fun _ _ ↦ attendedMode j) (fun _ _ ↦ st t) i hn hq1).2.1 () t ht

theorem reference_11_13_clause_6_log (I : EquationInstance N n T Λ J) (hI : GroupsWorld.HSInstanceAdmission I)
    {H : ℝ≥0} (R : LearningReference I.drift H) (i j : Fin N)
    {need : ℝ} (hn : 0 < need)
    (hq1 : I.drift.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1)) (hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < referencePathUseful R (w k) (attendedMode j) i t) :
    let d := I.drift
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let targetk := fun (k : ℕ) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k s) (attendedMode j) (st s)) i
    let Jk := fun (k : ℕ) ↦ referencePathUseful R (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ referencePathRest R (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let Lacc := fun (k : ℕ) (t : ℝ) ↦ Gl 0 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.Ioc 0 k, (Gl m (e m) - Gl (m - 1) (e m))
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), Gl k t = Lacc k t ∧
      (need < targetk k t ↔ 0 < Lacc k t) ∧
      (R.input t = w k t → ℓ t = Gl k t ∧ target t = targetk k t) := by
  intro d ϑ st read target ℓ targetk Jk Hk Gl Lacc
  have hreg := hI.physical_regular
  have hψ : LipschitzOnBalls I.drift.transform.ψ univ :=
    hI.transform_bounded_lipschitz
  have emono : Monotone e := monotone_nat_of_le_succ fun k ↦ (hlt k).le
  have hepos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hϑ : 0 < ϑ := add_pos d.activity.g_pos hn
  have hHσ : ∀ k t, d.activity.σ ≤ Hk k t := fun k t ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _)
  have hacJH (k : ℕ) (hk : k < K) := referencePath_ac R hreg hψ (hw k hk)
    (fun s hs ↦ hwnn k hk s (by rwa [uIcc_of_le (hlt k).le] at hs)) (attendedMode_binary j)
    (hepos k) (hlt k).le ((emono (show k + 1 ≤ K by omega)).trans hK)
  have hlog (k : ℕ) (hk : k < K) := log_reserve_ac (hlt k).le d.activity.σ_pos hϑ hq1
    ((hacJH k hk).1 i) ((hacJH k hk).2 i) (hpos k hk) (fun t _ ↦ hHσ k t)
  have hread (k : ℕ) (s : ℝ) (hs : R.input s = w k s) : ℓ s = Gl k s ∧ target s = targetk k s := by
    have hr : read s = assembledInputs d (w k s) (attendedMode j) (st s) := by
      simp only [read, hs]
    refine ⟨?_, by simp only [target, targetk, hr]⟩
    change Real.log ((1 - ϑ) * read s i / (ϑ * (d.activity.σ +
      ∑ l ∈ Finset.univ.erase i, read s l))) =
      Real.log ((1 - ϑ) * referencePathUseful R (w k) (attendedMode j) i s /
        (ϑ * referencePathRest R (w k) (attendedMode j) i s))
    rw [hr]
    rfl
  have hagree : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), ℓ s = Gl k s :=
    fun k hk s hs ↦ (hread k s (world k hk s hs)).1
  have hacc := accumulated_identity e he0 hlt Gl ℓ (fun k hk ↦ (hlog k hk).1) hagree
  refine ⟨hacc.1, fun k hk ↦ ?_, fun k hk t ht ↦ ?_⟩
  · filter_upwards [((hacJH k hk).1 i).ae_differentiableAt,
      ((hacJH k hk).2 i).ae_differentiableAt] with s h1 h2 hs
    have hsI : s ∈ uIcc (e k) (e (k + 1)) := by
      rw [uIcc_of_le (hlt k).le]; exact ⟨hs.1.le, hs.2.le⟩
    have hd := (hlog k hk).2.1 s ⟨hs.1.le, hs.2.le⟩ (h1 hsI) (h2 hsI)
    have heq : ℓ =ᶠ[𝓝 s] Gl k := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact hagree k hk r hr
    rw [heq.deriv_eq]
    exact hd.deriv
  · have hid : Gl k t = Lacc k t := hacc.2 k hk t ht
    refine ⟨hid, ?_, hread k t⟩
    rw [← hid]
    exact ((reference_11_13_clause_6 I (Γ := Unit) (fun _ _ ↦ w k t)
      (fun _ _ ↦ attendedMode j) (fun _ _ ↦ st t) i hn hq1).2.1 () t (hpos k hk t ht))

/-- All SB3/SB5--SB7 rate, closed-profile, piece and actual-event companions. -/
def Restoration (I : EquationInstance N n T Λ J) : Prop :=
  (∀
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need J0 Hinf Hexc χ Hb : ℝ} (_hn : 0 < need)
    (_hexc : 0 < Hexc) (_hχ : 0 < χ)
    (_profile : ∀ s ∈ Icc 0 Hb, referenceUseful R i s = J0 ∧ referenceRest R i s = Hinf + Hexc * Real.exp (-χ * s)),
let ϑ := I.drift.activity.g + need
    let A := (1 - ϑ) * J0 / ϑ - Hinf
    (0 < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (Hexc / A) / χ < t)) ∧
    (A ≤ 0 → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need)) ∧
  (∀ {H : ℝ≥0}
    (R : LearningReference I.drift H) (i : Fin N)
    {need Hb γUlo γUhi γLlo γLhi : ℝ} (_hn : 0 < need) (dJ dH : ℝ → ℝ)
    (_hJ : ∀ s ∈ Icc 0 Hb, HasDerivAt (referenceUseful R i) (dJ s) s)
    (_hH : ∀ s ∈ Icc 0 Hb, HasDerivAt (referenceRest R i) (dH s) s)
    (_rates : ∀ s ∈ Icc 0 Hb,
      γUlo ≤ (1 - (I.drift.activity.g + need)) * dJ s ∧
      (1 - (I.drift.activity.g + need)) * dJ s ≤ γUhi ∧
      γLlo ≤ -(I.drift.activity.g + need) * dH s ∧
      -(I.drift.activity.g + need) * dH s ≤ γLhi),
let ϑ := I.drift.activity.g + need
    let D := ϑ * referenceRest R i 0 - (1 - ϑ) * referenceUseful R i 0
    let U := fun t ↦ (1 - ϑ) * (referenceUseful R i t - referenceUseful R i 0)
    let L := fun t ↦ ϑ * (referenceRest R i 0 - referenceRest R i t)
    (∀ t ∈ Icc 0 Hb, γUlo * t ≤ U t ∧ U t ≤ γUhi * t ∧ γLlo * t ≤ L t ∧ L t ≤ γLhi * t) ∧
    (∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ D < U t + L t)) ∧
    (0 ≤ D → 0 < γUhi + γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / (γUhi + γLhi) → R.target i t ≤ need) ∧
    (0 < γUlo + γLlo → ∀ t ∈ Icc 0 Hb, D / (γUlo + γLlo) < t → need < R.target i t) ∧
    (0 ≤ D → 0 < γUhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γUhi → U t ≤ D) ∧
    (0 < γUlo → ∀ t ∈ Icc 0 Hb, D / γUlo < t → D < U t) ∧
    (0 ≤ D → 0 < γLhi → ∀ t ∈ Icc 0 Hb, t ≤ D / γLhi → L t ≤ D) ∧
    (0 < γLlo → ∀ t ∈ Icc 0 Hb, D / γLlo < t → D < L t)) ∧
  (∀
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need Jinf Jexc Hinf Hexc χ Hb : ℝ} (_hn : 0 < need)
    (_hq : I.drift.activity.g + need < 1)
    (_hJe : 0 ≤ Jexc) (_hHe : 0 ≤ Hexc) (_hχ : 0 < χ)
    (_profile : ∀ s ∈ Icc 0 Hb, referenceUseful R i s = Jinf - Jexc * Real.exp (-χ * s) ∧
      referenceRest R i s = Hinf + Hexc * Real.exp (-χ * s)),
let ϑ := I.drift.activity.g + need
    let D := ϑ * referenceRest R i 0 - (1 - ϑ) * referenceUseful R i 0
    let A := (1 - ϑ) * Jexc + ϑ * Hexc
    0 ≤ D → (D < A → ∀ t ∈ Icc 0 Hb, (need < R.target i t ↔ Real.log (A / (A - D)) / χ < t)) ∧
      (A ≤ D → ∀ t ∈ Icc 0 Hb, R.target i t ≤ need)) ∧
  (∀
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need : ℝ} (_hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (_he0 : e 0 = 0) (_hlt : ∀ k, e k < e (k + 1))
    (_hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (_hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (_hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (_fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (_hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (_hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (_hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (_hLhi : IntervalIntegrable γLhi volume 0 (e K)) (jUlo jUhi jLlo jLhi : ℕ → ℝ)
    (_rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (I.drift.activity.g + need)) *
          deriv (referencePathUseful R (w k) (q k) i) s ∧
      (1 - (I.drift.activity.g + need)) *
          deriv (referencePathUseful R (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(I.drift.activity.g + need) *
          deriv (referencePathRest R (w k) (q k) i) s ∧
      -(I.drift.activity.g + need) *
          deriv (referencePathRest R (w k) (q k) i) s ≤ γLhi s)
    (_jumps : ∀ k, 0 < k → k < K →
      jUlo k ≤ (1 - (I.drift.activity.g + need)) *
          (referencePathUseful R (w k) (q k) i (e k) - referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (I.drift.activity.g + need)) *
          (referencePathUseful R (w k) (q k) i (e k) - referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jUhi k ∧
      jLlo k ≤ -(I.drift.activity.g + need) *
          (referencePathRest R (w k) (q k) i (e k) - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(I.drift.activity.g + need) *
          (referencePathRest R (w k) (q k) i (e k) - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ≤
        jLhi k),
let d := I.drift
    let ϑ := d.activity.g + need
    let Tk := fun k t ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k t) (q k) (R.path.IccExtend H.coe_nonneg t)) i
    let J0 := referencePathUseful R (w 0) (q 0) i 0
    let H0 := referencePathRest R (w 0) (q 0) i 0
    let D := ϑ * H0 - (1 - ϑ) * J0
    let U := fun k t ↦ (1 - ϑ) * (referencePathUseful R (w k) (q k) i t - J0)
    let L := fun k t ↦ ϑ * (H0 - referencePathRest R (w k) (q k) i t)
    let Ulo := fun k t ↦ (∫ s in (0:ℝ)..t, γUlo s) + ∑ m ∈ Finset.Ioc 0 k, jUlo m
    let Uhi := fun k t ↦ (∫ s in (0:ℝ)..t, γUhi s) + ∑ m ∈ Finset.Ioc 0 k, jUhi m
    let Llo := fun k t ↦ (∫ s in (0:ℝ)..t, γLlo s) + ∑ m ∈ Finset.Ioc 0 k, jLlo m
    let Lhi := fun k t ↦ (∫ s in (0:ℝ)..t, γLhi s) + ∑ m ∈ Finset.Ioc 0 k, jLhi m
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (Ulo k t ≤ U k t ∧ U k t ≤ Uhi k t) ∧ (Llo k t ≤ L k t ∧ L k t ≤ Lhi k t) ∧
      (need < Tk k t ↔ D < U k t + L k t) ∧
      (Uhi k t + Lhi k t ≤ D → Tk k t ≤ need) ∧ (D < Ulo k t + Llo k t → need < Tk k t) ∧
      (R.input t = w k t ∧ R.mode t = q k → R.target i t = Tk k t) ∧
      (Uhi k t ≤ D → U k t ≤ D) ∧ (D < Ulo k t → D < U k t) ∧
      (Lhi k t ≤ D → L k t ≤ D) ∧ (D < Llo k t → D < L k t)) ∧
  (∀
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need : ℝ} (_hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (_he0 : e 0 = 0) (_hlt : ∀ k, e k < e (k + 1))
    (_hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ) (q : ℕ → Fin N → ℝ)
    (_hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (_hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (_fixed : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s ∧ R.mode s = q k)
    (γUlo γUhi γLlo γLhi : ℝ → ℝ) (_hUlo : IntervalIntegrable γUlo volume 0 (e K))
    (_hUhi : IntervalIntegrable γUhi volume 0 (e K))
    (_hLlo : IntervalIntegrable γLlo volume 0 (e K))
    (_hLhi : IntervalIntegrable γLhi volume 0 (e K))
    (aUlo aUhi aLlo aLhi bUlo bUhi bLlo bLhi : ℕ → ℝ)
    (_rates : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      γUlo s ≤ (1 - (I.drift.activity.g + need)) *
          deriv (referencePathUseful R (w k) (q k) i) s ∧
      (1 - (I.drift.activity.g + need)) *
          deriv (referencePathUseful R (w k) (q k) i) s ≤ γUhi s ∧
      γLlo s ≤ -(I.drift.activity.g + need) *
          deriv (referencePathRest R (w k) (q k) i) s ∧
      -(I.drift.activity.g + need) *
          deriv (referencePathRest R (w k) (q k) i) s ≤ γLhi s)
    (_outJump : ∀ k < K,
      aUlo k ≤ (1 - (I.drift.activity.g + need)) *
          (referencePathUseful R (w k) (q k) i (e k) - referenceUseful R i (e k)) ∧
      (1 - (I.drift.activity.g + need)) *
          (referencePathUseful R (w k) (q k) i (e k) - referenceUseful R i (e k)) ≤ aUhi k ∧
      aLlo k ≤ -(I.drift.activity.g + need) *
          (referencePathRest R (w k) (q k) i (e k) - referenceRest R i (e k)) ∧
      -(I.drift.activity.g + need) *
          (referencePathRest R (w k) (q k) i (e k) - referenceRest R i (e k)) ≤ aLhi k)
    (_inJump : ∀ k, 0 < k → k ≤ K →
      bUlo k ≤ (1 - (I.drift.activity.g + need)) *
          (referenceUseful R i (e k) - referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k)) ∧
      (1 - (I.drift.activity.g + need)) *
          (referenceUseful R i (e k) - referencePathUseful R (w (k - 1)) (q (k - 1)) i (e k)) ≤ bUhi k ∧
      bLlo k ≤ -(I.drift.activity.g + need) *
          (referenceRest R i (e k) - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ∧
      -(I.drift.activity.g + need) *
          (referenceRest R i (e k) - referencePathRest R (w (k - 1)) (q (k - 1)) i (e k)) ≤ bLhi k),
let ϑ := I.drift.activity.g + need
    let D := ϑ * referenceRest R i 0 - (1 - ϑ) * referenceUseful R i 0
    let U := fun t ↦ (1 - ϑ) * (referenceUseful R i t - referenceUseful R i 0)
    let L := fun t ↦ ϑ * (referenceRest R i 0 - referenceRest R i t)
    let acc := fun (γ : ℝ → ℝ) (a b : ℕ → ℝ) (kA kB : ℕ) (t : ℝ) ↦
      (∫ s in (0:ℝ)..t, γ s) + ∑ m ∈ Finset.range kA, a m + ∑ m ∈ Finset.Ioc 0 kB, b m
    U 0 = 0 ∧ L 0 = 0 ∧ (∀ t, (need < R.target i t ↔ D < U t + L t)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)),
      (acc γUlo aUlo bUlo (k + 1) k t ≤ U t ∧ U t ≤ acc γUhi aUhi bUhi (k + 1) k t) ∧
      (acc γLlo aLlo bLlo (k + 1) k t ≤ L t ∧ L t ≤ acc γLhi aLhi bLhi (k + 1) k t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t + acc γLhi aLhi bLhi (k + 1) k t ≤ D →
        R.target i t ≤ need) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t + acc γLlo aLlo bLlo (k + 1) k t →
        need < R.target i t) ∧
      (acc γUhi aUhi bUhi (k + 1) k t ≤ D → U t ≤ D) ∧
      (D < acc γUlo aUlo bUlo (k + 1) k t → D < U t) ∧
      (acc γLhi aLhi bLhi (k + 1) k t ≤ D → L t ≤ D) ∧
      (D < acc γLlo aLlo bLlo (k + 1) k t → D < L t)) ∧
    (∀ k, 0 < k → k ≤ K →
      (acc γUlo aUlo bUlo k k (e k) ≤ U (e k) ∧ U (e k) ≤ acc γUhi aUhi bUhi k k (e k)) ∧
      (acc γLlo aLlo bLlo k k (e k) ≤ L (e k) ∧ L (e k) ≤ acc γLhi aLhi bLhi k k (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) + acc γLhi aLhi bLhi k k (e k) ≤ D →
        R.target i (e k) ≤ need) ∧
      (D < acc γUlo aUlo bUlo k k (e k) + acc γLlo aLlo bLlo k k (e k) →
        need < R.target i (e k)) ∧
      (acc γUhi aUhi bUhi k k (e k) ≤ D → U (e k) ≤ D) ∧
      (D < acc γUlo aUlo bUlo k k (e k) → D < U (e k)) ∧
      (acc γLhi aLhi bLhi k k (e k) ≤ D → L (e k) ≤ D) ∧
      (D < acc γLlo aLlo bLlo k k (e k) → D < L (e k))))

theorem restoration_proved (I : EquationInstance N n T Λ J)
    (hI : GroupsWorld.HSInstanceAdmission I) : Restoration I :=
  ⟨reference_11_12_clause_4_load I, reference_11_12_clause_4 I, reference_11_12_clause_4_closed I, reference_11_12_clause_4_events I hI, reference_11_12_clause_4_actual I hI⟩

/-- All SI8 signed/log, accumulated, actual-event and continuation-family companions. -/
def CueReserve (I : EquationInstance N n T Λ J) : Prop :=
  (∀
    {Γ : Type*} (u q : Γ → ℝ → Fin N → ℝ) (state : Γ → ℝ → MindState (Fin N) n T Λ)
    (i : Fin N) {need : ℝ} (_hn : 0 < need)
    (_hq : I.drift.activity.g + need < 1),
let d := I.drift
    let ϑ := d.activity.g + need
    let Jv := fun γ s ↦ assembledInputs d (u γ s) (q γ s) (state γ s)
    let rest := fun γ s ↦ d.activity.σ + ∑ j ∈ Finset.univ.erase i, Jv γ s j
    let target := fun γ s ↦ normalizedTarget d.activity.σ d.activity.g (Jv γ s) i
    (∀ γ s, need < target γ s ↔ 0 < (1 - ϑ) * Jv γ s i - ϑ * rest γ s) ∧
    (∀ γ s, 0 < Jv γ s i →
      (need < target γ s ↔ 0 < Real.log ((1 - ϑ) * Jv γ s i / (ϑ * rest γ s)))) ∧
    ((∀ γ s, target γ s ≤ need) ↔ ∀ γ s, (1 - ϑ) * Jv γ s i - ϑ * rest γ s ≤ 0)) ∧
  (∀
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need : ℝ} (_hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (_he0 : e 0 = 0) (_hlt : ∀ k, e k < e (k + 1))
    (_hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (_hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (_hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (_world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s),
let d := I.drift
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let readk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦ assembledInputs d (w k s) (attendedMode j) (st s)
    let targetk := fun (j : Fin N) (k : ℕ) (s : ℝ) ↦
      normalizedTarget d.activity.σ d.activity.g (readk j k s) i
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * referencePathUseful R (w k) (attendedMode j) i t -
        ϑ * referencePathRest R (w k) (attendedMode j) i t
    let Lacc := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦ G j 0 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.Ioc 0 k, (G j m (e m) - G j (m - 1) (e m))
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      (∀ j, G j k t = Lacc j k t) ∧ (∀ j, need < targetk j k t ↔ 0 < Lacc j k t) ∧
      (∀ (Q : Finset (Fin N)) (hQ : Q.Nonempty),
        ((∃ j ∈ Q, need < targetk j k t) ↔ 0 < Q.sup' hQ (fun j ↦ Lacc j k t))) ∧
      (R.input t = w k t → ∀ j, S j t = G j k t ∧ target j t = targetk j k t)) ∧
  (∀
    {H : ℝ≥0} (R : LearningReference I.drift H) (i : Fin N)
    {need : ℝ} (_hn : 0 < need) {K : ℕ} (e : ℕ → ℝ) (_he0 : e 0 = 0) (_hlt : ∀ k, e k < e (k + 1))
    (_hK : e K ≤ H) (w : ℕ → ℝ → Fin N → ℝ)
    (_hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (_hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (_world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s),
let d := I.drift
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (j : Fin N) (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (j : Fin N) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read j s) i
    let S := fun (j : Fin N) (s : ℝ) ↦
      (1 - ϑ) * read j s i - ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read j s l)
    let G := fun (j : Fin N) (k : ℕ) (t : ℝ) ↦
      (1 - ϑ) * referencePathUseful R (w k) (attendedMode j) i t -
        ϑ * referencePathRest R (w k) (attendedMode j) i t
    let jout := fun (j : Fin N) (m : ℕ) ↦ G j m (e m) - S j (e m)
    let jin := fun (j : Fin N) (m : ℕ) ↦ S j (e m) - G j (m - 1) (e m)
    let Lacc := fun (j : Fin N) (kA kB : ℕ) (t : ℝ) ↦ S j 0 + (∫ s in (0:ℝ)..t, deriv (S j) s) +
      ∑ m ∈ Finset.range kA, jout j m + ∑ m ∈ Finset.Ioc 0 kB, jin j m
    (∀ j, IntervalIntegrable (deriv (S j)) volume 0 (e K)) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ∀ j, S j t = Lacc j (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ∀ j, S j (e k) = Lacc j k k (e k)) ∧
    (∀ j t, need < target j t ↔ 0 < S j t) ∧
    (∀ t (Q : Finset (Fin N)) (hQ : Q.Nonempty),
      (∃ j ∈ Q, need < target j t) ↔ 0 < Q.sup' hQ (fun j ↦ S j t))) ∧
  (∀
    {H : ℝ≥0} (R : LearningReference I.drift H) (i j : Fin N)
    {need : ℝ} (_hn : 0 < need)
    (_hq1 : I.drift.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (_he0 : e 0 = 0) (_hlt : ∀ k, e k < e (k + 1)) (_hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (_hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (_hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (_world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (_hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < referencePathUseful R (w k) (attendedMode j) i t),
let d := I.drift
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let Jk := fun (k : ℕ) ↦ referencePathUseful R (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ referencePathRest R (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let jout := fun (m : ℕ) ↦ Gl m (e m) - ℓ (e m)
    let jin := fun (m : ℕ) ↦ ℓ (e m) - Gl (m - 1) (e m)
    let Lacc := fun (kA kB : ℕ) (t : ℝ) ↦ ℓ 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.range kA, jout m + ∑ m ∈ Finset.Ioc 0 kB, jin m
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)), ℓ t = Lacc (k + 1) k t) ∧
    (∀ k, 0 < k → k ≤ K → ℓ (e k) = Lacc k k (e k)) ∧
    (∀ t, 0 < read t i → (need < target t ↔ 0 < ℓ t))) ∧
  (∀
    {H : ℝ≥0} (R : LearningReference I.drift H) (i j : Fin N)
    {need : ℝ} (_hn : 0 < need)
    (_hq1 : I.drift.activity.g + need < 1)
    {K : ℕ} (e : ℕ → ℝ) (_he0 : e 0 = 0) (_hlt : ∀ k, e k < e (k + 1)) (_hK : e K ≤ H)
    (w : ℕ → ℝ → Fin N → ℝ)
    (_hw : ∀ k < K, ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w k s j) (e k) (e (k + 1)))
    (_hwnn : ∀ k < K, ∀ s ∈ Icc (e k) (e (k + 1)), 0 ≤ w k s)
    (_world : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), R.input s = w k s)
    (_hpos : ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), 0 < referencePathUseful R (w k) (attendedMode j) i t),
let d := I.drift
    let ϑ := d.activity.g + need
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let read := fun (s : ℝ) ↦ assembledInputs d (R.input s) (attendedMode j) (st s)
    let target := fun (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g (read s) i
    let ℓ := fun (s : ℝ) ↦ Real.log ((1 - ϑ) * read s i /
      (ϑ * (d.activity.σ + ∑ l ∈ Finset.univ.erase i, read s l)))
    let targetk := fun (k : ℕ) (s : ℝ) ↦ normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (w k s) (attendedMode j) (st s)) i
    let Jk := fun (k : ℕ) ↦ referencePathUseful R (w k) (attendedMode j) i
    let Hk := fun (k : ℕ) ↦ referencePathRest R (w k) (attendedMode j) i
    let Gl := fun (k : ℕ) (t : ℝ) ↦ Real.log ((1 - ϑ) * Jk k t / (ϑ * Hk k t))
    let Lacc := fun (k : ℕ) (t : ℝ) ↦ Gl 0 0 + (∫ s in (0:ℝ)..t, deriv ℓ s) +
      ∑ m ∈ Finset.Ioc 0 k, (Gl m (e m) - Gl (m - 1) (e m))
    IntervalIntegrable (deriv ℓ) volume 0 (e K) ∧
    (∀ k < K, ∀ᵐ s, s ∈ Ioo (e k) (e (k + 1)) →
      deriv ℓ s = deriv (Jk k) s / Jk k s - deriv (Hk k) s / Hk k s) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)), Gl k t = Lacc k t ∧
      (need < targetk k t ↔ 0 < Lacc k t) ∧
      (R.input t = w k t → ℓ t = Gl k t ∧ target t = targetk k t))

theorem cuereserve_proved (I : EquationInstance N n T Λ J)
    (hI : GroupsWorld.HSInstanceAdmission I) : CueReserve I :=
  ⟨reference_11_13_clause_6 I, reference_11_13_clause_6_accumulated I hI, reference_11_13_clause_6_actual I hI, reference_11_13_clause_6_actual_log I hI, reference_11_13_clause_6_log I hI⟩

end
end MindFormal.GivenHistoryRecords
