import MindFormal.Chapters.Ch17.A640Standards.ReadObject
import MindFormal.Equations.FiniteRaceTransfer
set_option linter.style.header false

namespace MindFormal.A640Standards.HeldPool
noncomputable section
open Set
open scoped BigOperators

/-- RM1.7's finite rising fraction in the named held-support comparison. -/
def rise (ν H : ℝ) : ℝ := 1 - Real.exp (-ν * H)

/-- RM1.7's zero-start comparison activity, with the full common pool.
The argument h is the finite rising fraction, never a normalization of a menu. -/
def activity (g P h z : ℝ) : ℝ := h * max (z / P - g) 0

/-- Positive rate and positive finite horizon put the rising fraction
strictly between zero and one. These are the comparison's time holds. -/
theorem rise_bounds {ν H : ℝ} (hν : 0 < ν) (hH : 0 < H) :
    0 < rise ν H ∧ rise ν H < 1 := by
  have he : Real.exp (-ν * H) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hp := Real.exp_pos (-ν * H)
  unfold rise
  constructor <;> linarith

/-- RM1.7 solves the original held-target reference from zero. The
reference is not asserted to be the actual noisy mean. -/
theorem activity_reference (ν H g P z : ℝ) :
    referenceActivity ν (max (z / P - g) 0) 0 H = activity g P (rise ν H) z := by
  unfold referenceActivity activity rise
  ring

/-- RM1.7: awareness at a positive bar is exactly the inclusive upper
pool cutoff. The offset is nonnegative and both divisors are positive. -/
theorem awareness_iff {g P h z α : ℝ} (hg : 0 ≤ g) (hP : 0 < P)
    (hh : 0 < h) (hα : 0 < α) :
    α ≤ activity g P h z ↔ P ≤ z / (g + α / h) := by
  have hθ : 0 < g + α / h := add_pos_of_nonneg_of_pos hg (div_pos hα hh)
  have ha : α / h ≤ max (z / P - g) 0 ↔ α / h ≤ z / P - g := by
    rw [le_max_iff]
    exact or_iff_left (not_le_of_gt (div_pos hα hh))
  rw [activity, mul_comm h, ← div_le_iff₀ hh, ha, le_sub_iff_add_le,
    le_div_iff₀ hP, le_div_iff₀ hθ]
  ring_nf

/-- RM1.7: the awareness cutoff's exact derivative with respect to its
bar, at any nonzero rising fraction and nonzero cutoff denominator. -/
theorem cutoff_derivative {g h z α : ℝ} (hh : h ≠ 0) (hθ : g + α / h ≠ 0) :
    HasDerivAt (fun a : ℝ ↦ z / (g + a / h))
      (-z / (h * (g + α / h) ^ 2)) α := by
  have hd := (hasDerivAt_const α z).div
    (((hasDerivAt_id α).div_const h).const_add g) hθ
  convert hd using 1
  · rfl
  · simp only [id_eq]
    field_simp
    ring

/-- RM1.8's strict lower endpoint; an empty negative annotation has
endpoint minus infinity. This is a finite maximum in the extended reals. -/
def lower {Q : Type*} (battery : Finset Q) (desired : Q → Bool) (cutoff : Q → ℝ) : EReal := by
  classical
  exact (battery.filter (fun q ↦ desired q = false)).sup (fun q ↦ (cutoff q : EReal))

/-- RM1.8's inclusive upper endpoint; an empty positive annotation has
endpoint plus infinity. This is a finite minimum in the extended reals. -/
def upper {Q : Type*} (battery : Finset Q) (desired : Q → Bool) (cutoff : Q → ℝ) : EReal := by
  classical
  exact (battery.filter (fun q ↦ desired q = true)).inf (fun q ↦ (cutoff q : EReal))

/-- RM1.8: the entire finite annotated comparison is one interval,
strict at its negative endpoint and inclusive at its positive endpoint.
An empty annotation side keeps its infinite endpoint. -/
theorem annotated_interval_iff {Q : Type*} (battery : Finset Q) (desired : Q → Bool)
    (cutoff : Q → ℝ) (L : ℝ) :
    (∀ q ∈ battery, (L ≤ cutoff q ↔ desired q = true)) ↔
      lower battery desired cutoff < (L : EReal) ∧ (L : EReal) ≤ upper battery desired cutoff := by
  classical
  rw [lower, upper, Finset.sup_lt_iff (by simp), Finset.le_inf_iff]
  simp only [Finset.mem_filter, and_imp, EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]
  constructor
  · intro h
    constructor
    · intro q hq hd
      exact lt_of_not_ge (fun hle ↦ by simpa [hd] using (h q hq).mp hle)
    · intro q hq hd
      exact (h q hq).mpr hd
  · rintro ⟨hn,hp⟩ q hq
    cases hd : desired q with
    | false => simp only [Bool.false_eq_true, iff_false]; exact not_le.mpr (hn q hq hd)
    | true => simp only [iff_true]; exact hp q hq hd

/-- RM1.8 on actual comparison supports and the declared extra-load
line. Nonnegative extra load is part of the region, not a changed endpoint. -/
theorem awareness_region_iff {Q : Type*} (battery : Finset Q) (desired : Q → Bool)
    (z base h : Q → ℝ) {g α L : ℝ} (hg : 0 ≤ g) (hα : 0 < α)
    (hh : ∀ q ∈ battery, 0 < h q) (hP : ∀ q ∈ battery, 0 < base q + L) :
    (0 ≤ L ∧ ∀ q ∈ battery,
      (α ≤ activity g (base q + L) (h q) (z q) ↔ desired q = true)) ↔
    (0 ≤ L ∧ lower battery desired (fun q ↦ z q / (g + α / h q) - base q) < (L : EReal) ∧
      (L : EReal) ≤ upper battery desired (fun q ↦ z q / (g + α / h q) - base q)) := by
  apply and_congr_right fun _ ↦ ?_
  rw [← annotated_interval_iff]
  apply forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
  rw [awareness_iff hg (hP q hq) (hh q hq) hα]
  exact iff_congr (by constructor <;> intro hl <;> linarith :
    base q + L ≤ z q / (g + α / h q) ↔
      L ≤ z q / (g + α / h q) - base q) Iff.rfl

/-- A positive comparison activity is exactly its positive-branch
support equation. This is the algebra used for finite frequency calibration. -/
theorem activity_eq_iff {g P h z y : ℝ} (hP : 0 < P) (hh : 0 < h) (hy : 0 < y) :
    activity g P h z = y ↔ z = P * (g + y / h) := by
  have hyh : 0 < y / h := div_pos hy hh
  have hm : max (z / P - g) 0 = y / h ↔ z / P - g = y / h := by
    constructor
    · intro he
      have ha : 0 < z / P - g := by
        by_contra hn
        rw [max_eq_right (le_of_not_gt hn)] at he
        linarith
      simpa only [max_eq_left ha.le] using he
    · intro he
      rw [he, max_eq_left hyh.le]
  have he : h * max (z / P - g) 0 = y ↔ max (z / P - g) 0 = y / h := by
    rw [eq_div_iff hh.ne']
    exact (mul_comm h _ ▸ Iff.rfl)
  rw [activity, he, hm, sub_eq_iff_eq_add, div_eq_iff hP.ne']
  ring_nf

/-- A zero-probability atom remains on the clipped branch exactly
when its support is at most g times the complete positive pool. -/
theorem activity_zero_iff {g P h z : ℝ} (hP : 0 < P) (hh : 0 < h) :
    activity g P h z = 0 ↔ z ≤ g * P := by
  simp only [activity, mul_eq_zero, hh.ne', false_or, max_eq_right_iff, sub_nonpos]
  exact div_le_iff₀ hP

/-- RM1.9, both directions, for the positive atoms and the complete
residual load. Frequencies are positive and normalized; g is fixed,
the finite rise and unit are positive, and P includes every residual port. -/
theorem positive_calibration_iff {C : Type*} [Fintype C]
    (p z : C → ℝ) {g P h χ L : ℝ} (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hP : 0 < P) (hh : 0 < h) (hχ : 0 < χ) (hL : 0 < L)
    (total : P = L + ∑ i, z i) :
    (∀ i, activity g P h (z i) / χ = p i) ↔
      (Fintype.card C : ℝ) * g + χ / h < 1 ∧
      P = L / (1 - (Fintype.card C : ℝ) * g - χ / h) ∧
      ∀ i, z i = L * (g + χ * p i / h) /
        (1 - (Fintype.card C : ℝ) * g - χ / h) := by
  have hi (i : C) : activity g P h (z i) / χ = p i ↔
      z i = P * (g + χ * p i / h) := by
    rw [div_eq_iff hχ.ne', mul_comm (p i) χ]
    exact activity_eq_iff hP hh (mul_pos hχ (hp i))
  constructor
  · intro hc
    have hz := fun i ↦ (hi i).mp (hc i)
    have hz' : ∀ i, z i = P * (g + (χ / h) * p i) := by
      intro i
      rw [hz i]
      ring
    obtain ⟨hcap,hpool⟩ := SupportRead.positive_calibration_pool hL hP p z hs hz' total
    refine ⟨by linarith, hpool, fun i ↦ ?_⟩
    rw [hz i, hpool]
    ring
  · rintro ⟨_,hpool,hz⟩ i
    apply (hi i).mpr
    rw [hz i, hpool]
    ring

/-- On a positive branch the clipping disappears; the full pool remains. -/
theorem activity_positive_branch {g P h z : ℝ} (hP : 0 < P) (hz : g * P ≤ z) :
    activity g P h z = h * (z / P - g) := by
  rw [activity, max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hP).mpr hz))]

/-- RM1.9's normalization region, under the stated positive-atom hold. -/
theorem normalization_iff {C : Type*} [Fintype C] (z : C → ℝ)
    {g P h χ : ℝ} (hg : 0 ≤ g) (hP : 0 < P) (hh : 0 < h) (hχ : 0 < χ)
    (active : ∀ i, g * P ≤ z i) :
    (∑ i, activity g P h (z i)) = χ ↔
      P = (∑ i, z i) / ((Fintype.card C : ℝ) * g + χ / h) := by
  have hθ : 0 < (Fintype.card C : ℝ) * g + χ / h :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hg) (div_pos hχ hh)
  simp_rw [activity_positive_branch hP (active _)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [eq_div_iff hθ.ne']
  field_simp
  constructor <;> intro he <;> nlinarith

/-- RM1.9's named-union identity on the positive branches, including
the empty union if its stated branch holds. The unit cancels. -/
theorem named_union_iff {C : Type*} (S : Finset C) (z : C → ℝ)
    {g P h named : ℝ} (hP : 0 < P) (hh : h ≠ 0)
    (active : ∀ i ∈ S, g * P ≤ z i) (hnamed : g * P ≤ named) :
    activity g P h named = ∑ i ∈ S, activity g P h (z i) ↔
      named = (∑ i ∈ S, z i) - ((S.card : ℝ) - 1) * g * P := by
  rw [activity_positive_branch hP hnamed]
  simp_rw [Finset.sum_congr rfl (fun i hi ↦ activity_positive_branch hP (active i hi)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_right_inj' hh]
  field_simp
  constructor <;> intro he <;> nlinarith

/-- The nonnegative upper activity test includes the clipped branch. -/
theorem activity_le_iff {g P h z y : ℝ} (hg : 0 < g) (hP : 0 < P)
    (hh : 0 < h) (hy : 0 ≤ y) :
    activity g P h z ≤ y ↔ z / (g + y / h) ≤ P := by
  have hθ : 0 < g + y / h := add_pos_of_pos_of_nonneg hg (div_nonneg hy hh.le)
  rw [activity, mul_comm h, ← le_div_iff₀ hh, max_le_iff]
  rw [and_iff_left (div_nonneg hy hh.le), sub_le_iff_le_add, div_le_iff₀ hP,
    div_le_iff₀ hθ]
  ring_nf

/-- RM1.10's full tolerance interval. When the frequency is at most
the tolerance there is no upper-pool constraint. Equality is retained. -/
theorem tolerance_iff {g P h z χ p ε : ℝ} (hg : 0 < g) (hP : 0 < P)
    (hh : 0 < h) (hχ : 0 < χ) (hp : 0 ≤ p) (hε : 0 ≤ ε) :
    |activity g P h z / χ - p| ≤ ε ↔
      z / (g + χ * (p + ε) / h) ≤ P ∧
      (ε < p → P ≤ z / (g + χ * (p - ε) / h)) := by
  have hx : 0 ≤ activity g P h z / χ :=
    div_nonneg (mul_nonneg hh.le (le_max_right _ _)) hχ.le
  rw [abs_le]
  have hu : activity g P h z / χ - p ≤ ε ↔
      z / (g + χ * (p + ε) / h) ≤ P := by
    rw [sub_le_iff_le_add, div_le_iff₀ hχ]
    convert activity_le_iff hg hP hh (mul_nonneg hχ.le (add_nonneg hp hε)) using 1
    ring_nf
  have hl : -ε ≤ activity g P h z / χ - p ↔
      (ε < p → P ≤ z / (g + χ * (p - ε) / h)) := by
    by_cases he : ε < p
    · simp only [he, true_implies]
      rw [le_sub_iff_add_le, le_div_iff₀ hχ]
      convert awareness_iff hg.le hP hh (mul_pos hχ (sub_pos.mpr he)) using 1
      ring_nf
    · simp only [he, false_implies, iff_true]
      linarith [le_of_not_gt he]
  rw [hu, hl, and_comm]

/-- RM1.10: one positive calibrated atom fixes the pool, so the exact
region for any nonempty positive atom family has at most one point. -/
theorem exact_pool {g P h z χ p : ℝ} (hg : 0 ≤ g) (hP : 0 < P)
    (hh : 0 < h) (hχ : 0 < χ) (hp : 0 < p) :
    activity g P h z / χ = p ↔ P = z / (g + χ * p / h) := by
  have hθ := add_pos_of_nonneg_of_pos hg (div_pos (mul_pos hχ hp) hh)
  rw [div_eq_iff hχ.ne', mul_comm p χ, activity_eq_iff hP hh (mul_pos hχ hp),
    eq_div_iff hθ.ne']
  exact eq_comm

/-- RM1.11's affine pair margin, before any clipping. -/
def raceMargin (g P zi zj bi bj : ℝ) : ℝ := bj * zi - bi * zj - g * P * (bj - bi)

/-- The active-rival condition uses the complete pool. -/
theorem active_iff {g P z : ℝ} (hg : 0 < g) (hP : 0 < P) :
    0 < max (z / P - g) 0 ↔ P < z / g := by
  rw [lt_max_iff]
  simp only [lt_self_iff_false, or_false, sub_pos]
  rw [lt_div_iff₀ hP, lt_div_iff₀ hg]
  ring_nf

/-- The pair margin is precisely the cross-product of the two
positive targets, multiplied by the positive complete pool. -/
theorem raceMargin_target {g P zi zj bi bj : ℝ} (hP : 0 < P)
    (hi : g * P ≤ zi) (hj : g * P ≤ zj) :
    raceMargin g P zi zj bi bj =
      P * (bj * max (zi / P - g) 0 - bi * max (zj / P - g) 0) := by
  rw [max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hP).mpr hi)),
    max_eq_left (sub_nonneg.mpr ((le_div_iff₀ hP).mpr hj))]
  unfold raceMargin
  field_simp
  ring

/-- RM1.11, both directions, including finite deadlines, inactive
rivals and the fixed native priority at equal hit times. -/
theorem winner_region_iff {N : ℕ} (z need : Fin N → ℝ) {g P ν H : ℝ}
    (hg : 0 < g) (hP : 0 < P) (hν : 0 < ν) (hH : 0 < H)
    (hn : ∀ i, 0 < need i) (i : Fin N) :
    (∃ t ≤ H, FirstAt (fun j ↦ referenceActivity ν (max (z j / P - g) 0) 0)
      need t i) ↔
      P ≤ z i / (g + need i / rise ν H) ∧ P < z i / g ∧
      ∀ j, P < z j / g →
        0 ≤ raceMargin g P (z i) (z j) (need i) (need j) ∧
        (raceMargin g P (z i) (z j) (need i) (need j) = 0 → i ≤ j) := by
  rw [Choice.held_first_iff _ _ hν hH.le hn]
  simp_rw [activity_reference]
  have hh := (rise_bounds hν hH).1
  rw [awareness_iff hg.le hP hh (hn i)]
  have hi (hd : P ≤ z i / (g + need i / rise ν H)) : g * P < z i := by
    have hp := (le_div_iff₀ (add_pos hg (div_pos (hn i) hh))).mp hd
    have hpos := mul_pos hP (div_pos (hn i) hh)
    nlinarith
  constructor
  · rintro ⟨hd,hpair⟩
    refine ⟨hd, (lt_div_iff₀ hg).mpr (by nlinarith [hi hd]), fun j hj ↦ ?_⟩
    have hj' := (active_iff hg hP).mpr hj
    have hm := raceMargin_target (zi := z i) (zj := z j) (bi := need i) (bj := need j) hP
      (hi hd).le (by nlinarith [(lt_div_iff₀ hg).mp hj])
    obtain ⟨hle,heq⟩ := hpair j hj'
    refine ⟨by nlinarith, fun he ↦ heq (by nlinarith)⟩
  · rintro ⟨hd,_,hpair⟩
    refine ⟨hd, fun j hj ↦ ?_⟩
    have hj' := (active_iff hg hP).mp hj
    have hm := raceMargin_target (zi := z i) (zj := z j) (bi := need i) (bj := need j) hP
      (hi hd).le (by nlinarith [(lt_div_iff₀ hg).mp hj'])
    obtain ⟨hle,heq⟩ := hpair j hj'
    exact ⟨by nlinarith, fun he ↦ heq (by nlinarith)⟩

/-- Weak pair clearance plus the equality priority is equivalent to
strict clearance against every higher-priority rival. -/
theorem priority_margin_iff {N : ℕ} (i j : Fin N) (D : ℝ) :
    (0 ≤ D ∧ (D = 0 → i ≤ j)) ↔ (0 ≤ D ∧ (j < i → 0 < D)) := by
  constructor
  · rintro ⟨h,he⟩
    exact ⟨h, fun hj ↦ lt_of_le_of_ne h (fun hz ↦ (not_le.mpr hj) (he hz.symm))⟩
  · rintro ⟨h,hs⟩
    exact ⟨h, fun hz ↦ le_of_not_gt (fun hj ↦ by simpa [hz] using hs hj)⟩

/-- RM1.11's logarithmic hit time from zero is the existing native
comparison passage time; it is used only below its target. -/
theorem hit_time (ν T b : ℝ) : passageTime ν T 0 b = ν⁻¹ * Real.log (T / (T - b)) := by
  simp [passageTime, div_eq_mul_inv, mul_comm]

/-- RM1.11: raising a positive reachable requirement strictly delays
the held comparison's hit. -/
theorem hit_time_strict {ν T b c : ℝ} (hν : 0 < ν) (hb : 0 < b)
    (hbc : b < c) (hc : c < T) :
    passageTime ν T 0 b < passageTime ν T 0 c := by
  have hbT := hbc.trans hc
  have hT := hb.trans hbT
  apply lt_of_not_ge
  intro hle
  have hf := (passageTime_le_iff_fraction hν (hb.trans hbc) hc hb hbT).mp hle
  simp only [climbFraction, sub_zero] at hf
  exact (not_le.mpr hbc) ((div_le_div_iff_of_pos_right hT).mp hf)

/-- RM1.12's pair boundary, when requirements differ. -/
theorem race_boundary_iff {g P zi zj bi bj : ℝ} (hg : g ≠ 0) (hb : bj ≠ bi) :
    raceMargin g P zi zj bi bj = 0 ↔ P = (bj * zi - bi * zj) / (g * (bj - bi)) := by
  rw [eq_div_iff (mul_ne_zero hg (sub_ne_zero.mpr hb))]
  unfold raceMargin
  constructor <;> intro he <;> nlinarith

/-- RM1.12's boundary orientation. -/
theorem race_derivative (g P zi zj bi bj : ℝ) :
    HasDerivAt (fun q ↦ raceMargin g q zi zj bi bj) (-g * (bj - bi)) P := by
  convert (hasDerivAt_const P (bj * zi - bi * zj)).sub
    (((hasDerivAt_id P).const_mul g).mul_const (bj - bi)) using 1
  · rfl
  · ring

/-- RM1.12: equal requirements remove all dependence on the pool. -/
theorem equal_requirement (g P zi zj b : ℝ) : raceMargin g P zi zj b b = b * (zi - zj) := by
  unfold raceMargin
  ring

section Pure
variable {A C : Type*} [Fintype A] [Fintype C]

/-- The deterministic comparison's point mass, with its declared label. -/
def point {X : Type*} (a x : X) : ℝ := by
  classical
  exact if x = a then 1 else 0

omit [Fintype C] in
/-- Repeating a deterministic profile gives exactly the product of
its point marginals; no independence hypothesis is supplied. -/
theorem point_product (a s : A → C) : point a s = ∏ i, point (a i) (s i) := by
  classical
  by_cases he : s = a
  · subst s
    simp [point]
  · obtain ⟨j,hj⟩ : ∃ j, s j ≠ a j := by
      by_contra hh
      exact he (funext (fun j ↦ by simpa using not_exists.mp hh j))
    rw [point, ite_eq_right he, Finset.prod_eq_zero (Finset.mem_univ j)]
    simp [point, hj]

/-- The actual payoff calculation for a deterministic comparison
profile is its declared pure-deviation payoff. -/
theorem point_gamePayoff [DecidableEq A] (a : A → C)
    (u : A → (A → C) → ℝ) (i : A) (d : C) :
    Games.gamePayoff (fun j ↦ point (a j)) u i d = u i (Function.update a i d) := by
  classical
  simp_rw [Games.gamePayoff, ← point_product a]
  simp [point]

/-- RM1.13: the computed product point mass passes all mixed
deviation tests exactly when its pure profile is Nash. -/
theorem point_nash_iff [DecidableEq A] (a : A → C) (u : A → (A → C) → ℝ) :
    Games.NashTest (point a) (fun j ↦ point (a j))
      (Games.gamePayoff (fun j ↦ point (a j)) u) ↔
      ∀ i d, u i (Function.update a i d) ≤ u i a := by
  classical
  have hprod : Games.ProductLaw (point a) (fun j ↦ point (a j)) := point_product a
  simp only [Games.NashTest, hprod, true_and, FiniteDecision.bestReply_iff,
    point_gamePayoff, FiniteDecision.mean]
  simp [point, Function.update_eq_self]

/-- RM1.13's exact region identity. W are the per-act winner sets
computed by RM1.11, and the law inside the region is constructed as
the repeated deterministic profile. Empty pure-equilibrium sets remain empty. -/
theorem repeated_nash_region [DecidableEq A] (W : A → C → Set ℝ)
    (u : A → (A → C) → ℝ) :
    {P : A → ℝ | ∃ a : A → C, (∀ j, P j ∈ W j (a j)) ∧
      Games.NashTest (point a) (fun j ↦ point (a j))
        (Games.gamePayoff (fun j ↦ point (a j)) u)} =
    ⋃ a ∈ {a : A → C | ∀ i d, u i (Function.update a i d) ≤ u i a},
      Set.pi Set.univ (fun j ↦ W j (a j)) := by
  ext P
  simp only [mem_ofPred_eq, point_nash_iff, mem_iUnion, mem_pi, mem_univ, forall_const]
  constructor
  · rintro ⟨a,hw,hne⟩
    exact ⟨a,hne,hw⟩
  · rintro ⟨a,hne,hw⟩
    exact ⟨a,hw,hne⟩

end Pure

/-- UO1.14's explicit common-error inner region, on the same native
search. The independently bounded score error covers every time and
every output; the intended raised hit and all active rival gaps are strict. -/
theorem inner_region {N : ℕ} (mask : Fin N → Bool) (bar ν H E g P : ℝ)
    (z need : Fin N → ℝ) (score : ℝ → Fin N → ℝ)
    (S : NativeSearch (fun t i ↦ if mask i then score t i - bar else -1) score 0 H)
    (hg : 0 < g) (hP : 0 < P) (hν : 0 < ν) (hH : 0 < H)
    (hE : 0 ≤ E) (hn : ∀ j, E < need j)
    (enclosure : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |score t j - (activity g P (rise ν t) (z j) + bar - need j)| ≤ E)
    (w : Fin N) (hw : mask w = true)
    (deadline : need w + E < activity g P (rise ν H) (z w))
    (pairs : ∀ j, j ≠ w → mask j = true → P < z j / g →
      (need w + E) * (z j / P - g) < (need j - E) * (z w / P - g)) :
    ∃ t ∈ Icc (0 : ℝ) H, S.event = some (t, w) := by
  have hTw : 0 < max (z w / P - g) 0 := by
    have hh := (rise_bounds hν hH).1
    unfold activity at deadline
    nlinarith [hn w]
  have hwz : 0 < z w / P - g := by simpa only [lt_max_iff, lt_self_iff_false, or_false] using hTw
  apply native_finite_inner mask bar ν H E (fun j ↦ max (z j / P - g) 0) need score S
    hν hH.le hE hn (by simpa only [activity_reference] using enclosure) w hw
    (by simpa only [activity_reference] using deadline.le)
  intro j hj hm ht
  have hjz : 0 < z j / P - g := by simpa only [lt_max_iff, lt_self_iff_false, or_false] using ht
  rw [max_eq_left hjz.le, max_eq_left hwz.le]
  exact pairs j hj hm ((active_iff hg hP).mp ht)

/-- UO1.14's inactive rival cannot reach any positive lowered bar. -/
theorem inactive_below {ν H b E : ℝ} (h : E < b) :
    referenceActivity ν 0 0 H < b - E := by
  simp only [referenceActivity, sub_self, zero_mul, add_zero]
  linarith

/-- RM1.14's exact finite target variation before clipping. Finite
changes retain the changed denominator, unlike the tangent formula. -/
theorem target_change {P z other dz do' g dg : ℝ}
    (hP : P ≠ 0) (hP' : P + dz + do' ≠ 0) (total : P = z + other) :
    ((z + dz) / (P + dz + do') - (g + dg)) - (z / P - g) =
      (other * dz - z * do') / (P * (P + dz + do')) - dg := by
  subst P
  field_simp
  ring

/-- RM1.14's exact finite margin variation. Simultaneous changes of
the requirement and pool retain their product term. -/
theorem margin_change (P z dz do' θ dθ : ℝ) :
    (z + dz - (θ + dθ) * (P + dz + do')) - (z - θ * P) =
      (1 - θ) * dz - θ * do' - P * dθ - dθ * (dz + do') := by ring

/-- RM1.14's derivative of the unclipped share minus offset. Here
other is the floor plus every rival support, and all derivatives are
deterministic variations of the arguments. -/
theorem target_derivative {z other g : ℝ → ℝ} {dz do' dg t : ℝ}
    (hz : HasDerivAt z dz t) (ho : HasDerivAt other do' t) (hg : HasDerivAt g dg t)
    (hP : z t + other t ≠ 0) :
    HasDerivAt (fun s ↦ z s / (z s + other s) - g s)
      ((other t * dz - z t * do') / (z t + other t)^2 - dg) t := by
  convert (hz.div (hz.add ho) hP).sub hg using 1
  dsimp
  congr 1
  ring

/-- RM1.14's derivative of the full margin. -/
theorem margin_derivative {z other θ : ℝ → ℝ} {dz do' dθ t : ℝ}
    (hz : HasDerivAt z dz t) (ho : HasDerivAt other do' t) (hθ : HasDerivAt θ dθ t) :
    HasDerivAt (fun s ↦ z s - θ s * (z s + other s))
      ((1 - θ t) * dz - θ t * do' - (z t + other t) * dθ) t := by
  convert hz.sub (hθ.mul (hz.add ho)) using 1
  dsimp
  ring

/-- The same derivative applies to the actual positive-part target
on every strictly positive branch, by its local equality to the raw share. -/
theorem clipped_target_derivative {z other g : ℝ → ℝ} {dz do' dg t : ℝ}
    (hz : HasDerivAt z dz t) (ho : HasDerivAt other do' t) (hg : HasDerivAt g dg t)
    (hP : z t + other t ≠ 0) (active : 0 < z t / (z t + other t) - g t) :
    HasDerivAt (fun s ↦ max (z s / (z s + other s) - g s) 0)
      ((other t * dz - z t * do') / (z t + other t)^2 - dg) t := by
  have hd := target_derivative hz ho hg hP
  apply hd.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds active)] with s hs
  exact max_eq_left hs.le

end
end MindFormal.A640Standards.HeldPool
