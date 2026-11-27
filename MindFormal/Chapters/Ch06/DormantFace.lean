import MindFormal.Run.ReferenceConvolution
import MindFormal.Example.DormantGroups
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.13 paragraph 6: the dormant face. A set of contents whose activities, traces, values and incoming
links from outside are all zero, with no world input and no focus on them, has zero complete drift
in every one of those coordinates whatever the rest of the state is: no drive, no residue, no
incoming prediction, so I's target is zero, both II writers vanish, III's presence factor vanishes
and D4 holds. On a verified continuing reference that starts on this face, receives no input there
and attends a content only while it is aware, the face is therefore invariant with every writer,
trace and value equation retained: the reflected integral equation gives each owned coordinate at
most twice its integrated drift, the drift is at most a Lipschitz constant times the distance from
the face, and Grönwall's bound closes at zero. Every member of the set then has zero complete target
at every time.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 11.13: the coordinates a set of contents owns: each member's activity, traces and values, and
its incoming links from contents outside the set (the links within the set are not owned). -/
def ownedBy (Z : Finset (Fin N)) : CoordinateIndex (Fin N) n T Λ → Bool
  | .inl (k, l) => decide (k ∈ Z ∧ l ∉ Z)
  | .inr (.inl k) => decide (k ∈ Z)
  | .inr (.inr (.inl (k, _, _))) => decide (k ∈ Z)
  | .inr (.inr (.inr (k, _))) => decide (k ∈ Z)

/-- 11.13: a state with every coordinate the set owns set to zero. -/
def faceZero (Z : Finset (Fin N)) (s : MindState (Fin N) n T Λ) : MindState (Fin N) n T Λ :=
  fun c ↦ if ownedBy Z c then 0 else s c

theorem faceZero_norm_le (Z : Finset (Fin N)) (s : MindState (Fin N) n T Λ) :
    ‖faceZero Z s‖ ≤ ‖s‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr fun c ↦ ?_
  unfold faceZero
  split_ifs
  · simp
  · exact norm_le_pi_norm s c

theorem faceZero_dist (Z : Finset (Fin N)) (s : MindState (Fin N) n T Λ)
    (c : CoordinateIndex (Fin N) n T Λ) (hc : ownedBy Z c = true) :
    |s c| ≤ ‖s - faceZero Z s‖ := by
  have h := norm_le_pi_norm (s - faceZero Z s) c
  simpa [faceZero, hc, Real.norm_eq_abs] using h

omit [Fintype T] [Fintype Λ] in
/-- 11.13 paragraph 6: a member of the set has zero transformed input, hence zero complete target,
at any state whose owned coordinates are zero, under an input and focus zero on the set. -/
theorem assembledInputs_faceZero (d : MindDriftData (Fin N) n T Λ) (hdrive : d.drive 0 0 0 = 0)
    (hres : d.residue 0 = 0) (Z : Finset (Fin N)) (u q : Fin N → ℝ) (hu : ∀ k ∈ Z, u k = 0)
    (hq : ∀ k ∈ Z, q k = 0) (s : MindState (Fin N) n T Λ) (k : Fin N) (hk : k ∈ Z) :
    assembledInputs d u q (faceZero Z s) k = 0 ∧
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d u q (faceZero Z s)) k = 0 := by
  have hv : mindValue (faceZero Z s) k = 0 := by
    funext b a; simp [mindValue, faceZero, ownedBy, hk]
  have hr : mindTrace (faceZero Z s) k = 0 := by
    funext l; simp [mindTrace, faceZero, ownedBy, hk]
  have hpred : ∑ l, mindRelation (faceZero Z s) k l * mindActivity (faceZero Z s) l = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      by_cases hl : l ∈ Z <;> simp [mindRelation, mindActivity, faceZero, ownedBy, hk, hl]
  have hJ : assembledInputs d u q (faceZero Z s) k = 0 := by
    simp only [assembledInputs, rawInput]
    rw [hu k hk, hq k hk, hv, hdrive, hr, hres, hpred]
    simp [d.transform.zero_of_nonpos]
  refine ⟨hJ, ?_⟩
  simp only [normalizedTarget, hJ, zero_div, zero_sub]
  exact max_eq_right (by linarith [d.activity.g_pos])

omit [Fintype T] in
/-- 11.13 paragraph 6: THE FACE'S DRIFT VANISHES. If the drive at zero input, zero focus and zero
value is zero, the residue and the presence vanish at zero traces, then at any state whose owned
coordinates are zero, under an input and focus zero on the set, every owned coordinate of the
complete drift (I, both II writers, III and D4) is zero. -/
theorem assembledDrift_faceZero (d : MindDriftData (Fin N) n T Λ) (hdrive : d.drive 0 0 0 = 0)
    (hres : d.residue 0 = 0) (hpres : d.presence 0 = 0) (Z : Finset (Fin N))
    (u q : Fin N → ℝ) (hu : ∀ k ∈ Z, u k = 0) (hq : ∀ k ∈ Z, q k = 0)
    (s : MindState (Fin N) n T Λ) (c : CoordinateIndex (Fin N) n T Λ)
    (hc : ownedBy Z c = true) :
    assembledDrift d u q (faceZero Z s) c = 0 := by
  have hv (k : Fin N) (hk : k ∈ Z) : mindValue (faceZero Z s) k = 0 := by
    funext b a; simp [mindValue, faceZero, ownedBy, hk]
  have hr (k : Fin N) (hk : k ∈ Z) : mindTrace (faceZero Z s) k = 0 := by
    funext l; simp [mindTrace, faceZero, ownedBy, hk]
  have hpred (k : Fin N) (hk : k ∈ Z) :
      ∑ l, mindRelation (faceZero Z s) k l * mindActivity (faceZero Z s) l = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by
      by_cases hl : l ∈ Z <;> simp [mindRelation, mindActivity, faceZero, ownedBy, hk, hl]
  have hx (k : Fin N) (hk : k ∈ Z) : mindActivity (faceZero Z s) k = 0 := by
    simp [mindActivity, faceZero, ownedBy, hk]
  rcases c with ⟨k, j⟩ | k | ⟨k, b, a⟩ | ⟨k, l⟩
  · have hk : k ∈ Z := by simp only [ownedBy, decide_eq_true_eq] at hc; exact hc.1
    simp only [assembledDrift, Sum.elim_inl]
    rw [hu k hk, hq k hk, hv k hk, hdrive, hpred k hk, hx k hk]
    ring
  · have hk : k ∈ Z := by simpa [ownedBy] using hc
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
    rw [(assembledInputs_faceZero d hdrive hres Z u q hu hq s k hk).2, hx k hk]
    ring
  · have hk : k ∈ Z := by simpa [ownedBy] using hc
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
    rw [hr k hk, hpres]
    ring
  · have hk : k ∈ Z := by simpa [ownedBy] using hc
    simp only [assembledDrift, Sum.elim_inr]
    have h1 : mindActivity (faceZero Z s) k = 0 := hx k hk
    have h2 : mindTrace (faceZero Z s) k l = 0 := by rw [hr k hk]; rfl
    rw [h1, h2]
    ring

/-- 11.13: a nonnegative continuous function bounded by a constant times its own integral from
zero vanishes. -/
theorem eq_zero_of_le_integral {φ : ℝ → ℝ} {C b : ℝ} (hc : Continuous φ)
    (h0 : ∀ t, 0 ≤ φ t) (hφ : ∀ t ∈ Icc 0 b, φ t ≤ C * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Icc 0 b, φ t = 0 := by
  let Φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φ s
  have hΦc : ContinuousOn Φ (Icc 0 b) :=
    (intervalIntegral.continuous_primitive (fun _ _ ↦ hc.intervalIntegrable _ _) 0).continuousOn
  have hΦd : ∀ x ∈ Ico 0 b, HasDerivWithinAt Φ (φ x) (Ici x) x := fun x _ ↦
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivWithinAt
  have hΦ0 : ∀ t ∈ Icc 0 b, 0 ≤ Φ t := fun t ht ↦
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ h0 s
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := Φ) (f' := φ) (δ := 0) (K := C)
    (ε := 0) hΦc hΦd (by simp [Φ]) (fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x), Real.norm_eq_abs,
        abs_of_nonneg (hΦ0 x ⟨hx.1, hx.2.le⟩), add_zero]
      exact hφ x ⟨hx.1, hx.2.le⟩)
  intro t ht
  have hz : Φ t ≤ 0 := by
    have := hg t ht
    rw [gronwallBound_ε0_δ0, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hC : φ t ≤ C * Φ t := hφ t ht
  have hCn : C * Φ t ≤ 0 ∨ 0 ≤ C * Φ t := le_total _ _
  have hΦt : Φ t = 0 := le_antisymm hz (hΦ0 t ht)
  rw [hΦt, mul_zero] at hC
  exact le_antisymm hC (h0 t)

variable {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

/-- 11.13 paragraph 6, THE DORMANT FACE IS INVARIANT UP TO A TIME b. Let the drive vanish at zero
input, focus and value, and the residue and presence at zero traces. Let R be a verified continuing
reference (every writer, trace and value equation retained) whose start has every coordinate owned
by the set Z at zero, whose input is bounded by U and zero on Z, and whose focus, through a time
b ≤ H, is on a member of Z only while that member is aware (activity at least α > 0). Then at every
time of [0,b] every coordinate Z owns is zero, the focus on Z is zero, and every member of Z has
zero complete target. -/
theorem learningReference_dormant (R : LearningReference d H) (hd : PhysicalCoefficientRegularity d)
    (Z : Finset (Fin N)) {α U b : ℝ} (hα : 0 < α) (hU : 0 ≤ U) (hbH : b ≤ H)
    (hdrive : d.drive 0 0 0 = 0) (hres : d.residue 0 = 0) (hpres : d.presence 0 = 0)
    (hstart : ∀ c, ownedBy Z c = true → R.start.val c = 0)
    (hinput : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U)
    (hzero : ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ Z, R.input t k = 0)
    (hnative : ∀ t ∈ Icc 0 b, ∀ k ∈ Z, R.mode t k ≠ 0 →
      α ≤ mindActivity (R.path.IccExtend H.coe_nonneg t) k) :
    ∀ t ∈ Icc 0 b,
      (∀ c, ownedBy Z c = true → R.path.IccExtend H.coe_nonneg t c = 0) ∧
      ∀ k ∈ Z, R.mode t k = 0 ∧
        normalizedTarget d.activity.σ d.activity.g
          (assembledInputs d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)) k = 0 := by
  set X : ℝ → MindState (Fin N) n T Λ := fun t ↦ R.path.IccExtend H.coe_nonneg t with hX
  have hXc : Continuous X := (R.path.IccExtend H.coe_nonneg).continuous
  set B : ℝ := ‖R.path‖ with hB
  have hXB (t : ℝ) : ‖X t‖ ≤ B := by
    change ‖R.path (projIcc 0 (H : ℝ) H.coe_nonneg t)‖ ≤ ‖R.path‖
    exact R.path.norm_coe_le_norm _
  have hB0 : 0 ≤ B := norm_nonneg _
  set K : ℝ := (fullBoxLipschitz d hd U B : ℝ) with hK
  have hK0 : 0 ≤ K := (fullBoxLipschitz d hd U B).coe_nonneg
  set φ : ℝ → ℝ := fun t ↦ ‖X t - faceZero Z (X t)‖ with hφ
  have hfz : Continuous fun s : MindState (Fin N) n T Λ ↦ faceZero Z s := by
    unfold faceZero
    refine continuous_pi fun c ↦ ?_
    split_ifs
    · exact continuous_const
    · exact continuous_apply c
  have hφc : Continuous φ := (hXc.sub (hfz.comp hXc)).norm
  have hφ0 (t : ℝ) : 0 ≤ φ t := norm_nonneg _
  set F := learningForcing d H.coe_nonneg R.input R.mode R.path with hF
  -- the focus on Z is charged only when some member is aware
  have hbH' (t : ℝ) (ht : t ∈ Icc 0 b) : t ∈ Icc 0 (H : ℝ) := ⟨ht.1, ht.2.trans hbH⟩
  have hmode (t : ℝ) (ht : t ∈ Icc 0 b) :
      ‖R.mode t - fun k ↦ if k ∈ Z then 0 else R.mode t k‖ ≤ φ t / α := by
    refine (pi_norm_le_iff_of_nonneg (div_nonneg (hφ0 t) hα.le)).mpr fun k ↦ ?_
    simp only [Pi.sub_apply]
    by_cases hk : k ∈ Z
    · simp only [hk, ite_true, sub_zero]
      by_cases hq : R.mode t k = 0
      · rw [hq, norm_zero]; exact div_nonneg (hφ0 t) hα.le
      · have ha := hnative t ht k hk hq
        have hb : |R.mode t k| ≤ 1 := by
          rcases R.mode_binary t (hbH' t ht) k with h | h <;> simp_all
        have hx : mindActivity (X t) k ≤ φ t := by
          have := faceZero_dist Z (X t) (.inr (.inl k)) (by simp [ownedBy, hk])
          exact (le_abs_self _).trans this
        rw [Real.norm_eq_abs, le_div_iff₀ hα]
        nlinarith [abs_nonneg (R.mode t k)]
    · simp only [hk, ite_false, sub_self, norm_zero]
      exact div_nonneg (hφ0 t) hα.le
  -- each owned drift coordinate is at most K(1 + 1/α) times the distance from the face
  have hdrift (s : ℝ) (hsb : s ∈ Icc 0 b) (c : CoordinateIndex (Fin N) n T Λ)
      (hc : ownedBy Z c = true) : |F s c| ≤ K * (1 + 1/α) * φ s := by
    have hs := hbH' s hsb
    set q₀ : Fin N → ℝ := fun k ↦ if k ∈ Z then 0 else R.mode s k with hq₀
    have hz := assembledDrift_faceZero d hdrive hres hpres Z (R.input s) q₀
      (hzero s hs) (fun k hk ↦ by simp [hq₀, hk]) (X s) c hc
    have hq₀b : ∀ k, q₀ k ∈ ({0, 1} : Set ℝ) := fun k ↦ by
      by_cases hk : k ∈ Z
      · simp [hq₀, hk]
      · simpa [hq₀, hk] using R.mode_binary s hs k
    have hphys := (R.physical (projIcc 0 (H : ℝ) H.coe_nonneg s)).2
    have hdiff := physicalDrift_box_difference d hd hU hB0 (R.input s) (R.mode s) (R.input s) q₀
      (X s) (faceZero Z (X s)) (hinput s hs) (binary_array_norm _ (R.mode_binary s hs))
      (hXB s) (hinput s hs) (binary_array_norm _ hq₀b) ((faceZero_norm_le Z _).trans (hXB s))
      (R.input_nonnegative s hs) (R.input_nonnegative s hs) (R.mode_binary s hs) hq₀b
      hphys (fun k l ↦ by
        simp only [faceZero, mindTrace]
        split_ifs
        · exact le_rfl
        · exact hphys k l)
    rw [sub_self, norm_zero, zero_add] at hdiff
    have hFs : F s = assembledDrift d (R.input s) (R.mode s) (X s) := rfl
    have hc' : |F s c| ≤ ‖assembledDrift d (R.input s) (R.mode s) (X s) -
        assembledDrift d (R.input s) q₀ (faceZero Z (X s))‖ := by
      have := norm_le_pi_norm (assembledDrift d (R.input s) (R.mode s) (X s) -
        assembledDrift d (R.input s) q₀ (faceZero Z (X s))) c
      rw [Pi.sub_apply, hz, sub_zero, Real.norm_eq_abs, ← hFs] at this
      exact this
    have hm := hmode s hsb
    calc |F s c| ≤ K * (‖R.mode s - q₀‖ + φ s) := hc'.trans hdiff
      _ ≤ K * (φ s / α + φ s) := by gcongr
      _ = K * (1 + 1/α) * φ s := by field_simp; ring
  -- each owned coordinate is at most twice its integrated drift
  have hFi (c : CoordinateIndex (Fin N) n T Λ) :
      IntervalIntegrable (fun s ↦ F s c) volume 0 H :=
    ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CoordinateIndex (Fin N) n T Λ ↦ ℝ)
        c).integrable_comp R.integrable.1,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CoordinateIndex (Fin N) n T Λ ↦ ℝ)
        c).integrable_comp R.integrable.2⟩
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
      uIcc a b ⊆ uIcc (0 : ℝ) H := by
    rw [uIcc_of_le hab, uIcc_of_le H.coe_nonneg]; exact Icc_subset_Icc ha hb
  have hreach (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) (c : CoordinateIndex (Fin N) n T Λ)
      (hc : ownedBy Z c = true) : |X t c| ≤ 2 * ∫ s in (0 : ℝ)..t, |F s c| := by
    let τ : HorizonTime (H : ℝ) := ⟨t, ht⟩
    have hXt : X t = R.path τ := Set.IccExtend_val H.coe_nonneg R.path τ
    have hco := learningReference_coordinate R τ c
    rw [hstart c hc, zero_add] at hco
    have hint (a : ℝ) (ha : a ∈ Icc 0 t) :
        |∫ s in (0 : ℝ)..a, F s c| ≤ ∫ s in (0 : ℝ)..t, |F s c| := by
      refine (intervalIntegral.abs_integral_le_integral_abs ha.1).trans ?_
      have hi : IntervalIntegrable (fun s ↦ |F s c|) volume 0 t :=
        ((hFi c).abs).mono_set (hsub le_rfl ht.1 ht.2)
      have hia : IntervalIntegrable (fun s ↦ |F s c|) volume 0 a :=
        ((hFi c).abs).mono_set (hsub le_rfl ha.1 (ha.2.trans ht.2))
      have hiat : IntervalIntegrable (fun s ↦ |F s c|) volume a t :=
        ((hFi c).abs).mono_set (hsub ha.1 ha.2 ht.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals hia hiat]
      have : 0 ≤ ∫ s in a..t, |F s c| :=
        intervalIntegral.integral_nonneg ha.2 fun s _ ↦ abs_nonneg _
      linarith
    have hI0 : 0 ≤ ∫ s in (0 : ℝ)..t, |F s c| :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ abs_nonneg _
    have h1 := hint t ⟨ht.1, le_rfl⟩
    rw [hXt, hco]
    split_ifs with hfl
    · have hreg0 : 0 ≤ floorRegulator (pathCoordinate R.free c) τ :=
        (le_max_right _ _).trans (floorRegulator_ge _ ⟨0, le_rfl, H.coe_nonneg⟩ τ ht.1)
      have hreg : floorRegulator (pathCoordinate R.free c) τ ≤ ∫ s in (0 : ℝ)..t, |F s c| := by
        refine floorRegulator_le _ τ hI0 fun σ hσ ↦ ?_
        have hfree := learningReference_coordinate R σ c
        have hfr : pathCoordinate R.free c σ = ∫ s in (0 : ℝ)..(σ : ℝ), F s c := by
          have hi : IntervalIntegrable F volume 0 σ := R.integrable.mono_set
            (hsub le_rfl σ.property.1 σ.property.2)
          let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj c
          have hc' := proj.intervalIntegral_comp_comm hi
          change R.start.val c + (∫ s in (0 : ℝ)..(σ : ℝ), F s) c + 0 = _
          rw [hstart c hc, zero_add, add_zero]
          exact hc'.symm
        rw [hfr]
        have := hint σ ⟨σ.property.1, hσ⟩
        linarith [(abs_le.mp this).1]
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
    · rw [add_zero]; linarith
  -- the distance from the face satisfies the integral inequality, and vanishes
  set C : ℝ := 2 * (K * (1 + 1/α)) with hC
  have hineq (t : ℝ) (ht : t ∈ Icc 0 b) : φ t ≤ C * ∫ s in (0 : ℝ)..t, φ s := by
    have hφi : IntervalIntegrable φ volume 0 t := hφc.intervalIntegrable _ _
    have hR0 : 0 ≤ C * ∫ s in (0 : ℝ)..t, φ s := by
      have : 0 ≤ ∫ s in (0 : ℝ)..t, φ s := intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hφ0 s
      positivity
    refine (pi_norm_le_iff_of_nonneg hR0).mpr fun c ↦ ?_
    simp only [Pi.sub_apply, faceZero, Real.norm_eq_abs]
    split_ifs with hc
    · rw [sub_zero]
      refine (hreach t (hbH' t ht) c hc).trans ?_
      have hFa : IntervalIntegrable (fun s ↦ |F s c|) volume 0 t :=
        ((hFi c).abs).mono_set (hsub le_rfl ht.1 (ht.2.trans hbH))
      have hmono : ∫ s in (0 : ℝ)..t, |F s c| ≤ ∫ s in (0 : ℝ)..t, K * (1 + 1/α) * φ s :=
        intervalIntegral.integral_mono_on ht.1 hFa (hφi.const_mul _) fun s hs ↦
          hdrift s ⟨hs.1, hs.2.trans ht.2⟩ c hc
      rw [intervalIntegral.integral_const_mul] at hmono
      rw [hC]; nlinarith
    · simpa using hR0
  have hzero_φ := eq_zero_of_le_integral hφc hφ0 hineq
  intro t ht
  have howned (c : CoordinateIndex (Fin N) n T Λ) (hc : ownedBy Z c = true) : X t c = 0 := by
    have h := faceZero_dist Z (X t) c hc
    rw [show ‖X t - faceZero Z (X t)‖ = φ t from rfl, hzero_φ t ht] at h
    exact abs_nonpos_iff.mp h
  have hface : X t = faceZero Z (X t) := by
    funext c
    unfold faceZero
    split_ifs with hc
    · exact howned c hc
    · rfl
  have hq (k : Fin N) (hk : k ∈ Z) : R.mode t k = 0 := by
    by_contra hne
    have ha := hnative t ht k hk hne
    have h0 : mindActivity (X t) k = 0 := howned (.inr (.inl k)) (by simp [ownedBy, hk])
    change α ≤ mindActivity (X t) k at ha
    linarith
  refine ⟨howned, fun k hk ↦ ⟨hq k hk, ?_⟩⟩
  change normalizedTarget d.activity.σ d.activity.g
    (assembledInputs d (R.input t) (R.mode t) (X t)) k = 0
  rw [hface]
  exact (assembledInputs_faceZero d hdrive hres Z _ _ (hzero t (hbH' t ht)) hq (X t) k hk).2

/-- 11.13 paragraph 6, THE DORMANT FACE IS INVARIANT UNDER EVERY NATIVE CONTINUATION. As
`learningReference_dormant`, but the focus need only be native: a member of Z is attended at a
time t only if it was aware (activity at least α > 0) at some time s ≤ t, the time of the
qualifying selection that started the pulse. IV qualifies attention only on an aware content and
its pulse then persists for ρ whether or not the content stays aware, so every native
continuation meets this. Then at every time of [0,H] every coordinate Z owns is zero, the focus on Z
is zero and every member of Z has zero complete target. Proof: before the first time a member of
Z is aware no member is attended, so the face is zero up to that time by the theorem above, and
then no member is aware at it, a contradiction; so no member is ever aware or attended. -/
theorem learningReference_dormant_native (R : LearningReference d H)
    (hd : PhysicalCoefficientRegularity d) (Z : Finset (Fin N)) {α U : ℝ} (hα : 0 < α)
    (hU : 0 ≤ U) (hdrive : d.drive 0 0 0 = 0) (hres : d.residue 0 = 0) (hpres : d.presence 0 = 0)
    (hstart : ∀ c, ownedBy Z c = true → R.start.val c = 0)
    (hinput : ∀ t ∈ Icc 0 (H : ℝ), ‖R.input t‖ ≤ U)
    (hzero : ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ Z, R.input t k = 0)
    (hnative : ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ Z, R.mode t k ≠ 0 →
      ∃ s ∈ Icc 0 t, α ≤ mindActivity (R.path.IccExtend H.coe_nonneg s) k) :
    ∀ t ∈ Icc 0 (H : ℝ),
      (∀ c, ownedBy Z c = true → R.path.IccExtend H.coe_nonneg t c = 0) ∧
      ∀ k ∈ Z, R.mode t k = 0 ∧
        normalizedTarget d.activity.σ d.activity.g
          (assembledInputs d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)) k = 0 := by
  set X : ℝ → MindState (Fin N) n T Λ := fun t ↦ R.path.IccExtend H.coe_nonneg t with hX
  have hXc : Continuous X := (R.path.IccExtend H.coe_nonneg).continuous
  set A : Set ℝ := Icc 0 (H : ℝ) ∩ ⋃ k ∈ Z, {t | α ≤ mindActivity (X t) k} with hA
  have hAc : IsClosed A := by
    refine isClosed_Icc.inter (isClosed_biUnion_finset fun k _ ↦ ?_)
    exact isClosed_le continuous_const ((continuous_apply _).comp hXc)
  have hAempty : A = ∅ := by
    by_contra hne
    obtain ⟨t0, ht0⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hbdd : BddBelow A := ⟨0, fun t ht ↦ ht.1.1⟩
    set σ := sInf A with hσ
    have hσA : σ ∈ A := hAc.csInf_mem ⟨t0, ht0⟩ hbdd
    have hσle (t : ℝ) (ht : t ∈ A) : σ ≤ t := csInf_le hbdd ht
    have hσH : σ ≤ H := hσA.1.2
    have hold : ∀ t ∈ Icc 0 σ, ∀ k ∈ Z, R.mode t k ≠ 0 → α ≤ mindActivity (X t) k := by
      intro t ht k hk hq
      obtain ⟨s, hs, hsa⟩ := hnative t ⟨ht.1, ht.2.trans hσH⟩ k hk hq
      have hsA : s ∈ A := ⟨⟨hs.1, hs.2.trans (ht.2.trans hσH)⟩,
        Set.mem_biUnion hk hsa⟩
      have hst : s = t := le_antisymm hs.2 (ht.2.trans (hσle s hsA))
      rwa [← hst]
    have hface := learningReference_dormant R hd Z hα hU hσH hdrive hres hpres hstart hinput hzero
      hold σ ⟨hσA.1.1, le_rfl⟩
    obtain ⟨k, hk, hka⟩ := Set.mem_iUnion₂.mp hσA.2
    have h0 : mindActivity (X σ) k = 0 := hface.1 (.inr (.inl k)) (by simp [ownedBy, hk])
    change α ≤ mindActivity (X σ) k at hka
    linarith
  have hold : ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ Z, R.mode t k ≠ 0 → α ≤ mindActivity (X t) k := by
    intro t ht k hk hq
    obtain ⟨s, hs, hsa⟩ := hnative t ht k hk hq
    have hsA : s ∈ A := ⟨⟨hs.1, hs.2.trans ht.2⟩, Set.mem_biUnion hk hsa⟩
    rw [hAempty] at hsA
    exact absurd hsA (Set.notMem_empty s)
  exact learningReference_dormant R hd Z hα hU le_rfl hdrive hres hpres hstart hinput hzero hold

/-! The two-group member of 11.13 paragraph 6. -/

/-- 11.13: the two-group member's drift (the same for every start). -/
def dormantDrift (a : Fin 4) : MindDriftData (Fin 4) 1 (Fin 1) (Fin 1) :=
  (dormantRational a).drift (dormant_admissible a)

/-- 11.13: the data's start as real coordinates. -/
def dormantState (a : Fin 4) : MindState (Fin 4) 1 (Fin 1) (Fin 1) :=
  fun c ↦ ((dormantRational a).start c : ℝ)

/-- 11.13: IV's first focus, on content a. -/
def dormantFocus (a : Fin 4) : Fin 4 → ℝ := fun i ↦ if i = a then 1 else 0

/-- 11.13: the other group owns nothing nonzero at either start: decided by the kernel. -/
theorem dormant_face_start :
    (∀ c, ownedBy ({2, 3} : Finset (Fin 4)) c = true → (dormantRational 0).start c = 0) ∧
    (∀ c, ownedBy ({0, 1} : Finset (Fin 4)) c = true → (dormantRational 2).start c = 0) := by
  decide +kernel

/-- 11.13 paragraph 6: in the two-group member every continuing reference from a start whose other
group owns nothing nonzero, with no world input and focus on that group only while a member is
aware, keeps the group's activities zero, never attends it, and gives each member zero complete
target, at every time of its horizon. -/
theorem dormant_foreclosed (a : Fin 4) (Z : Finset (Fin 4))
    (hZ : ∀ c, ownedBy Z c = true → (dormantRational a).start c = 0) {H : ℝ≥0}
    (R : LearningReference ((dormantRational a).drift (dormant_admissible a)) H)
    (hR0 : ∀ c, R.start.val c = (dormantRational a).start c)
    (hinput : ∀ t ∈ Icc 0 (H : ℝ), R.input t = 0)
    (hnative : ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ Z, R.mode t k ≠ 0 →
      ∃ s ∈ Icc 0 t, ((dormantRational a).awarenessBar : ℝ) ≤
        mindActivity (R.path.IccExtend H.coe_nonneg s) k) :
    let d := (dormantRational a).drift (dormant_admissible a)
    ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ Z,
      mindActivity (R.path.IccExtend H.coe_nonneg t) k = 0 ∧ R.mode t k = 0 ∧
      normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)) k = 0 := by
  intro d
  have hα : (0 : ℝ) < ((dormantRational a).awarenessBar : ℝ) := by
    simp [dormantRational]
  have h := learningReference_dormant_native R
    ((dormantRational a).physicalRegular (dormant_admissible a))
    Z hα le_rfl
    (by change ((dormantRational a).driveInput : ℝ) * 0 + ((dormantRational a).driveFocus : ℝ) * 0
          = 0
        simp)
    (by change ∑ l, ((dormantRational a).residue l : ℝ) * (0 : Fin 1 → ℝ) l = 0
        simp)
    (by change ∑ l, ((dormantRational a).presence l : ℝ) * (0 : Fin 1 → ℝ) l = 0
        simp)
    (fun c hc ↦ by rw [hR0 c, hZ c hc]; simp)
    (fun t ht ↦ by rw [hinput t ht, norm_zero])
    (fun t ht k _ ↦ by rw [hinput t ht]; rfl) hnative
  intro t ht k hk
  obtain ⟨h1, h2⟩ := h t ht
  exact ⟨h1 (.inr (.inl k)) (by simp [ownedBy, hk]), (h2 k hk).1, (h2 k hk).2⟩

/-- 11.13 paragraph 6: at a start with content a active, under no world input, IV's guards admit
content a alone (aware and its attention read at its bar), and under its focus the complete target
of its partner b is 3/20, above the bar 1/100. -/
theorem dormant_reach (a b : Fin 4) (hab : (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)) (e : ℝ) :
    let D := dormantRational a
    let d := D.drift (dormant_admissible a)
    (∀ i, 0 ≤ (D.toInstance (dormant_admissible a) e).reads.guards true
        (D.reference (dormant_admissible a) (dormant_wellPosed a)).start i ↔ i = a) ∧
      normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (fun _ ↦ 0) (dormantFocus a) (dormantState a)) b = 3/20 := by
  intro D d
  have hD := dormant_admissible a
  have hcast : (fun v ↦ ((Sum.elim D.start (Sum.elim (fun _ : Fin 4 ↦ (0 : ℚ))
      (fun i : Fin 4 ↦ if i = a then (1 : ℚ) else 0)) v : ℚ) : ℝ)) =
      Sum.elim (dormantState a) (Sum.elim (fun _ ↦ 0) (dormantFocus a)) := by
    funext v
    rcases v with v | (i | i)
    · rfl
    · simp
    · simp only [Sum.elim_inr, dormantFocus]; split_ifs <;> simp
  have htQ : (D.targetE b).evalQ (Sum.elim D.start (Sum.elim (fun _ ↦ 0)
      (fun i ↦ if i = a then 1 else 0))) = 3/20 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  refine ⟨fun i ↦ ?_, ?_⟩
  · change 0 ≤ min (mindActivity (dormantState a) i - (D.awarenessBar : ℝ))
      (linearRead (D.attentionActivity : ℝ) (fun b t ↦ (D.attentionValue b t : ℝ))
        (mindActivity (dormantState a) i, mindValue (dormantState a) i) -
        (D.attentionBar : ℝ)) ↔ i = a
    rw [linearRead_apply]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;>
      norm_num [dormantState, mindActivity, mindValue, D, dormantRational, dormantStart]
  · have h := D.eval_targetE hD (fun _ ↦ 0) (dormantFocus a) (dormantState a) b
    rw [← h, ← hcast, ← RExpr.evalQ_cast, htQ]
    norm_num

/-- 11.13 paragraph 6: IV QUALIFIES ATTENTION ONLY ON AN AWARE CONTENT. In the two-group member, at
every noise size and every physical state, a content's attention guard is nonnegative only if its
activity is at least the awareness bar; so a native pulse on a content starts only at a time at
which it is aware (the pulse may then outlast its awareness for ρ). -/
theorem dormant_guard_aware (a : Fin 4) (e : ℝ) (y : PhysicalState 4 1 (Fin 1) (Fin 1)) (k : Fin 4)
    (h : 0 ≤ ((dormantRational a).toInstance (dormant_admissible a) e).reads.guards true y k) :
    ((dormantRational a).awarenessBar : ℝ) ≤ mindActivity y.val k := by
  change 0 ≤ min (mindActivity y.val k - ((dormantRational a).awarenessBar : ℝ))
    (RationalMind.readMap (dormantRational a).attentionActivity (dormantRational a).attentionValue
      (physicalReadState k y) - ((dormantRational a).attentionBar : ℝ)) at h
  linarith [min_le_left (mindActivity y.val k - ((dormantRational a).awarenessBar : ℝ))
    (RationalMind.readMap (dormantRational a).attentionActivity (dormantRational a).attentionValue
      (physicalReadState k y) - ((dormantRational a).attentionBar : ℝ))]

/-- 11.13 paragraph 6: learning is live at the start: II's complete drift of the link W₀₁ from
start A under IV's first focus is −2.5·10⁻⁷, not zero. -/
theorem dormant_learning_live :
    let D := dormantRational 0
    assembledDrift (D.drift (dormant_admissible 0)) (fun _ ↦ 0) (dormantFocus 0) (dormantState 0)
      (.inl (0, 1)) ≠ 0 := by
  intro D
  have hD := dormant_admissible 0
  have hs : ∀ i l, 0 ≤ mindTrace (dormantState 0) i l := by
    intro i l; fin_cases i <;> simp [mindTrace, dormantState, dormantRational, dormantStart]
  rw [D.drift_eval hD (fun _ ↦ 0) (dormantFocus 0) (dormantState 0) hs]
  have hcast : (fun v ↦ ((Sum.elim D.start (Sum.elim (fun _ : Fin 4 ↦ (0 : ℚ))
      (fun i : Fin 4 ↦ if i = 0 then (1 : ℚ) else 0)) v : ℚ) : ℝ)) =
      Sum.elim (dormantState 0) (Sum.elim (fun _ ↦ 0) (dormantFocus 0)) := by
    funext v
    rcases v with v | (i | i)
    · rfl
    · simp
    · simp only [Sum.elim_inr, dormantFocus]; split_ifs <;> simp
  have hQ : (D.driftE (.inl (0, 1))).evalQ (Sum.elim D.start (Sum.elim (fun _ ↦ 0)
      (fun i ↦ if i = 0 then 1 else 0))) = -1/4000000 := by decide +kernel
  rw [← hcast, ← RExpr.evalQ_cast, hQ]
  norm_num

open RationalMind in
/-- 11.13 clause 1's statement, proved: foreclosure of {2,3} from start A, IV's first selection,
the data's own reference as such a continuation, live learning. -/
theorem dormant_clause_1 :
    let D := dormantRational 0
    let d := dormantDrift 0
    (∀ e : ℝ, 0 < e → InstanceAdmission (D.toInstance (dormant_admissible 0) e)) ∧
    (∀ (e : ℝ) (y : PhysicalState 4 1 (Fin 1) (Fin 1)) (k : Fin 4),
      0 ≤ (D.toInstance (dormant_admissible 0) e).reads.guards true y k →
        (D.awarenessBar : ℝ) ≤ mindActivity y.val k) ∧
    (∀ (H : ℝ≥0) (R : LearningReference d H), (∀ c, R.start.val c = D.start c) →
      (∀ t ∈ Icc 0 (H : ℝ), R.input t = 0) →
      (∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({2, 3} : Finset (Fin 4)), R.mode t k ≠ 0 →
        ∃ s ∈ Icc 0 t, (D.awarenessBar : ℝ) ≤
          mindActivity (R.path.IccExtend H.coe_nonneg s) k) →
      ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({2, 3} : Finset (Fin 4)),
        mindActivity (R.path.IccExtend H.coe_nonneg t) k = 0 ∧ R.mode t k = 0 ∧
        normalizedTarget d.activity.σ d.activity.g
          (assembledInputs d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)) k = 0) ∧
    (∀ e : ℝ, ∀ i, 0 ≤ (D.toInstance (dormant_admissible 0) e).reads.guards true
        (D.reference (dormant_admissible 0) (dormant_wellPosed 0)).start i ↔ i = 0) ∧
    (∀ t ∈ Ico (0 : ℝ) 1,
      (D.reference (dormant_admissible 0) (dormant_wellPosed 0)).mode t = dormantFocus 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ k ∈ ({2, 3} : Finset (Fin 4)),
      normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d ((D.reference (dormant_admissible 0) (dormant_wellPosed 0)).input t)
          ((D.reference (dormant_admissible 0) (dormant_wellPosed 0)).mode t)
          ((D.reference (dormant_admissible 0) (dormant_wellPosed 0)).path.IccExtend
            (D.horizon (dormant_wellPosed 0)).coe_nonneg t)) k = 0) ∧
    assembledDrift d (fun _ ↦ 0) (dormantFocus 0) (dormantState 0) (.inl (0, 1)) ≠ 0 := by
  intro D d
  have hD := dormant_admissible 0
  have hW := dormant_wellPosed 0
  have hfor := fun (H : ℝ≥0) (R : LearningReference d H) hR0 hin hnat ↦
    dormant_foreclosed 0 {2, 3} dormant_face_start.1 R hR0 hin hnat
  have hinput (t : ℝ) : (D.reference hD hW).input t = 0 := by
    change schedRead inputRead D.schedule 0 t = 0
    simp only [schedRead, D, dormantRational]
    split_ifs
    · funext i; simp [inputRead, reval]
    · rfl
  have hmode (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : (D.reference hD hW).mode t = dormantFocus 0 := by
    change schedRead focusRead D.schedule 0 t = _
    simp only [schedRead, D, dormantRational]
    split_ifs with h
    · funext i; simp only [focusRead, dormantFocus]; split_ifs <;> simp
    · exfalso; push_cast at h; linarith [ht.2]
  have hmode0 (t : ℝ) (k : Fin 4) (hk : k ∈ ({2, 3} : Finset (Fin 4))) :
      (D.reference hD hW).mode t k = 0 := by
    change schedRead focusRead D.schedule 0 t k = 0
    simp only [schedRead, D, dormantRational]
    split_ifs
    · simp only [focusRead]
      have : k ≠ 0 := by intro h; subst h; simp at hk
      simp [this]
    · rfl
  refine ⟨fun e he ↦ D.admission hD he, fun e y k h ↦ dormant_guard_aware 0 e y k h,
    fun H R hR0 hin hnat ↦ hfor H R hR0 hin hnat,
    fun e i ↦ (dormant_reach 0 1 (Or.inl ⟨rfl, rfl⟩) e).1 i, hmode, ?_,
    dormant_learning_live⟩
  intro t ht k hk
  have hH : (D.horizon hW : ℝ) = 1 := by
    change ((D.breaks D.schedule.length : ℚ) : ℝ) = 1
    simp [RationalMind.breaks, D, dormantRational]
  exact (hfor (D.horizon hW) (D.reference hD hW) (fun c ↦ rfl) (fun t _ ↦ hinput t)
    (fun t _ k hk hne ↦ absurd (hmode0 t k hk) hne) t (by rw [hH]; exact ht) k hk).2.2

/-- 11.13 clause 8's statement, proved: one instance, opposite foreclosed groups, each start's
partner above the bar. -/
theorem dormant_clause_8 :
    dormantDrift 0 = dormantDrift 2 ∧
    (∀ (a : Fin 4) (e : ℝ) (y : PhysicalState 4 1 (Fin 1) (Fin 1)) (k : Fin 4),
      0 ≤ ((dormantRational a).toInstance (dormant_admissible a) e).reads.guards true y k →
        ((dormantRational a).awarenessBar : ℝ) ≤ mindActivity y.val k) ∧
    (∀ (H : ℝ≥0) (R : LearningReference (dormantDrift 0) H),
      (∀ c, R.start.val c = (dormantRational 0).start c) → (∀ t ∈ Icc 0 (H : ℝ), R.input t = 0) →
      (∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({2, 3} : Finset (Fin 4)), R.mode t k ≠ 0 →
        ∃ s ∈ Icc 0 t, ((dormantRational 0).awarenessBar : ℝ) ≤
          mindActivity (R.path.IccExtend H.coe_nonneg s) k) →
      ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({2, 3} : Finset (Fin 4)),
        normalizedTarget (dormantDrift 0).activity.σ (dormantDrift 0).activity.g
          (assembledInputs (dormantDrift 0) (R.input t)
            (R.mode t) (R.path.IccExtend H.coe_nonneg t)) k = 0) ∧
    (∀ e : ℝ, ∀ i, 0 ≤ ((dormantRational 0).toInstance (dormant_admissible 0) e).reads.guards true
        ((dormantRational 0).reference (dormant_admissible 0) (dormant_wellPosed 0)).start i ↔
        i = 0) ∧
    ((dormantRational 0).awarenessBar : ℝ) <
      normalizedTarget (dormantDrift 0).activity.σ (dormantDrift 0).activity.g
        (assembledInputs (dormantDrift 0) (fun _ ↦ 0)
          (dormantFocus 0) (dormantState 0)) 1 ∧
    (∀ (H : ℝ≥0) (R : LearningReference (dormantDrift 2) H),
      (∀ c, R.start.val c = (dormantRational 2).start c) → (∀ t ∈ Icc 0 (H : ℝ), R.input t = 0) →
      (∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({0, 1} : Finset (Fin 4)), R.mode t k ≠ 0 →
        ∃ s ∈ Icc 0 t, ((dormantRational 2).awarenessBar : ℝ) ≤
          mindActivity (R.path.IccExtend H.coe_nonneg s) k) →
      ∀ t ∈ Icc 0 (H : ℝ), ∀ k ∈ ({0, 1} : Finset (Fin 4)),
        normalizedTarget (dormantDrift 2).activity.σ (dormantDrift 2).activity.g
          (assembledInputs (dormantDrift 2) (R.input t)
            (R.mode t) (R.path.IccExtend H.coe_nonneg t)) k = 0) ∧
    (∀ e : ℝ, ∀ i, 0 ≤ ((dormantRational 2).toInstance (dormant_admissible 2) e).reads.guards true
        ((dormantRational 2).reference (dormant_admissible 2) (dormant_wellPosed 2)).start i ↔
        i = 2) ∧
    ((dormantRational 2).awarenessBar : ℝ) <
      normalizedTarget (dormantDrift 2).activity.σ (dormantDrift 2).activity.g
        (assembledInputs (dormantDrift 2) (fun _ ↦ 0)
          (dormantFocus 2) (dormantState 2)) 3 := by
  refine ⟨rfl, dormant_guard_aware, fun H R hR0 hin hnat t ht k hk ↦
      (dormant_foreclosed 0 {2, 3} dormant_face_start.1 R hR0 hin hnat t ht k hk).2.2,
    (dormant_reach 0 1 (Or.inl ⟨rfl, rfl⟩) · |>.1), ?_,
    fun H R hR0 hin hnat t ht k hk ↦
      (dormant_foreclosed 2 {0, 1} dormant_face_start.2 R hR0 hin hnat t ht k hk).2.2,
    (dormant_reach 2 3 (Or.inr ⟨rfl, rfl⟩) · |>.1), ?_⟩
  · have h := (dormant_reach 0 1 (Or.inl ⟨rfl, rfl⟩) 0).2
    change normalizedTarget (dormantDrift 0).activity.σ (dormantDrift 0).activity.g
      (assembledInputs (dormantDrift 0) (fun _ ↦ 0) (dormantFocus 0) (dormantState 0)) 1 = 3/20 at h
    rw [h]; norm_num [dormantRational]
  · have h := (dormant_reach 2 3 (Or.inr ⟨rfl, rfl⟩) 0).2
    change normalizedTarget (dormantDrift 2).activity.σ (dormantDrift 2).activity.g
      (assembledInputs (dormantDrift 2) (fun _ ↦ 0) (dormantFocus 2) (dormantState 2)) 3 = 3/20 at h
    rw [h]; norm_num [dormantRational]

end
end MindFormal
