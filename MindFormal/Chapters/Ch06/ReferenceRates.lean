import MindFormal.Chapters.Ch06.ClauseProofs
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
11.10 (SW6)-(SW7), 11.12 (SB1)-(SB2), (SB5)-(SB6): between world and native-mode events the
continuing-learning reference's complete raw inputs, transformed inputs and pools are absolutely
continuous compositions, with no smoothness of the drive, residue or transform beyond the
admitted Lipschitz bounds; their almost-everywhere derivatives integrate to their changes, and
the log reserve's change is the integral of the proportional-rate difference.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

section AbsoluteContinuity

theorem ac_const {X : Type*} [PseudoMetricSpace X] (c : X) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- A map into a finite product is absolutely continuous when each coordinate is. -/
theorem ac_pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ k, PseudoMetricSpace (E k)]
    {f : ℝ → (k : ι) → E k} {a b : ℝ}
    (h : ∀ k, AbsolutelyContinuousOnInterval (fun x ↦ f x k) a b) :
    AbsolutelyContinuousOnInterval f a b := by
  unfold AbsolutelyContinuousOnInterval at h ⊢
  have hs := tendsto_finsetSum (Finset.univ : Finset ι) (fun k _ ↦ h k)
  simp only [Finset.sum_const_zero] at hs
  refine squeeze_zero (fun E ↦ Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)) (fun E ↦ ?_) hs
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  apply (dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)).mpr
  intro k
  exact Finset.single_le_sum (f := fun k ↦ dist (f (E.2 i).1 k) (f (E.2 i).2 k))
    (fun _ _ ↦ dist_nonneg) (Finset.mem_univ k)

/-- A pair of absolutely continuous maps is absolutely continuous. -/
theorem ac_prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : ℝ → X}
    {g : ℝ → Y} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ (f x, g x)) a b := by
  unfold AbsolutelyContinuousOnInterval at hf hg ⊢
  have hs := hf.add hg
  simp only [add_zero] at hs
  refine squeeze_zero (fun E ↦ Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)) (fun E ↦ ?_) hs
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Prod.dist_eq]
  exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)

/-- A finite sum of absolutely continuous real functions is absolutely continuous. -/
theorem ac_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ k ∈ s, AbsolutelyContinuousOnInterval (f k) a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∑ k ∈ s, f k x) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ac_const (0 : ℝ) a b
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).fun_add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The logarithm is Lipschitz with constant 1/m on [m,∞), m>0. -/
theorem log_lipschitzOn_Ici {m : ℝ} (hm : 0 < m) :
    LipschitzOnWith (Real.toNNReal (1 / m)) Real.log (Ici m) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  have h1 : Real.log x - Real.log y ≤ (x - y) / y := by
    rw [← Real.log_div hx0.ne' hy0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [show x / y - 1 = (x - y) / y by field_simp] at this
    exact this
  have h2 : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [show y / x - 1 = (y - x) / x by field_simp] at this
    exact this
  have hxm : 1 / x ≤ 1 / m := one_div_le_one_div_of_le hm hx
  have hym : 1 / y ≤ 1 / m := one_div_le_one_div_of_le hm hy
  rw [abs_le]
  constructor
  · have : (y - x) / x ≤ 1 / m * |x - y| := by
      rw [div_eq_mul_one_div, mul_comm]
      calc 1 / x * (y - x) ≤ 1 / x * |x - y| := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ 1 / m * |x - y| := mul_le_mul_of_nonneg_right hxm (abs_nonneg _)
    linarith
  · calc Real.log x - Real.log y ≤ (x - y) / y := h1
      _ = 1 / y * (x - y) := by ring
      _ ≤ 1 / y * |x - y| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ 1 / m * |x - y| := mul_le_mul_of_nonneg_right hym (abs_nonneg _)

end AbsoluteContinuity

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

theorem norm_mindValue_le (s : MindState (Fin N) n T Λ) (l : Fin N) :
    ‖mindValue s l‖ ≤ ‖s‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
  intro b
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
  intro τ
  exact norm_le_pi_norm s _

theorem norm_mindTrace_le (s : MindState (Fin N) n T Λ) (l : Fin N) :
    ‖mindTrace s l‖ ≤ ‖s‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr
  intro r
  exact norm_le_pi_norm s _

/-- 11.10 (SW7): every coordinate of a verified continuing reference is absolutely continuous on
every [a,b] in [0,H]: it is its start plus the integral of its complete drift. -/
theorem learningReference_coordinate_ac (R : LearningReference d H)
    (c : CoordinateIndex (Fin N) n T Λ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    AbsolutelyContinuousOnInterval (fun s ↦ R.path.IccExtend H.coe_nonneg s c) a b := by
  let f := fun u ↦ learningForcing d H.coe_nonneg R.input R.mode R.path u c
  have hf : IntervalIntegrable f volume 0 H := by
    let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj c
    exact ⟨proj.integrable_comp R.integrable.1, proj.integrable_comp R.integrable.2⟩
  have hfab : IntervalIntegrable f volume a b := hf.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le H.coe_nonneg]; exact Icc_subset_Icc ha hb)
  have hf0a : IntervalIntegrable f volume 0 a := hf.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le H.coe_nonneg]; exact Icc_subset_Icc le_rfl (hab.trans hb))
  have hac := (ac_const (R.start.val c + ∫ u in (0:ℝ)..a, f u) a b).fun_add
    (hfab.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc)
  apply hac.congr
  intro s hs
  rw [uIcc_of_le hab] at hs
  have hs' : s ∈ Icc 0 (H : ℝ) := ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hfas : IntervalIntegrable f volume a s := hf.mono_set (by
    rw [uIcc_of_le hs.1, uIcc_of_le H.coe_nonneg]; exact Icc_subset_Icc ha (hs.2.trans hb))
  change (R.start.val c + ∫ u in (0:ℝ)..a, f u) + ∫ v in a..s, f v =
    R.path.IccExtend H.coe_nonneg s c
  rw [learningReference_integral R c hs',
    ← intervalIntegral.integral_add_adjacent_intervals hf0a hfas]
  ring

/-- 11.10 (SW7): the reference's complete raw input of content l at a fixed world input u and
focus mode q (the reference's own between events). -/
def LearningReference.fixedInput (R : LearningReference d H) (u q : Fin N → ℝ) (l : Fin N)
    (s : ℝ) : ℝ :=
  rawInput (fun j ↦ d.drive (u j) (q j) (mindValue (R.path.IccExtend H.coe_nonneg s) j))
    (fun j ↦ d.residue (mindTrace (R.path.IccExtend H.coe_nonneg s) j))
    (mindRelation (R.path.IccExtend H.coe_nonneg s))
    (mindActivity (R.path.IccExtend H.coe_nonneg s)) l

/-- 11.10 (SW6): the useful transformed input at a fixed input and mode. -/
def LearningReference.fixedUseful (R : LearningReference d H) (u q : Fin N → ℝ) (i : Fin N)
    (s : ℝ) : ℝ :=
  d.transform.ψ (R.fixedInput u q i s)

/-- 11.10 (SW6): the rest of the pool at a fixed input and mode. -/
def LearningReference.fixedRest (R : LearningReference d H) (u q : Fin N → ℝ) (i : Fin N)
    (s : ℝ) : ℝ :=
  d.activity.σ + ∑ l ∈ Finset.univ.erase i, d.transform.ψ (R.fixedInput u q l s)

theorem LearningReference.useful_eq_fixed (R : LearningReference d H) {u q : Fin N → ℝ}
    {s : ℝ} (hs : R.input s = u ∧ R.mode s = q) (i : Fin N) :
    R.useful i s = R.fixedUseful u q i s := by
  unfold LearningReference.useful LearningReference.fixedUseful LearningReference.fixedInput
    assembledInputs
  rw [hs.1, hs.2]

theorem LearningReference.rest_eq_fixed (R : LearningReference d H) {u q : Fin N → ℝ}
    {s : ℝ} (hs : R.input s = u ∧ R.mode s = q) (i : Fin N) :
    R.rest i s = R.fixedRest u q i s := by
  unfold LearningReference.rest LearningReference.fixedRest LearningReference.fixedInput
    assembledInputs
  rw [hs.1, hs.2]

theorem LearningReference.extend_norm_le (R : LearningReference d H) (s : ℝ) :
    ‖R.path.IccExtend H.coe_nonneg s‖ ≤ ‖R.path‖ :=
  R.path.norm_coe_le_norm _

theorem LearningReference.extend_physical (R : LearningReference d H) (s : ℝ) :
    PhysicalMindState (R.path.IccExtend H.coe_nonneg s) :=
  R.physical _

/-- 11.10 (SW7), on merely Lipschitz branches: at a fixed nonnegative input and binary mode, each
complete raw input of the reference is absolutely continuous on [a,b] in [0,H]. -/
theorem LearningReference.fixedInput_ac (R : LearningReference d H)
    (hreg : PhysicalCoefficientRegularity d) {u q : Fin N → ℝ} (hu : 0 ≤ u)
    (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) (l : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ H) :
    AbsolutelyContinuousOnInterval (R.fixedInput u q l) a b := by
  set st := fun s ↦ R.path.IccExtend H.coe_nonneg s with hst
  have hcoord (c : CoordinateIndex (Fin N) n T Λ) :
      AbsolutelyContinuousOnInterval (fun s ↦ st s c) a b :=
    learningReference_coordinate_ac R c ha hab hb
  -- the drive term
  have hdrive : AbsolutelyContinuousOnInterval
      (fun s ↦ d.drive (u l) (q l) (mindValue (st s) l)) a b := by
    obtain ⟨K, hK⟩ := hreg.drive (q l) (hq l) (‖u l‖ + ‖R.path‖ + 1) (by positivity)
    have hv : AbsolutelyContinuousOnInterval (fun s ↦ mindValue (st s) l) a b :=
      ac_pi fun b' ↦ ac_pi fun τ ↦ hcoord (.inr (.inr (.inl (l, b', τ))))
    have hg := ac_prod (ac_const (u l) a b) hv
    refine hK.comp_absolutelyContinuousOnInterval (g := fun s ↦ (u l, mindValue (st s) l))
      ?_ hg
    intro s _
    refine ⟨hu l, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le
    · linarith [norm_nonneg R.path]
    · have := (norm_mindValue_le (st s) l).trans (R.extend_norm_le s)
      linarith [norm_nonneg (u l)]
  -- the residue term
  have hres : AbsolutelyContinuousOnInterval
      (fun s ↦ d.residue (mindTrace (st s) l)) a b := by
    obtain ⟨K, hK⟩ := hreg.residue (‖R.path‖ + 1) (by positivity)
    have hr : AbsolutelyContinuousOnInterval (fun s ↦ mindTrace (st s) l) a b :=
      ac_pi fun r ↦ hcoord (.inr (.inr (.inr (l, r))))
    refine hK.comp_absolutelyContinuousOnInterval ?_ hr
    intro s _
    refine ⟨fun r ↦ (R.extend_physical s).2 l r, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := (norm_mindTrace_le (st s) l).trans (R.extend_norm_le s)
    linarith
  -- the incoming relations
  have hrel : AbsolutelyContinuousOnInterval
      (fun s ↦ ∑ j, mindRelation (st s) l j * mindActivity (st s) j) a b :=
    ac_finset_sum _ fun j _ ↦ (hcoord (.inl (l, j))).fun_mul (hcoord (.inr (.inl j)))
  exact (hdrive.fun_add hres).fun_add hrel

/-- 11.10 (SW6)-(SW7): the transformed inputs and the rest of the pool at a fixed nonnegative
input and binary mode are absolutely continuous on [a,b] in [0,H], given the admitted
Lipschitz bound of the transform on bounded sets. -/
theorem LearningReference.fixed_ac (R : LearningReference d H)
    (hreg : PhysicalCoefficientRegularity d) (hψ : LipschitzOnBalls d.transform.ψ univ)
    {u q : Fin N → ℝ} (hu : 0 ≤ u) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ H) :
    (∀ l, AbsolutelyContinuousOnInterval (R.fixedUseful u q l) a b) ∧
    ∀ i, AbsolutelyContinuousOnInterval (R.fixedRest u q i) a b := by
  have huse (l : Fin N) : AbsolutelyContinuousOnInterval (R.fixedUseful u q l) a b := by
    have hI := R.fixedInput_ac hreg hu hq l ha hab hb
    obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
      hI.continuousOn
    obtain ⟨K, hK⟩ := hψ (|M| + 1) (by positivity)
    refine hK.comp_absolutelyContinuousOnInterval ?_ hI
    intro s hs
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := hM s hs
    linarith [le_abs_self M]
  exact ⟨huse, fun i ↦ (ac_const d.activity.σ a b).fun_add
    (ac_finset_sum _ fun l _ ↦ huse l)⟩

/-- 11.12 (SB1)-(SB2): the reference's complete raw input of content l along a world-input path w
and a fixed focus mode q (between world or native-mode events). -/
def LearningReference.pathInput (R : LearningReference d H) (w : ℝ → Fin N → ℝ)
    (q : Fin N → ℝ) (l : Fin N) (s : ℝ) : ℝ :=
  rawInput (fun j ↦ d.drive (w s j) (q j) (mindValue (R.path.IccExtend H.coe_nonneg s) j))
    (fun j ↦ d.residue (mindTrace (R.path.IccExtend H.coe_nonneg s) j))
    (mindRelation (R.path.IccExtend H.coe_nonneg s))
    (mindActivity (R.path.IccExtend H.coe_nonneg s)) l

/-- 11.12 (SB1)-(SB2), merely Lipschitz branches: along an absolutely continuous nonnegative
world-input path and a binary mode, each complete raw input of the reference is absolutely
continuous on [a,b] in [0,H]. -/
theorem LearningReference.pathInput_ac (R : LearningReference d H)
    (hreg : PhysicalCoefficientRegularity d) {w : ℝ → Fin N → ℝ} {q : Fin N → ℝ} {a b : ℝ}
    (hw : ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w s j) a b)
    (hwnn : ∀ s ∈ uIcc a b, 0 ≤ w s) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) (l : Fin N)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    AbsolutelyContinuousOnInterval (R.pathInput w q l) a b := by
  set st := fun s ↦ R.path.IccExtend H.coe_nonneg s with hst
  have hcoord (c : CoordinateIndex (Fin N) n T Λ) :
      AbsolutelyContinuousOnInterval (fun s ↦ st s c) a b :=
    learningReference_coordinate_ac R c ha hab hb
  have hdrive : AbsolutelyContinuousOnInterval
      (fun s ↦ d.drive (w s l) (q l) (mindValue (st s) l)) a b := by
    obtain ⟨Mw, hMw⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
      (hw l).continuousOn
    obtain ⟨K, hK⟩ := hreg.drive (q l) (hq l) (|Mw| + ‖R.path‖ + 1) (by positivity)
    have hv : AbsolutelyContinuousOnInterval (fun s ↦ mindValue (st s) l) a b :=
      ac_pi fun b' ↦ ac_pi fun τ ↦ hcoord (.inr (.inr (.inl (l, b', τ))))
    have hg := ac_prod (hw l) hv
    refine hK.comp_absolutelyContinuousOnInterval (g := fun s ↦ (w s l, mindValue (st s) l))
      ?_ hg
    intro s hs
    refine ⟨hwnn s hs l, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le
    · have := hMw s hs
      linarith [le_abs_self Mw, norm_nonneg R.path]
    · have := (norm_mindValue_le (st s) l).trans (R.extend_norm_le s)
      linarith [abs_nonneg Mw]
  have hres : AbsolutelyContinuousOnInterval
      (fun s ↦ d.residue (mindTrace (st s) l)) a b := by
    obtain ⟨K, hK⟩ := hreg.residue (‖R.path‖ + 1) (by positivity)
    have hr : AbsolutelyContinuousOnInterval (fun s ↦ mindTrace (st s) l) a b :=
      ac_pi fun r ↦ hcoord (.inr (.inr (.inr (l, r))))
    refine hK.comp_absolutelyContinuousOnInterval ?_ hr
    intro s _
    refine ⟨fun r ↦ (R.extend_physical s).2 l r, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := (norm_mindTrace_le (st s) l).trans (R.extend_norm_le s)
    linarith
  have hrel : AbsolutelyContinuousOnInterval
      (fun s ↦ ∑ j, mindRelation (st s) l j * mindActivity (st s) j) a b :=
    ac_finset_sum _ fun j _ ↦ (hcoord (.inl (l, j))).fun_mul (hcoord (.inr (.inl j)))
  exact (hdrive.fun_add hres).fun_add hrel

/-- 11.12 (SB4)-(SB6), 11.13 (SI8): the useful transformed input along a world-input path w and a
fixed focus mode q. -/
def LearningReference.pathUseful (R : LearningReference d H) (w : ℝ → Fin N → ℝ)
    (q : Fin N → ℝ) (i : Fin N) (s : ℝ) : ℝ :=
  d.transform.ψ (R.pathInput w q i s)

/-- 11.12 (SB4)-(SB6), 11.13 (SI8): the rest of the pool along a world-input path w and a fixed
focus mode q. -/
def LearningReference.pathRest (R : LearningReference d H) (w : ℝ → Fin N → ℝ)
    (q : Fin N → ℝ) (i : Fin N) (s : ℝ) : ℝ :=
  d.activity.σ + ∑ l ∈ Finset.univ.erase i, d.transform.ψ (R.pathInput w q l s)

theorem LearningReference.useful_eq_path (R : LearningReference d H) {w : ℝ → Fin N → ℝ}
    {q : Fin N → ℝ} {s : ℝ} (hs : R.input s = w s ∧ R.mode s = q) (i : Fin N) :
    R.useful i s = R.pathUseful w q i s := by
  unfold LearningReference.useful LearningReference.pathUseful LearningReference.pathInput
    assembledInputs
  rw [hs.1, hs.2]

theorem LearningReference.rest_eq_path (R : LearningReference d H) {w : ℝ → Fin N → ℝ}
    {q : Fin N → ℝ} {s : ℝ} (hs : R.input s = w s ∧ R.mode s = q) (i : Fin N) :
    R.rest i s = R.pathRest w q i s := by
  unfold LearningReference.rest LearningReference.pathRest LearningReference.pathInput
    assembledInputs
  rw [hs.1, hs.2]

/-- 11.12 (SB4)-(SB6), 11.13 (SI8): along an absolutely continuous nonnegative world-input path
and a binary mode, the transformed inputs and the rest of the pool are absolutely continuous on
[a,b] in [0,H], given the admitted Lipschitz bound of the transform on bounded sets. -/
theorem LearningReference.path_ac (R : LearningReference d H)
    (hreg : PhysicalCoefficientRegularity d) (hψ : LipschitzOnBalls d.transform.ψ univ)
    {w : ℝ → Fin N → ℝ} {q : Fin N → ℝ} {a b : ℝ}
    (hw : ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w s j) a b)
    (hwnn : ∀ s ∈ uIcc a b, 0 ≤ w s) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    (∀ l, AbsolutelyContinuousOnInterval (R.pathUseful w q l) a b) ∧
    ∀ i, AbsolutelyContinuousOnInterval (R.pathRest w q i) a b := by
  have huse (l : Fin N) : AbsolutelyContinuousOnInterval (R.pathUseful w q l) a b := by
    have hI := R.pathInput_ac hreg hw hwnn hq l ha hab hb
    obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
      hI.continuousOn
    obtain ⟨K, hK⟩ := hψ (|M| + 1) (by positivity)
    refine hK.comp_absolutelyContinuousOnInterval ?_ hI
    intro s hs
    refine ⟨mem_univ _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := hM s hs
    linarith [le_abs_self M]
  exact ⟨huse, fun i ↦ (ac_const d.activity.σ a b).fun_add
    (ac_finset_sum _ fun l _ ↦ huse l)⟩

/-- 11.10 (SW6): along absolutely continuous positive useful input J and rest of the pool H on
[a,b] (H ≥ σ > 0), the log reserve log((1-θ)J/(θH)) is absolutely continuous, has derivative
J'/J - H'/H wherever J and H are differentiable, and changes by the integral of that difference. -/
theorem log_reserve_ac {Jf Hf : ℝ → ℝ} {a b σ θ : ℝ} (hab : a ≤ b) (hσ : 0 < σ) (hθ : 0 < θ)
    (hθ1 : θ < 1) (hJ : AbsolutelyContinuousOnInterval Jf a b)
    (hH : AbsolutelyContinuousOnInterval Hf a b) (hJpos : ∀ t ∈ Icc a b, 0 < Jf t)
    (hHσ : ∀ t ∈ Icc a b, σ ≤ Hf t) :
    let l := fun s ↦ Real.log ((1 - θ) * Jf s / (θ * Hf s))
    AbsolutelyContinuousOnInterval l a b ∧
    (∀ t ∈ Icc a b, DifferentiableAt ℝ Jf t → DifferentiableAt ℝ Hf t →
      HasDerivAt l (deriv Jf t / Jf t - deriv Hf t / Hf t) t) ∧
    ∀ t ∈ Icc a b, l t = l a + ∫ s in a..t, (deriv Jf s / Jf s - deriv Hf s / Hf s) := by
  intro l
  have hJc := hJ.continuousOn
  rw [uIcc_of_le hab] at hJc
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hJc
  have hm : 0 < Jf c := hJpos c hc
  have hJm : ∀ t ∈ Icc a b, Jf c ≤ Jf t := fun t ht ↦ hmin ht
  have hlogJ : AbsolutelyContinuousOnInterval (fun s ↦ Real.log (Jf s)) a b :=
    (log_lipschitzOn_Ici hm).comp_absolutelyContinuousOnInterval (g := Jf)
      (fun t ht ↦ hJm t (by rwa [uIcc_of_le hab] at ht)) hJ
  have hlogH : AbsolutelyContinuousOnInterval (fun s ↦ Real.log (Hf s)) a b :=
    (log_lipschitzOn_Ici hσ).comp_absolutelyContinuousOnInterval (g := Hf)
      (fun t ht ↦ hHσ t (by rwa [uIcc_of_le hab] at ht)) hH
  have hexp : ∀ t ∈ Icc a b, l t = Real.log ((1 - θ) / θ) + Real.log (Jf t) - Real.log (Hf t) := by
    intro t ht
    have hJt := hJpos t ht
    have hHt : 0 < Hf t := lt_of_lt_of_le hσ (hHσ t ht)
    have hq : 0 < (1 - θ) / θ := div_pos (by linarith) hθ
    change Real.log ((1 - θ) * Jf t / (θ * Hf t)) = _
    rw [show (1 - θ) * Jf t / (θ * Hf t) = (1 - θ) / θ * Jf t / Hf t by field_simp,
      Real.log_div (mul_pos hq hJt).ne' hHt.ne', Real.log_mul hq.ne' hJt.ne']
  have hlac : AbsolutelyContinuousOnInterval l a b := by
    refine (((ac_const (Real.log ((1 - θ) / θ)) a b).fun_add hlogJ).fun_sub hlogH).congr ?_
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hexp t ht).symm
  have hderiv : ∀ t ∈ Icc a b, DifferentiableAt ℝ Jf t → DifferentiableAt ℝ Hf t →
      HasDerivAt l (deriv Jf t / Jf t - deriv Hf t / Hf t) t := by
    intro t ht hdJ hdH
    have hJt := hJpos t ht
    have hHt : 0 < Hf t := lt_of_lt_of_le hσ (hHσ t ht)
    have h1θ : (1 - θ) ≠ 0 := (sub_pos.mpr hθ1).ne'
    have hf : HasDerivAt (fun y ↦ (1 - θ) * Jf y / (θ * Hf y))
        (((1 - θ) * deriv Jf t * (θ * Hf t) - (1 - θ) * Jf t * (θ * deriv Hf t)) /
          (θ * Hf t) ^ 2) t :=
      (hdJ.hasDerivAt.const_mul (1 - θ)).div (hdH.hasDerivAt.const_mul θ) (mul_pos hθ hHt).ne'
    have hl := hf.log (div_pos (mul_pos (sub_pos.mpr hθ1) hJt) (mul_pos hθ hHt)).ne'
    convert hl using 1
    field_simp [hJt.ne', hHt.ne', hθ.ne', h1θ]
  refine ⟨hlac, hderiv, fun t ht ↦ ?_⟩
  have hsub : AbsolutelyContinuousOnInterval l a t := hlac.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2)
  have hJt : AbsolutelyContinuousOnInterval Jf a t := hJ.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2)
  have hHt : AbsolutelyContinuousOnInterval Hf a t := hH.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2)
  have hftc := hsub.integral_deriv_eq_sub
  have heq : (∫ s in a..t, deriv l s) =
      ∫ s in a..t, (deriv Jf s / Jf s - deriv Hf s / Hf s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hJt.ae_differentiableAt, hHt.ae_differentiableAt] with s hs1 hs2 hs
    have hs' : s ∈ uIcc a t := uIoc_subset_uIcc hs
    rw [uIcc_of_le ht.1] at hs'
    exact (hderiv s ⟨hs'.1, hs'.2.trans ht.2⟩ (hs1 (by rwa [uIcc_of_le ht.1]))
      (hs2 (by rwa [uIcc_of_le ht.1]))).deriv
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]
  {𝒩 : NoiseCase Ω (CoordinateIndex (Fin N) n T Λ) J}

/-- For any case of noise. At the constant case this theorem is `result_11_10_clause_3_ac`. -/
theorem result_11_10_clause_3_ac_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) (u q : Fin N → ℝ)
    (fixed : ∀ s ∈ Ioo a b, R.input s = u ∧ R.mode s = q) (i : Fin N) :
    let Jf := R.fixedUseful u q i
    let Hf := R.fixedRest u q i
    (∀ s ∈ Ioo a b, R.useful i s = Jf s ∧ R.rest i s = Hf s) ∧
    (∀ l, AbsolutelyContinuousOnInterval (R.fixedInput u q l) a b) ∧
    AbsolutelyContinuousOnInterval Jf a b ∧ AbsolutelyContinuousOnInterval Hf a b ∧
    (∀ᵐ t, t ∈ Ioo a b →
      HasDerivAt (R.useful i) (deriv Jf t) t ∧ HasDerivAt (R.rest i) (deriv Hf t) t) ∧
    (∀ t ∈ Icc a b, Jf t = Jf a + (∫ s in a..t, deriv Jf s) ∧
      Hf t = Hf a + ∫ s in a..t, deriv Hf s) ∧
    ((∀ t ∈ Icc a b, 0 < Jf t) → ∀ θ, 0 < θ → θ < 1 →
      (∀ᵐ t, t ∈ Ioo a b →
        HasDerivAt (fun s ↦ Real.log ((1 - θ) * R.useful i s / (θ * R.rest i s)))
          (deriv Jf t / Jf t - deriv Hf t / Hf t) t) ∧
      ∀ t ∈ Icc a b, Real.log ((1 - θ) * Jf t / (θ * Hf t)) =
        Real.log ((1 - θ) * Jf a / (θ * Hf a)) +
          ∫ s in a..t, (deriv Jf s / Jf s - deriv Hf s / Hf s)) := by
  intro Jf Hf
  have hreg := experiment.data.toPhysicalNoiseData.regular
  have hψ : LipschitzOnBalls experiment.data.toPhysicalNoiseData.data.transform.ψ univ :=
    experiment.admission.transform_bounded_lipschitz
  have heqs : ∀ s ∈ Ioo a b, R.useful i s = Jf s ∧ R.rest i s = Hf s :=
    fun s hs ↦ ⟨R.useful_eq_fixed (fixed s hs) i, R.rest_eq_fixed (fixed s hs) i⟩
  rcases hab.lt_or_eq with hlt | heq
  · obtain ⟨s0, hs0⟩ : (Ioo a b).Nonempty := nonempty_Ioo.mpr hlt
    have hs0H : s0 ∈ Icc 0 (H : ℝ) := ⟨ha.trans hs0.1.le, hs0.2.le.trans hb⟩
    have hu : 0 ≤ u := (fixed s0 hs0).1 ▸ R.input_nonnegative s0 hs0H
    have hq : ∀ j, q j ∈ ({0, 1} : Set ℝ) := (fixed s0 hs0).2 ▸ R.mode_binary s0 hs0H
    obtain ⟨hJl, hHl⟩ := R.fixed_ac hreg hψ hu hq ha hab hb
    have hJ := hJl i
    have hH := hHl i
    have hdiff := hJ.ae_differentiableAt
    have hdiffH := hH.ae_differentiableAt
    have hnear (t : ℝ) (ht : t ∈ Ioo a b) :
        R.useful i =ᶠ[𝓝 t] Jf ∧ R.rest i =ᶠ[𝓝 t] Hf := by
      constructor <;> filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      · exact (heqs s hs).1
      · exact (heqs s hs).2
    have hHσ : ∀ t, experiment.data.toPhysicalNoiseData.data.activity.σ ≤ Hf t := fun t ↦
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
        experiment.data.toPhysicalNoiseData.data.transform.nonneg _)
    refine ⟨heqs, fun l ↦ R.fixedInput_ac hreg hu hq l ha hab hb, hJ, hH, ?_, ?_, ?_⟩
    · filter_upwards [hdiff, hdiffH] with t h1 h2 ht
      have htI : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ht.1.le, ht.2.le⟩
      exact ⟨(h1 htI).hasDerivAt.congr_of_eventuallyEq (hnear t ht).1,
        (h2 htI).hasDerivAt.congr_of_eventuallyEq (hnear t ht).2⟩
    · intro t ht
      have hsub : uIcc a t ⊆ uIcc a b := by
        rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2
      constructor
      · have := (hJ.mono hsub).integral_deriv_eq_sub
        linarith
      · have := (hH.mono hsub).integral_deriv_eq_sub
        linarith
    · intro hpos θ hθ hθ1
      have hlog := log_reserve_ac hab experiment.data.toPhysicalNoiseData.data.activity.σ_pos hθ
        hθ1 hJ hH hpos (fun t _ ↦ hHσ t)
      refine ⟨?_, hlog.2.2⟩
      filter_upwards [hdiff, hdiffH] with t h1 h2 ht
      have htI : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ht.1.le, ht.2.le⟩
      refine (hlog.2.1 t ⟨ht.1.le, ht.2.le⟩ (h1 htI) (h2 htI)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [(heqs s hs).1, (heqs s hs).2]
  · subst heq
    refine ⟨heqs, fun l ↦ .rfl, .rfl, .rfl, ?_, ?_, ?_⟩
    · filter_upwards with t ht
      exact absurd ht (by simp)
    · intro t ht
      have : t = a := le_antisymm ht.2 ht.1
      subst this
      simp
    · intro _ θ _ _
      refine ⟨?_, fun t ht ↦ ?_⟩
      · filter_upwards with t ht
        exact absurd ht (by simp)
      · have : t = a := le_antisymm ht.2 ht.1
        subst this
        simp

/-- For any case of noise. At the constant case this theorem is `result_11_12_clause_2_ac`. -/
theorem result_11_12_clause_2_ac_general (experiment : NoiseExperiment Ω N n T Λ J 𝒩)
    {H : ℝ≥0} (R : LearningReference experiment.data.toPhysicalNoiseData.data H) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) (w : ℝ → Fin N → ℝ) (q : Fin N → ℝ)
    (hw : ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w s j) a b)
    (hwnn : ∀ s ∈ Icc a b, 0 ≤ w s)
    (fixed : ∀ s ∈ Ioo a b, R.input s = w s ∧ R.mode s = q) (i : Fin N) :
    let d := experiment.data.toPhysicalNoiseData.data
    let st := fun s ↦ R.path.IccExtend H.coe_nonneg s
    let I := R.pathInput w q i
    let drift := fun s ↦ assembledDrift d (w s) q (st s)
    AbsolutelyContinuousOnInterval I a b ∧
    (∀ t0 t1, a ≤ t0 → t0 ≤ t1 → t1 ≤ b → I t1 - I t0 = ∫ s in t0..t1, deriv I s) ∧
    ∀ᵐ t, t ∈ Ioo a b →
      HasDerivAt I (deriv I t) t ∧
      (∀ j, drift t (.inr (.inl j)) = d.activity.ν * (R.target j t - mindActivity (st t) j)) ∧
      ∀ (D : ℝ × (Fin n → T → ℝ) →L[ℝ] ℝ) (Dr : (Λ → ℝ) →L[ℝ] ℝ) (du : ℝ),
        HasFDerivAt (fun z : ℝ × (Fin n → T → ℝ) ↦ d.drive z.1 (q i) z.2) D
          (w t i, mindValue (st t) i) →
        HasFDerivAt d.residue Dr (mindTrace (st t) i) → HasDerivAt (fun s ↦ w s i) du t →
        HasDerivAt I (D (du, fun b τ ↦ drift t (.inr (.inr (.inl (i, b, τ))))) +
          Dr (fun r ↦ drift t (.inr (.inr (.inr (i, r))))) +
          ∑ j, (drift t (.inl (i, j)) * mindActivity (st t) j +
            mindRelation (st t) i j * drift t (.inr (.inl j)))) t := by
  intro d st I drift
  have hreg := experiment.data.toPhysicalNoiseData.regular
  rcases hab.lt_or_eq with hlt | heq
  · obtain ⟨s0, hs0⟩ : (Ioo a b).Nonempty := nonempty_Ioo.mpr hlt
    have hs0H : s0 ∈ Icc 0 (H : ℝ) := ⟨ha.trans hs0.1.le, hs0.2.le.trans hb⟩
    have hq : ∀ j, q j ∈ ({0, 1} : Set ℝ) := (fixed s0 hs0).2 ▸ R.mode_binary s0 hs0H
    have hI : AbsolutelyContinuousOnInterval I a b :=
      R.pathInput_ac hreg hw (fun s hs ↦ hwnn s (by rwa [uIcc_of_le hab] at hs)) hq i ha hab hb
    refine ⟨hI, fun t0 t1 h0 h01 h1 ↦ ?_, ?_⟩
    · have hsub : uIcc t0 t1 ⊆ uIcc a b := by
        rw [uIcc_of_le h01, uIcc_of_le hab]; exact Icc_subset_Icc h0 h1
      exact ((hI.mono hsub).integral_deriv_eq_sub).symm
    · filter_upwards [learningReference_ae_deriv R, hI.ae_differentiableAt] with t hder hdI ht
      have htH : t ∈ Ioo 0 (H : ℝ) := ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
      have htI : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ht.1.le, ht.2.le⟩
      have hfix := fixed t ht
      have hcoord (c : CoordinateIndex (Fin N) n T Λ) :
          HasDerivAt (fun s ↦ st s c) (drift t c) t := by
        have h := hder htH c
        have he : learningForcing d H.coe_nonneg R.input R.mode R.path t c = drift t c := by
          simp only [learningForcing, drift, hfix.1, hfix.2]
          rfl
        rw [he] at h
        exact h
      have hact (j : Fin N) : drift t (.inr (.inl j)) =
          d.activity.ν * (R.target j t - mindActivity (st t) j) := by
        simp only [drift, assembledDrift, Sum.elim_inr, Sum.elim_inl, LearningReference.target,
          hfix.1, hfix.2]
        rfl
      refine ⟨(hdI htI).hasDerivAt, hact, fun D Dr du hD hDr hdu ↦ ?_⟩
      have hv : HasDerivAt (fun s ↦ mindValue (st s) i)
          (fun b τ ↦ drift t (.inr (.inr (.inl (i, b, τ))))) t :=
        hasDerivAt_pi.mpr fun b ↦ hasDerivAt_pi.mpr fun τ ↦ hcoord _
      have hr : HasDerivAt (fun s ↦ mindTrace (st s) i)
          (fun r ↦ drift t (.inr (.inr (.inr (i, r))))) t :=
        hasDerivAt_pi.mpr fun r ↦ hcoord _
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
        (hcoord (.inl (i, j))).mul (hcoord (.inr (.inl j))))
      have hdrive := hD.comp_hasDerivAt t (hdu.prodMk hv)
      have h := (hdrive.add (hDr.comp_hasDerivAt t hr)).add hsum
      convert h using 1 <;> rfl
  · subst heq
    refine ⟨.rfl, fun t0 t1 h0 h01 h1 ↦ ?_, ?_⟩
    · have h0' : t0 = a := le_antisymm (h01.trans h1) h0
      have h1' : t1 = a := le_antisymm h1 (h0.trans h01)
      subst h0' h1'
      simp
    · filter_upwards with t ht
      exact absurd ht (by simp)

end
end MindFormal
