import MindFormal.Run.WritingVariation
import MindFormal.Equations.LearningIllustrations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Reached reference algebra and absolute-continuity proofs, copied into the
allowed lower layer without any original-source index or Chapter dependency.
These are the unchanged deterministic comparisons; no native path is replaced.
The source proofs are in Ch06/{SearchContinuation,SearchWrites,BreakReach,
ClauseProofs,ReferenceRates,CorridorTransfer,AccumulatedReserve}. -/
namespace MindFormal.GivenHistoryRecords.ReferenceMath
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators
attribute [local instance] Classical.propDecidable
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}

theorem signed_reserve_target {J L g need : ℝ} (hJ : 0 ≤ J) (hL : 0 < L)
    (hn : 0 < need) :
    need < max (J / (J + L) - g) 0 ↔ 0 < (1 - (g + need)) * J - (g + need) * L := by
  rw [lt_max_iff, or_iff_left (not_lt.mpr hn.le), lt_sub_iff_add_lt,
    lt_div_iff₀ (add_pos_of_nonneg_of_pos hJ hL)]
  constructor <;> intro h <;> nlinarith

theorem reserve_target_sign {J L g need : ℝ} (hJ : 0 < J) (hL : 0 < L)
    (hn : 0 < need) (hq : 0 < g + need) (hq1 : g + need < 1) :
    0 < Real.log ((1 - (g + need)) * J / ((g + need) * L)) ↔
      need < max (J / (J + L) - g) 0 := by
  have hd := mul_pos hq hL
  rw [Real.log_pos_iff (le_of_lt (div_pos (mul_pos (sub_pos.mpr hq1) hJ) hd)),
    one_lt_div hd, lt_max_iff]
  have hfalse : ¬need < 0 := not_lt.mpr hn.le
  rw [or_iff_left hfalse, lt_sub_iff_add_lt, lt_div_iff₀ (add_pos hJ hL)]
  constructor <;> intro h <;> nlinarith

theorem fading_load_clock {excess allowance rate t : ℝ}
    (he : 0 < excess) (ha : 0 < allowance) (hr : 0 < rate) :
    excess * Real.exp (-rate * t) < allowance ↔ Real.log (excess / allowance) / rate < t := by
  have hp := Real.exp_pos (rate * t)
  rw [show -rate * t = -(rate * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ hp, div_lt_iff₀ hr, Real.log_lt_iff_lt_exp (div_pos he ha), div_lt_iff₀ ha]
  rw [mul_comm t rate]
  constructor <;> intro h <;> nlinarith

theorem reserve_loss_envelope {H low high : ℝ} (hH : 0 ≤ H) (reserve rate : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc 0 H, HasDerivAt reserve (rate t) t)
    (hb : ∀ t ∈ Set.Icc 0 H, -high ≤ rate t ∧ rate t ≤ -low) :
    reserve 0 - high * H ≤ reserve H ∧ reserve H ≤ reserve 0 - low * H := by
  have hline (a : ℝ) : ∀ t ∈ Set.Icc 0 H,
      HasDerivAt (fun s ↦ reserve 0 - a * s) (-a) t := by
    intro t _
    simpa using ((hasDerivAt_id t).const_mul a).const_sub (reserve 0)
  constructor
  · exact derivative_upper hH (hline high) hd (fun t ht ↦ (hb t ht).1) (by simp)
  · exact derivative_upper hH hd (hline low) (fun t ht ↦ (hb t ht).2) (by simp)

inductive BreakRoute where
  | load | support | both | none
  deriving DecidableEq

def breakRoute (U L D : ℝ) : BreakRoute :=
  if D < U + L then
    if D < U then (if D < L then .both else .support)
    else (if D < L then .load else .both)
  else .none

theorem break_four_way (U L D : ℝ) :
    (breakRoute U L D = .load ↔ D < U + L ∧ D < L ∧ U ≤ D) ∧
    (breakRoute U L D = .support ↔ D < U + L ∧ D < U ∧ L ≤ D) ∧
    (breakRoute U L D = .both ↔ D < U + L ∧ ((U ≤ D ∧ L ≤ D) ∨ (D < U ∧ D < L))) ∧
    (breakRoute U L D = .none ↔ U + L ≤ D) := by
  unfold breakRoute
  split_ifs <;> simp_all

theorem exponential_gain_clock {A D rate t : ℝ} (hD : 0 ≤ D)
    (hA : D < A) (hr : 0 < rate) :
    D < A * (1 - Real.exp (-rate * t)) ↔ Real.log (A / (A - D)) / rate < t := by
  have ha : 0 < A := lt_of_le_of_lt hD hA
  have hc := fading_load_clock (t := t) ha (sub_pos.mpr hA) hr
  constructor
  · intro h
    exact hc.mp (by nlinarith)
  · intro h
    have hh := hc.mpr h
    nlinarith

theorem exponential_gain_no_return {A D rate t : ℝ} (hA : 0 ≤ A) (hD : A ≤ D) :
    A * (1 - Real.exp (-rate * t)) ≤ D := by
  nlinarith [mul_nonneg hA (Real.exp_pos (-rate * t)).le]

def referenceUseful (R : LearningReference d H) (i : Fin N) (s : ℝ) : ℝ :=
  assembledInputs d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) i

def referenceRest (R : LearningReference d H) (i : Fin N) (s : ℝ) : ℝ :=
  d.activity.σ + ∑ j ∈ Finset.univ.erase i,
    assembledInputs d (R.input s) (R.mode s) (R.path.IccExtend H.coe_nonneg s) j

theorem referenceUseful_nonneg (R : LearningReference d H) (i : Fin N) (s : ℝ) :
    0 ≤ referenceUseful R i s := d.transform.nonneg _

theorem referenceRest_pos (R : LearningReference d H) (i : Fin N) (s : ℝ) :
    0 < referenceRest R i s :=
  add_pos_of_pos_of_nonneg d.activity.σ_pos (Finset.sum_nonneg fun _ _ ↦ d.transform.nonneg _)

theorem referenceTarget_share (R : LearningReference d H) (i : Fin N) (s : ℝ) :
    R.target i s = max (referenceUseful R i s / (referenceUseful R i s + referenceRest R i s) - d.activity.g) 0 := by
  unfold LearningReference.target normalizedTarget referenceUseful
    referenceRest pool
  congr 3
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

theorem rate_envelope {Hb lo hi : ℝ} (f rate : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ s ∈ Icc 0 Hb, HasDerivAt f (rate s) s)
    (hb : ∀ s ∈ Icc 0 Hb, lo ≤ rate s ∧ rate s ≤ hi) :
    ∀ t ∈ Icc 0 Hb, lo * t ≤ f t ∧ f t ≤ hi * t := by
  intro t ht
  have h := reserve_loss_envelope (low := lo) (high := hi) ht.1 (fun s ↦ -f s) (fun s ↦ -rate s)
    (fun s hs ↦ (hd s ⟨hs.1, hs.2.trans ht.2⟩).neg)
    (fun s hs ↦ ⟨by linarith [(hb s ⟨hs.1, hs.2.trans ht.2⟩).2],
      by linarith [(hb s ⟨hs.1, hs.2.trans ht.2⟩).1]⟩)
  simp only [hf0, neg_zero, zero_sub] at h
  constructor <;> linarith [h.1, h.2]

theorem target_reserve_iff {σ g need : ℝ} (hσ : 0 < σ) (Jv : Fin N → ℝ) (hJ : ∀ j, 0 ≤ Jv j)
    (i : Fin N) (hn : 0 < need) :
    need < normalizedTarget σ g Jv i ↔
      (g + need) * (σ + ∑ j ∈ Finset.univ.erase i, Jv j) < (1 - (g + need)) * Jv i := by
  have hL : 0 < σ + ∑ j ∈ Finset.univ.erase i, Jv j :=
    add_pos_of_pos_of_nonneg hσ (Finset.sum_nonneg fun j _ ↦ hJ j)
  have hp : pool σ Jv = Jv i + (σ + ∑ j ∈ Finset.univ.erase i, Jv j) := by
    unfold pool
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  unfold normalizedTarget
  rw [hp, signed_reserve_target (hJ i) hL hn, sub_pos]

def attendedMode (c : Fin N) : Fin N → ℝ := fun j ↦ if j = c then 1 else 0

theorem learningReference_integral (R : LearningReference d H)
    (j : CoordinateIndex (Fin N) n T Λ) {s : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) :
    R.path.IccExtend H.coe_nonneg s j = R.start.val j +
      ∫ u in (0:ℝ)..s, learningForcing d H.coe_nonneg R.input R.mode R.path u j := by
  have hp : R.path ⟨s, hs⟩ j = R.free ⟨s, hs⟩ j := by rw [learningReference_floor_inactive R]
  rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem _ _ hs, hp]
  have hi : IntervalIntegrable (learningForcing d H.coe_nonneg R.input R.mode R.path)
      volume 0 s := R.integrable.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le H.coe_nonneg]
        exact Icc_subset_Icc le_rfl hs.2)
  let proj : MindState (Fin N) n T Λ →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hc := proj.intervalIntegral_comp_comm hi
  change (∫ u in (0 : ℝ)..s, learningForcing d H.coe_nonneg R.input R.mode R.path u j) =
    (∫ u in (0 : ℝ)..s, learningForcing d H.coe_nonneg R.input R.mode R.path u) j at hc
  change R.start.val j + (∫ u in (0 : ℝ)..s,
    learningForcing d H.coe_nonneg R.input R.mode R.path u) j + 0 = _
  rw [add_zero, hc]

theorem attendedMode_binary (c j : Fin N) : attendedMode c j ∈ ({0, 1} : Set ℝ) := by
  unfold attendedMode
  split_ifs <;> simp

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
def referenceFixedInput (R : LearningReference d H) (u q : Fin N → ℝ) (l : Fin N)
    (s : ℝ) : ℝ :=
  rawInput (fun j ↦ d.drive (u j) (q j) (mindValue (R.path.IccExtend H.coe_nonneg s) j))
    (fun j ↦ d.residue (mindTrace (R.path.IccExtend H.coe_nonneg s) j))
    (mindRelation (R.path.IccExtend H.coe_nonneg s))
    (mindActivity (R.path.IccExtend H.coe_nonneg s)) l

/-- 11.10 (SW6): the useful transformed input at a fixed input and mode. -/
def referenceFixedUseful (R : LearningReference d H) (u q : Fin N → ℝ) (i : Fin N)
    (s : ℝ) : ℝ :=
  d.transform.ψ (referenceFixedInput R u q i s)

/-- 11.10 (SW6): the rest of the pool at a fixed input and mode. -/
def referenceFixedRest (R : LearningReference d H) (u q : Fin N → ℝ) (i : Fin N)
    (s : ℝ) : ℝ :=
  d.activity.σ + ∑ l ∈ Finset.univ.erase i, d.transform.ψ (referenceFixedInput R u q l s)

theorem referenceUseful_eq_fixed (R : LearningReference d H) {u q : Fin N → ℝ}
    {s : ℝ} (hs : R.input s = u ∧ R.mode s = q) (i : Fin N) :
    referenceUseful R i s = referenceFixedUseful R u q i s := by
  unfold referenceUseful referenceFixedUseful referenceFixedInput
    assembledInputs
  rw [hs.1, hs.2]

theorem referenceRest_eq_fixed (R : LearningReference d H) {u q : Fin N → ℝ}
    {s : ℝ} (hs : R.input s = u ∧ R.mode s = q) (i : Fin N) :
    referenceRest R i s = referenceFixedRest R u q i s := by
  unfold referenceRest referenceFixedRest referenceFixedInput
    assembledInputs
  rw [hs.1, hs.2]

theorem referenceExtend_norm_le (R : LearningReference d H) (s : ℝ) :
    ‖R.path.IccExtend H.coe_nonneg s‖ ≤ ‖R.path‖ :=
  R.path.norm_coe_le_norm _

theorem referenceExtend_physical (R : LearningReference d H) (s : ℝ) :
    PhysicalMindState (R.path.IccExtend H.coe_nonneg s) :=
  R.physical _

/-- 11.10 (SW7), on merely Lipschitz branches: at a fixed nonnegative input and binary mode, each
complete raw input of the reference is absolutely continuous on [a,b] in [0,H]. -/
theorem referenceFixedInput_ac (R : LearningReference d H)
    (hreg : PhysicalCoefficientRegularity d) {u q : Fin N → ℝ} (hu : 0 ≤ u)
    (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) (l : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ H) :
    AbsolutelyContinuousOnInterval (referenceFixedInput R u q l) a b := by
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
    · have := (norm_mindValue_le (st s) l).trans (referenceExtend_norm_le R s)
      linarith [norm_nonneg (u l)]
  -- the residue term
  have hres : AbsolutelyContinuousOnInterval
      (fun s ↦ d.residue (mindTrace (st s) l)) a b := by
    obtain ⟨K, hK⟩ := hreg.residue (‖R.path‖ + 1) (by positivity)
    have hr : AbsolutelyContinuousOnInterval (fun s ↦ mindTrace (st s) l) a b :=
      ac_pi fun r ↦ hcoord (.inr (.inr (.inr (l, r))))
    refine hK.comp_absolutelyContinuousOnInterval ?_ hr
    intro s _
    refine ⟨fun r ↦ (referenceExtend_physical R s).2 l r, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := (norm_mindTrace_le (st s) l).trans (referenceExtend_norm_le R s)
    linarith
  -- the incoming relations
  have hrel : AbsolutelyContinuousOnInterval
      (fun s ↦ ∑ j, mindRelation (st s) l j * mindActivity (st s) j) a b :=
    ac_finset_sum _ fun j _ ↦ (hcoord (.inl (l, j))).fun_mul (hcoord (.inr (.inl j)))
  exact (hdrive.fun_add hres).fun_add hrel

/-- 11.10 (SW6)-(SW7): the transformed inputs and the rest of the pool at a fixed nonnegative
input and binary mode are absolutely continuous on [a,b] in [0,H], given the admitted
Lipschitz bound of the transform on bounded sets. -/
theorem referenceFixed_ac (R : LearningReference d H)
    (hreg : PhysicalCoefficientRegularity d) (hψ : LipschitzOnBalls d.transform.ψ univ)
    {u q : Fin N → ℝ} (hu : 0 ≤ u) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ H) :
    (∀ l, AbsolutelyContinuousOnInterval (referenceFixedUseful R u q l) a b) ∧
    ∀ i, AbsolutelyContinuousOnInterval (referenceFixedRest R u q i) a b := by
  have huse (l : Fin N) : AbsolutelyContinuousOnInterval (referenceFixedUseful R u q l) a b := by
    have hI := referenceFixedInput_ac R hreg hu hq l ha hab hb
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
def referencePathInput (R : LearningReference d H) (w : ℝ → Fin N → ℝ)
    (q : Fin N → ℝ) (l : Fin N) (s : ℝ) : ℝ :=
  rawInput (fun j ↦ d.drive (w s j) (q j) (mindValue (R.path.IccExtend H.coe_nonneg s) j))
    (fun j ↦ d.residue (mindTrace (R.path.IccExtend H.coe_nonneg s) j))
    (mindRelation (R.path.IccExtend H.coe_nonneg s))
    (mindActivity (R.path.IccExtend H.coe_nonneg s)) l

/-- 11.12 (SB1)-(SB2), merely Lipschitz branches: along an absolutely continuous nonnegative
world-input path and a binary mode, each complete raw input of the reference is absolutely
continuous on [a,b] in [0,H]. -/
theorem referencePathInput_ac (R : LearningReference d H)
    (hreg : PhysicalCoefficientRegularity d) {w : ℝ → Fin N → ℝ} {q : Fin N → ℝ} {a b : ℝ}
    (hw : ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w s j) a b)
    (hwnn : ∀ s ∈ uIcc a b, 0 ≤ w s) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ)) (l : Fin N)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    AbsolutelyContinuousOnInterval (referencePathInput R w q l) a b := by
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
    · have := (norm_mindValue_le (st s) l).trans (referenceExtend_norm_le R s)
      linarith [abs_nonneg Mw]
  have hres : AbsolutelyContinuousOnInterval
      (fun s ↦ d.residue (mindTrace (st s) l)) a b := by
    obtain ⟨K, hK⟩ := hreg.residue (‖R.path‖ + 1) (by positivity)
    have hr : AbsolutelyContinuousOnInterval (fun s ↦ mindTrace (st s) l) a b :=
      ac_pi fun r ↦ hcoord (.inr (.inr (.inr (l, r))))
    refine hK.comp_absolutelyContinuousOnInterval ?_ hr
    intro s _
    refine ⟨fun r ↦ (referenceExtend_physical R s).2 l r, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := (norm_mindTrace_le (st s) l).trans (referenceExtend_norm_le R s)
    linarith
  have hrel : AbsolutelyContinuousOnInterval
      (fun s ↦ ∑ j, mindRelation (st s) l j * mindActivity (st s) j) a b :=
    ac_finset_sum _ fun j _ ↦ (hcoord (.inl (l, j))).fun_mul (hcoord (.inr (.inl j)))
  exact (hdrive.fun_add hres).fun_add hrel

/-- 11.12 (SB4)-(SB6), 11.13 (SI8): the useful transformed input along a world-input path w and a
fixed focus mode q. -/
def referencePathUseful (R : LearningReference d H) (w : ℝ → Fin N → ℝ)
    (q : Fin N → ℝ) (i : Fin N) (s : ℝ) : ℝ :=
  d.transform.ψ (referencePathInput R w q i s)

/-- 11.12 (SB4)-(SB6), 11.13 (SI8): the rest of the pool along a world-input path w and a fixed
focus mode q. -/
def referencePathRest (R : LearningReference d H) (w : ℝ → Fin N → ℝ)
    (q : Fin N → ℝ) (i : Fin N) (s : ℝ) : ℝ :=
  d.activity.σ + ∑ l ∈ Finset.univ.erase i, d.transform.ψ (referencePathInput R w q l s)

theorem referenceUseful_eq_path (R : LearningReference d H) {w : ℝ → Fin N → ℝ}
    {q : Fin N → ℝ} {s : ℝ} (hs : R.input s = w s ∧ R.mode s = q) (i : Fin N) :
    referenceUseful R i s = referencePathUseful R w q i s := by
  unfold referenceUseful referencePathUseful referencePathInput
    assembledInputs
  rw [hs.1, hs.2]

theorem referenceRest_eq_path (R : LearningReference d H) {w : ℝ → Fin N → ℝ}
    {q : Fin N → ℝ} {s : ℝ} (hs : R.input s = w s ∧ R.mode s = q) (i : Fin N) :
    referenceRest R i s = referencePathRest R w q i s := by
  unfold referenceRest referencePathRest referencePathInput
    assembledInputs
  rw [hs.1, hs.2]

/-- 11.12 (SB4)-(SB6), 11.13 (SI8): along an absolutely continuous nonnegative world-input path
and a binary mode, the transformed inputs and the rest of the pool are absolutely continuous on
[a,b] in [0,H], given the admitted Lipschitz bound of the transform on bounded sets. -/
theorem referencePath_ac (R : LearningReference d H)
    (hreg : PhysicalCoefficientRegularity d) (hψ : LipschitzOnBalls d.transform.ψ univ)
    {w : ℝ → Fin N → ℝ} {q : Fin N → ℝ} {a b : ℝ}
    (hw : ∀ j, AbsolutelyContinuousOnInterval (fun s ↦ w s j) a b)
    (hwnn : ∀ s ∈ uIcc a b, 0 ≤ w s) (hq : ∀ j, q j ∈ ({0, 1} : Set ℝ))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    (∀ l, AbsolutelyContinuousOnInterval (referencePathUseful R w q l) a b) ∧
    ∀ i, AbsolutelyContinuousOnInterval (referencePathRest R w q i) a b := by
  have huse (l : Fin N) : AbsolutelyContinuousOnInterval (referencePathUseful R w q l) a b := by
    have hI := referencePathInput_ac R hreg hw hwnn hq l ha hab hb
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

theorem ac_rate_envelope {f : ℝ → ℝ} {H lo hi : ℝ} (hf : AbsolutelyContinuousOnInterval f 0 H)
    (hb : ∀ᵐ u, u ∈ Icc 0 H → lo ≤ deriv f u ∧ deriv f u ≤ hi) {t : ℝ} (ht : t ∈ Icc 0 H) :
    f 0 + lo * t ≤ f t ∧ f t ≤ f 0 + hi * t := by
  have hft : AbsolutelyContinuousOnInterval f 0 t := hf.mono (by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2)
  have hftc := hft.integral_deriv_eq_sub
  have hint := hft.intervalIntegrable_deriv
  have hae : ∀ᵐ u ∂(volume.restrict (Icc 0 t)), lo ≤ deriv f u ∧ deriv f u ≤ hi := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hb] with u hu hut
    exact hu ⟨hut.1, hut.2.trans ht.2⟩
  have h1 : ∫ _ in (0:ℝ)..t, lo ≤ ∫ u in (0:ℝ)..t, deriv f u :=
    intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const hint
      (hae.mono fun u hu ↦ hu.1)
  have h2 : ∫ u in (0:ℝ)..t, deriv f u ≤ ∫ _ in (0:ℝ)..t, hi :=
    intervalIntegral.integral_mono_ae_restrict ht.1 hint intervalIntegrable_const
      (hae.mono fun u hu ↦ hu.2)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1 h2
  constructor <;> linarith

theorem reserve_family_loss_ac {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (reserve : I → ℝ → ℝ) (dlo dhi : I → ℝ) {H : ℝ}
    (hac : ∀ j ∈ s, AbsolutelyContinuousOnInterval (reserve j) 0 H)
    (hb : ∀ j ∈ s, ∀ᵐ u, u ∈ Icc 0 H →
      -dhi j ≤ deriv (reserve j) u ∧ deriv (reserve j) u ≤ -dlo j)
    (hlo : ∀ j ∈ s, 0 < dlo j) :
    (∀ t ∈ Icc 0 H, t < s.sup' hs (fun j ↦ max (reserve j 0) 0 / dhi j) →
      ∃ j ∈ s, 0 < reserve j t) ∧
    (∀ t ∈ Icc 0 H, s.sup' hs (fun j ↦ max (reserve j 0) 0 / dlo j) ≤ t →
      ∀ j ∈ s, reserve j t ≤ 0) := by
  have env (j : I) (hj : j ∈ s) (t : ℝ) (ht : t ∈ Icc 0 H) :
      reserve j 0 - dhi j * t ≤ reserve j t ∧ reserve j t ≤ reserve j 0 - dlo j * t := by
    have h := ac_rate_envelope (hac j hj) (hb j hj) ht
    constructor <;> linarith [h.1, h.2]
  constructor
  · intro t ht hlt
    obtain ⟨j, hj, hjt⟩ := (Finset.lt_sup'_iff hs).mp hlt
    have hq : 0 < max (reserve j 0) 0 / dhi j := lt_of_le_of_lt ht.1 hjt
    have hpos : 0 < dhi j := by
      rcases (div_pos_iff.mp hq) with h | h
      · exact h.2
      · exact absurd h.1 (not_lt.mpr (le_max_right _ _))
    have hm : t * dhi j < max (reserve j 0) 0 := (lt_div_iff₀ hpos).mp hjt
    have hr : 0 < reserve j 0 := by
      by_contra hn
      rw [max_eq_right (not_lt.mp hn)] at hm
      nlinarith [ht.1]
    rw [max_eq_left hr.le] at hm
    exact ⟨j, hj, by linarith [(env j hj t ht).1]⟩
  · intro t ht hle j hj
    have hjt := (Finset.sup'_le_iff hs _).mp hle j hj
    have hm : max (reserve j 0) 0 ≤ t * dlo j := (div_le_iff₀ (hlo j hj)).mp hjt
    have hr := le_max_left (reserve j 0) 0
    linarith [(env j hj t ht).2]

theorem ac_integral_bounds {G lo hi : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hG : AbsolutelyContinuousOnInterval G p q) (hlo : IntervalIntegrable lo volume p q)
    (hhi : IntervalIntegrable hi volume p q)
    (hb : ∀ᵐ s, s ∈ Icc p q → lo s ≤ deriv G s ∧ deriv G s ≤ hi s) {t : ℝ} (ht : t ∈ Icc p q) :
    G p + (∫ s in p..t, lo s) ≤ G t ∧ G t ≤ G p + ∫ s in p..t, hi s := by
  have hsub : uIcc p t ⊆ uIcc p q := by
    rw [uIcc_of_le ht.1, uIcc_of_le hpq]; exact Icc_subset_Icc le_rfl ht.2
  have hGt := hG.mono hsub
  have hftc := hGt.integral_deriv_eq_sub
  have hint := hGt.intervalIntegrable_deriv
  have hae : ∀ᵐ s ∂(volume.restrict (Icc p t)), lo s ≤ deriv G s ∧ deriv G s ≤ hi s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hb] with s hs hst
    exact hs ⟨hst.1, hst.2.trans ht.2⟩
  have h1 := intervalIntegral.integral_mono_ae_restrict ht.1 (hlo.mono_set hsub) hint
    (hae.mono fun s hs ↦ hs.1)
  have h2 := intervalIntegral.integral_mono_ae_restrict ht.1 hint (hhi.mono_set hsub)
    (hae.mono fun s hs ↦ hs.2)
  constructor <;> linarith

theorem piecewise_accumulate {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hmono : ∀ k, e k ≤ e (k + 1))
    (G : ℕ → ℝ → ℝ) (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 (e K))
    (hhi : IntervalIntegrable hi volume 0 (e K)) (jlo jhi : ℕ → ℝ)
    (hac : ∀ k < K, AbsolutelyContinuousOnInterval (G k) (e k) (e (k + 1)))
    (hrate : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      lo s ≤ deriv (G k) s ∧ deriv (G k) s ≤ hi s)
    (hjump : ∀ k, 0 < k → k < K →
      jlo k ≤ G k (e k) - G (k - 1) (e k) ∧ G k (e k) - G (k - 1) (e k) ≤ jhi k) :
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      G 0 0 + (∫ s in (0:ℝ)..t, lo s) + ∑ m ∈ Finset.Ioc 0 k, jlo m ≤ G k t ∧
      G k t ≤ G 0 0 + (∫ s in (0:ℝ)..t, hi s) + ∑ m ∈ Finset.Ioc 0 k, jhi m := by
  have emono : Monotone e := monotone_nat_of_le_succ hmono
  have hpos : ∀ k, 0 ≤ e k := fun k ↦ he0 ▸ emono (Nat.zero_le k)
  have hsubK {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ e K) : uIcc a b ⊆ uIcc 0 (e K) := by
    rw [uIcc_of_le hab, uIcc_of_le ((ha.trans hab).trans hb)]; exact Icc_subset_Icc ha hb
  intro k
  induction k with
  | zero =>
    intro hk t ht
    have hK1 : e 1 ≤ e K := emono (by omega)
    have hb := ac_integral_bounds (hmono 0) (hac 0 hk)
      (hlo.mono_set (hsubK (hpos 0) (hmono 0) hK1)) (hhi.mono_set (hsubK (hpos 0) (hmono 0) hK1))
      (hrate 0 hk) ht
    simp only [he0, Finset.Ioc_self, Finset.sum_empty, add_zero] at hb ⊢
    exact hb
  | succ k ih =>
    intro hk t ht
    have hk' : k < K := by omega
    have hKk2 : e (k + 1 + 1) ≤ e K := emono (by omega)
    have hKk1 : e (k + 1) ≤ e K := emono (by omega)
    have hprev := ih hk' (e (k + 1)) ⟨hmono k, le_rfl⟩
    have hpiece := ac_integral_bounds (hmono (k + 1)) (hac (k + 1) hk)
      (hlo.mono_set (hsubK (hpos _) (hmono _) hKk2)) (hhi.mono_set (hsubK (hpos _) (hmono _) hKk2))
      (hrate (k + 1) hk) ht
    have hj := hjump (k + 1) (Nat.succ_pos k) hk
    simp only [Nat.add_sub_cancel] at hj
    have htK : t ≤ e K := ht.2.trans hKk2
    have hsplit (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 (e K)) :
        (∫ s in (0:ℝ)..t, f s) = (∫ s in (0:ℝ)..e (k + 1), f s) + ∫ s in e (k + 1)..t, f s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.mono_set (hsubK le_rfl (hpos _) hKk1)) (hf.mono_set (hsubK (hpos _) ht.1 htK))).symm
    rw [hsplit lo hlo, hsplit hi hhi, Finset.sum_Ioc_succ_top (Nat.zero_le k),
      Finset.sum_Ioc_succ_top (Nat.zero_le k)]
    constructor <;> linarith [hprev.1, hprev.2, hpiece.1, hpiece.2, hj.1, hj.2]

theorem sum_range_succ_eq_add_Ioc (a : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), a m = a 0 + ∑ m ∈ Finset.Ioc 0 k, a m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le k)]
    ring

theorem actual_accumulate {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (S : ℝ → ℝ) (G : ℕ → ℝ → ℝ) (lo hi : ℝ → ℝ) (hlo : IntervalIntegrable lo volume 0 (e K))
    (hhi : IntervalIntegrable hi volume 0 (e K)) (alo ahi blo bhi : ℕ → ℝ)
    (hac : ∀ k < K, AbsolutelyContinuousOnInterval (G k) (e k) (e (k + 1)))
    (hagree : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), S s = G k s)
    (hrate : ∀ k < K, ∀ᵐ s, s ∈ Icc (e k) (e (k + 1)) →
      lo s ≤ deriv (G k) s ∧ deriv (G k) s ≤ hi s)
    (hout : ∀ k < K, alo k ≤ G k (e k) - S (e k) ∧ G k (e k) - S (e k) ≤ ahi k)
    (hin : ∀ k, 0 < k → k ≤ K →
      blo k ≤ S (e k) - G (k - 1) (e k) ∧ S (e k) - G (k - 1) (e k) ≤ bhi k) :
    (∀ k < K, ∀ t ∈ Ioo (e k) (e (k + 1)),
      S 0 + (∫ s in (0:ℝ)..t, lo s) + ∑ m ∈ Finset.range (k + 1), alo m +
          ∑ m ∈ Finset.Ioc 0 k, blo m ≤ S t ∧
      S t ≤ S 0 + (∫ s in (0:ℝ)..t, hi s) + ∑ m ∈ Finset.range (k + 1), ahi m +
          ∑ m ∈ Finset.Ioc 0 k, bhi m) ∧
    (∀ k, 0 < k → k ≤ K →
      S 0 + (∫ s in (0:ℝ)..e k, lo s) + ∑ m ∈ Finset.range k, alo m +
          ∑ m ∈ Finset.Ioc 0 k, blo m ≤ S (e k) ∧
      S (e k) ≤ S 0 + (∫ s in (0:ℝ)..e k, hi s) + ∑ m ∈ Finset.range k, ahi m +
          ∑ m ∈ Finset.Ioc 0 k, bhi m) := by
  have hb := piecewise_accumulate e he0 (fun k ↦ (hlt k).le) G lo hi hlo hhi
    (fun m ↦ alo m + blo m) (fun m ↦ ahi m + bhi m) hac hrate (fun m hm0 hmK ↦ by
      have h1 := hout m hmK
      have h2 := hin m hm0 hmK.le
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  constructor
  · intro k hk t ht
    have hG0 := hout 0 (by omega)
    rw [he0] at hG0
    have hbk := hb k hk t ⟨ht.1.le, ht.2.le⟩
    rw [hagree k hk t ht]
    simp only [Finset.sum_add_distrib] at hbk
    rw [sum_range_succ_eq_add_Ioc alo k, sum_range_succ_eq_add_Ioc ahi k]
    constructor <;> linarith [hbk.1, hbk.2, hG0.1, hG0.2]
  · intro k hk0 hkK
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hG0 := hout 0 (by omega)
    rw [he0] at hG0
    have hbk := hb j (by omega) (e (j + 1)) ⟨(hlt j).le, le_rfl⟩
    have hin1 := hin (j + 1) hk0 hkK
    simp only [Nat.add_sub_cancel] at hin1
    simp only [Finset.sum_add_distrib] at hbk
    rw [sum_range_succ_eq_add_Ioc alo j, sum_range_succ_eq_add_Ioc ahi j,
      Finset.sum_Ioc_succ_top (Nat.zero_le j), Finset.sum_Ioc_succ_top (Nat.zero_le j)]
    constructor <;> linarith [hbk.1, hbk.2, hG0.1, hG0.2, hin1.1, hin1.2]

theorem ae_ne_point (c : ℝ) : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ c := by
  rw [ae_iff]
  simp

theorem accumulated_identity {K : ℕ} (e : ℕ → ℝ) (he0 : e 0 = 0) (hlt : ∀ k, e k < e (k + 1))
    (G : ℕ → ℝ → ℝ) (S : ℝ → ℝ)
    (hac : ∀ k < K, AbsolutelyContinuousOnInterval (G k) (e k) (e (k + 1)))
    (hagree : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), S s = G k s) :
    IntervalIntegrable (deriv S) volume 0 (e K) ∧
    ∀ k < K, ∀ t ∈ Icc (e k) (e (k + 1)),
      G k t = G 0 0 + (∫ s in (0:ℝ)..t, deriv S s) +
        ∑ m ∈ Finset.Ioc 0 k, (G m (e m) - G (m - 1) (e m)) := by
  have hderiv : ∀ k < K, ∀ s ∈ Ioo (e k) (e (k + 1)), deriv (G k) s = deriv S s := by
    intro k hk s hs
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact (hagree k hk r hr).symm
  have hint : IntervalIntegrable (deriv S) volume 0 (e K) := by
    rw [← he0]
    apply IntervalIntegrable.trans_iterate
    intro k hk
    apply (hac k hk).intervalIntegrable_deriv.congr_uIoo
    intro s hs
    rw [uIoo_of_le (hlt k).le] at hs
    exact hderiv k hk s hs
  refine ⟨hint, ?_⟩
  have hb := piecewise_accumulate e he0 (fun k ↦ (hlt k).le) G (deriv S) (deriv S) hint hint
    (fun m ↦ G m (e m) - G (m - 1) (e m)) (fun m ↦ G m (e m) - G (m - 1) (e m)) hac
    (fun k hk ↦ by
      filter_upwards [ae_ne_point (e k), ae_ne_point (e (k + 1))] with s h1 h2 hs
      have hs' : s ∈ Ioo (e k) (e (k + 1)) := ⟨lt_of_le_of_ne hs.1 (Ne.symm h1),
        lt_of_le_of_ne hs.2 h2⟩
      rw [hderiv k hk s hs']
      exact ⟨le_rfl, le_rfl⟩)
    (fun k _ _ ↦ ⟨le_rfl, le_rfl⟩)
  intro k hk t ht
  exact le_antisymm (hb k hk t ht).2 (hb k hk t ht).1


end
end MindFormal.GivenHistoryRecords.ReferenceMath
