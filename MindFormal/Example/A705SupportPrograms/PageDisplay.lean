import MindFormal.Example.A705SupportPrograms.PageWorld
import MindFormal.Example.A705SupportPrograms.PageCoefficients
import MindFormal.Example.PageBankState
import MindFormal.Tools.A705SupportPrograms.TraceCompare

set_option linter.style.header false
set_option linter.style.longLine false

/-! 25.7 part 2, the first display: on the event that the twelve activity/relation innovations
stay within `𝔟 = 10⁻⁹` of zero, the offered content's activity and trace rise, the two
addresses stay silent, and every relation stays small; the full writers, gain, values, focus,
acts and returns all run. -/
namespace MindFormal.A705SupportPrograms.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- The preparation allowance `𝔟`. -/
def bPrep : ℝ := 1 / 10 ^ 9

/-- The twelve activity/relation innovations stay within `b` of zero through `T`. -/
def SmallNoise (G : PhysicalGlobalData 3 2 Unit Unit) (T b : ℝ) : Prop :=
  ∀ r ∈ Icc 0 T, (∀ i, |G.driver r.toNNReal (.inr (.inl i))| ≤ b) ∧
    ∀ i j, |G.driver r.toNNReal (.inl (i, j))| ≤ b

theorem SmallNoise.act_incr {G : PhysicalGlobalData 3 2 Unit Unit} {T b : ℝ}
    (h : SmallNoise G T b) {a : ℝ} (ha : a ∈ Icc 0 T) :
    ∀ r ∈ Icc a T, ∀ i, |G.driver r.toNNReal (.inr (.inl i)) -
      G.driver a.toNNReal (.inr (.inl i))| ≤ 2 * b := fun r hr i ↦
  (abs_sub _ _).trans (by linarith [(h r ⟨ha.1.trans hr.1, hr.2⟩).1 i, (h a ha).1 i])

theorem SmallNoise.rel_incr {G : PhysicalGlobalData 3 2 Unit Unit} {T b : ℝ}
    (h : SmallNoise G T b) {a : ℝ} (ha : a ∈ Icc 0 T) :
    ∀ r ∈ Icc a T, ∀ i j, |G.driver r.toNNReal (.inl (i, j)) -
      G.driver a.toNNReal (.inl (i, j))| ≤ 2 * b := fun r hr i j ↦
  (abs_sub _ _).trans (by linarith [(h r ⟨ha.1.trans hr.1, hr.2⟩).2 i j, (h a ha).2 i j])

variable {Ω : Type*} [MeasurableSpace Ω] (ς : ℝ) (hς : 0 < ς)
  (G : EquationGround Ω (PageFamily.Coord 3)) (hG : CompletedEquationGround G) (H : ℝ≥0)
  (W : ConstructedWorld (PageFamily.mind (PageBank.parameters ς hς)) G) (ω : Ω)

local notation "run" => StateExperiment.supportHistory
  (PageBank.experimentWorld noProgram ς hς G hG H W) ω

theorem start_zero : (run).state 0 = 0 :=
  PageBank.start_zero noProgram ς hς G hG H W ω

theorem target_lt (i : Fin 3) (r : ℝ) : 0 ≤ (run).target i r ∧ (run).target i r < 9 / 10 := by
  have h := (run).target_bounds i r
  change 0 ≤ (run).target i r ∧ (run).target i r < 1 - (1 / 10 : ℝ) at h
  exact ⟨h.1, by linarith [h.2]⟩

/-- D4 at rate one along the run: the increment integrates activity minus trace. -/
theorem trace_increment (i : Fin 3) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    mindTrace ((run).state t) i () - mindTrace ((run).state a) i () =
      ∫ s in a..t, (mindActivity ((run).state s) i - mindTrace ((run).state s) i ()) := by
  have h := physicalGlobal_increment (run) (.inr (.inr (.inr (i, ())))) rfl ha hat
  have hd0 (u : ℝ) : (run).driver u.toNNReal (.inr (.inr (.inr (i, ())))) = 0 :=
    (run).driver_trace u.toNNReal i ()
  rw [hd0, hd0, sub_self, add_zero] at h
  refine h.trans ?_
  congr 1
  funext s
  change (run).data.rate () * _ = _
  rw [show (run).data.rate () = 1 from rfl, one_mul]

theorem activity_continuous (i : Fin 3) : Continuous fun s ↦ mindActivity ((run).state s) i :=
  (continuous_apply _).comp (run).state.continuous

theorem trace_continuous (i : Fin 3) : Continuous fun s ↦ mindTrace ((run).state s) i () :=
  (continuous_apply _).comp (run).state.continuous

/-- Two-sided D4 envelope along the run. -/
theorem trace_between_run (i : Fin 3) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) {lo hi : ℝ → ℝ}
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hb : ∀ s ∈ Icc a t, lo s ≤ mindActivity ((run).state s) i ∧
      mindActivity ((run).state s) i ≤ hi s) :
    Real.exp (-(t - a)) * mindTrace ((run).state a) i () +
        ∫ s in a..t, Real.exp (-(t - s)) * lo s ≤ mindTrace ((run).state t) i () ∧
      mindTrace ((run).state t) i () ≤ Real.exp (-(t - a)) * mindTrace ((run).state a) i () +
        ∫ s in a..t, Real.exp (-(t - s)) * hi s :=
  trace_between (activity_continuous ς hς G hG H W ω i) (trace_continuous ς hς G hG H W ω i)
    hlo hhi hat (fun _ hs ↦ trace_increment ς hς G hG H W ω i ha hs.1) hb


theorem noise_from_zero (hn : SmallNoise (run) (3 / 2) bPrep) {t : ℝ} (ht : t ∈ Icc 0 (3 / 2)) :
    ∀ r ∈ Icc 0 t, ∀ i, |(run).driver r.toNNReal (.inr (.inl i)) -
      (run).driver (0 : ℝ).toNNReal (.inr (.inl i))| ≤ bPrep := by
  intro r hr i
  have h1 := (hn r ⟨hr.1, hr.2.trans ht.2⟩).1 i
  have h0 : (run).driver (0 : ℝ).toNNReal (.inr (.inl i)) = 0 := by
    rw [Real.toNNReal_zero, (run).driver_zero]; rfl
  rw [h0, sub_zero]
  exact h1

theorem rel_noise_from_zero (hn : SmallNoise (run) (3 / 2) bPrep) {t : ℝ}
    (ht : t ∈ Icc 0 (3 / 2)) :
    ∀ r ∈ Icc 0 t, ∀ i j, |(run).driver r.toNNReal (.inl (i, j)) -
      (run).driver (0 : ℝ).toNNReal (.inl (i, j))| ≤ bPrep := by
  intro r hr i j
  have h1 := (hn r ⟨hr.1, hr.2.trans ht.2⟩).2 i j
  have h0 : (run).driver (0 : ℝ).toNNReal (.inl (i, j)) = 0 := by
    rw [Real.toNNReal_zero, (run).driver_zero]; rfl
  rw [h0, sub_zero]
  exact h1

theorem bPrep_nonneg : (0 : ℝ) ≤ bPrep := by unfold bPrep; positivity

theorem act_zero (i : Fin 3) : mindActivity ((run).state 0) i = 0 := by
  rw [start_zero ς hς G hG H W ω]; rfl

/-- Every activity stays below `.9 + 2𝔟` through the preparation horizon. -/
theorem act_le (hn : SmallNoise (run) (3 / 2) bPrep) {t : ℝ} (ht : t ∈ Icc 0 (3 / 2))
    (i : Fin 3) : mindActivity ((run).state t) i ≤ 9 / 10 + 2 * bPrep := by
  have hb := ((run).activity_from_bounds i le_rfl ht.1 (lo := 0) (hi := 9 / 10)
    (b := bPrep) le_rfl (by norm_num) (by norm_num) bPrep_nonneg
    (fun r _ ↦ ⟨(target_lt ς hς G hG H W ω i r).1, (target_lt ς hς G hG H W ω i r).2.le⟩)
    (fun r hr ↦ noise_from_zero ς hς G hG H W ω hn ht r hr i)).2
  rw [act_zero ς hς G hG H W ω] at hb
  have he : 0 < Real.exp (-(run).data.activity.ν * (t - 0)) := Real.exp_pos _
  unfold referenceActivity at hb
  nlinarith

theorem act_le' (hn : SmallNoise (run) (3 / 2) bPrep) {t : ℝ} (ht : t ∈ Icc 0 (3 / 2))
    (i : Fin 3) : mindActivity ((run).state t) i ≤ 901 / 1000 :=
  (act_le ς hς G hG H W ω hn ht i).trans (by unfold bPrep; norm_num)

/-- Every trace stays below `.901` through the preparation horizon. -/
theorem trace_le' (hn : SmallNoise (run) (3 / 2) bPrep) {t : ℝ} (ht : t ∈ Icc 0 (3 / 2))
    (i : Fin 3) : mindTrace ((run).state t) i () ≤ 901 / 1000 :=
  (run).trace_le ht.1 (X := 901 / 1000) (Xr := 901 / 1000) le_rfl
    (by intro j l; rw [start_zero ς hς G hG H W ω]; norm_num [mindTrace])
    (fun r hr j ↦ act_le' ς hς G hG H W ω hn ⟨hr.1, hr.2.trans ht.2⟩ j) i ()

/-- The display's received input: `600` to `600.001` at the offered content, at most `.001`
elsewhere. -/
def DisplayInput (G' : PhysicalGlobalData 3 2 Unit Unit) : Prop :=
  ∀ r ∈ Ioc (0 : ℝ) 1, 600 ≤ G'.input r 0 ∧ G'.input r 0 ≤ 600001 / 1000 ∧
    ∀ i, i ≠ 0 → G'.input r i ≤ 1 / 1000

/-- Through the display every relation stays below `.071`. -/
theorem display_relations (hn : SmallNoise (run) (3 / 2) bPrep) (hin : DisplayInput (run))
    {t : ℝ} (ht : t ∈ Icc 0 1) (i j : Fin 3) :
    |mindRelation ((run).state t) i j| ≤ 71 / 1000 := by
  let F : ℝ := 600001 / 1000 / 10000 + 99003 / 10000000
  have ht' : t ∈ Icc (0 : ℝ) (3 / 2) := ⟨ht.1, by linarith [ht.2]⟩
  have hh := (run).nonfloor_linear_from
    (fun ij : Fin 3 × Fin 3 ↦ Sum.inl ij) (fun _ ↦ rfl) le_rfl ht.1
    (W := 0) (b := bPrep) (c := 51 / 5000) (F := F)
    le_rfl bPrep_nonneg (by norm_num [F]) (by norm_num)
    (by intro ij; rw [start_zero ς hς G hG H W ω]; simp)
    (fun r hr ij ↦ rel_noise_from_zero ς hς G hG H W ω hn ht' r hr ij.1 ij.2) (by
      intro r hr ij
      have hr' : r ∈ Icc (0 : ℝ) (3 / 2) := ⟨hr.1.le, hr.2.trans ht'.2⟩
      have hb := PageBank.relation_drift_bound hς ((run).state r) ((run).input r) ((run).pulse r)
        (U := 600001 / 1000) ((run).realPath r).property
        (fun k ↦ (act_le' ς hς G hG H W ω hn hr' k).trans (by norm_num))
        (fun k l ↦ norm_le_pi_norm
          (fun kl : Fin 3 × Fin 3 ↦ (run).state r (.inl kl)) (k, l))
        (fun k ↦ ⟨(run).input_nonneg r k, by
          by_cases hk : k = 0
          · subst hk; exact (hin r ⟨hr.1, hr.2.trans ht.2⟩).2.1
          · exact ((hin r ⟨hr.1, hr.2.trans ht.2⟩).2.2 k hk).trans (by norm_num)⟩)
        ((run).pulse_mem r) ij.1 ij.2
      convert hb using 1 <;> first | rfl | (simp only [F]; ring)) (i, j)
  have he := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0 : ℝ) ≤ 51 / 5000) (by norm_num : (51 / 5000 : ℝ) < 1)
  have hle : Real.exp ((51 / 5000) * (t - 0)) ≤ Real.exp (51 / 5000) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have h1 : Real.exp ((51 / 5000) * (t - 0)) ≤ 1 / (1 - 51 / 5000) := hle.trans he
  have h0 : 1 ≤ Real.exp ((51 / 5000) * (t - 0)) := Real.one_le_exp (by nlinarith [ht.1])
  have hb0 : bPrep = 1 / 10 ^ 9 := rfl
  have : (0 + bPrep) * Real.exp ((51 / 5000) * (t - 0)) +
      F * (Real.exp ((51 / 5000) * (t - 0)) - 1) / (51 / 5000) ≤ 71 / 1000 := by
    rw [hb0]
    dsimp only [F]
    norm_num at h1 ⊢
    nlinarith
  exact hh.trans this

/-- The prediction of any row is at most `3 W X` in magnitude. -/
theorem pred_le (z : MindState (Fin 3) 2 Unit Unit) (hz : PhysicalMindState z) (i : Fin 3)
    {Wr X : ℝ} (hW : ∀ j, |mindRelation z i j| ≤ Wr) (hx : ∀ j, mindActivity z j ≤ X) :
    |∑ j, mindRelation z i j * mindActivity z j| ≤ 3 * Wr * X := by
  have hW0 : 0 ≤ Wr := (abs_nonneg _).trans (hW i)
  calc _ ≤ ∑ j, |mindRelation z i j * mindActivity z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, Wr * X := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (hz.1 j)]
        exact mul_le_mul (hW j) (hx j) (hz.1 j) hW0
    _ = _ := by simp; ring

/-- Through the display the two addresses have zero target and the offered content's target
exceeds `.89`. -/
theorem display_targets (hn : SmallNoise (run) (3 / 2) bPrep) (hin : DisplayInput (run))
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (89 / 100 : ℝ) ≤ (run).target 0 r ∧ ∀ i, i ≠ 0 → (run).target i r = 0 := by
  have hr' : r ∈ Icc (0 : ℝ) (3 / 2) := ⟨hr.1.le, by linarith [hr.2]⟩
  have hz := ((run).realPath r).property
  have htr i := (trace_le' ς hς G hG H W ω hn hr' i).trans (show (901 / 1000 : ℝ) ≤ 1 by norm_num)
  have hraw := fun i ↦ raw_bounds hς ((run).state r) hz htr ((run).input r) ((run).pulse r)
    (fun k ↦ (run).input_nonneg r k) ((run).pulse_mem r) i
  have hpred (i : Fin 3) := pred_le ((run).state r) hz i
    (fun j ↦ display_relations ς hς G hG H W ω hn hin ⟨hr.1.le, hr.2⟩ i j)
    (fun j ↦ act_le' ς hς G hG H W ω hn hr' j)
  let J := assembledInputs (run).data ((run).input r) ((run).pulse r) ((run).state r)
  have hJ : 0 ≤ J := fun i ↦ le_max_right _ _
  have hJe (i : Fin 3) : J i = max (corridorRaw (bankData ς hς) ((run).input r) ((run).pulse r)
      ((run).state r) i) 0 := rfl
  have hin' := hin r hr
  have hJ0 : 59978 / 100 ≤ J 0 := by
    rw [hJe]; refine le_trans ?_ (le_max_left _ _)
    have := (abs_le.mp (hpred 0)).1
    linarith [(hraw 0).1, hin'.1]
  have hJi (i : Fin 3) (hi : i ≠ 0) : J i ≤ 218 / 1000 := by
    rw [hJe]; apply max_le _ (by norm_num)
    have := (abs_le.mp (hpred i)).2
    linarith [(hraw i).2, hin'.2.2 i hi]
  have htarget (i : Fin 3) : (run).target i r = normalizedTarget 1 (1 / 10) J i := rfl
  have hsum : ∑ j, J j = J 0 + J 1 + J 2 := by simp [Fin.sum_univ_three]
  constructor
  · rw [htarget]
    have h := target_ge_of J hJ 0 (lo := 59978 / 100) (R := 436 / 1000) (by norm_num) hJ0
      (by rw [hsum]; linarith [hJi 1 (by decide), hJi 2 (by decide)])
    linarith [show (89 / 100 : ℝ) ≤ 59978 / 100 / (1 + 59978 / 100 + 436 / 1000) - 1 / 10 by norm_num]
  · intro i hi
    rw [htarget]
    apply target_zero_of J hJ i
    rw [hsum]
    have h1 := hJi i hi
    have hJ1 : (0 : ℝ) ≤ J 1 := hJ 1
    have hJ2 : (0 : ℝ) ≤ J 2 := hJ 2
    have hJ1' := hJi 1 (by decide)
    have hJ2' := hJi 2 (by decide)
    fin_cases i
    · exact absurd rfl hi
    · change 10 * J 1 ≤ 1 + (J 0 + J 1 + J 2); linarith
    · change 10 * J 2 ≤ 1 + (J 0 + J 1 + J 2); linarith

theorem display_silent (hn : SmallNoise (run) (3 / 2) bPrep) (hin : DisplayInput (run))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) (hi : i ≠ 0) :
    mindActivity ((run).state t) i ≤ 2 * bPrep := by
  have ht' : t ∈ Icc (0 : ℝ) (3 / 2) := ⟨ht.1, by linarith [ht.2]⟩
  have hb := ((run).activity_from_bounds i le_rfl ht.1 (lo := 0) (hi := 0) (b := bPrep)
    le_rfl le_rfl le_rfl bPrep_nonneg
    (fun r hr ↦ by
      rw [(display_targets ς hς G hG H W ω hn hin ⟨hr.1, hr.2.trans ht.2⟩).2 i hi]
      exact ⟨le_rfl, le_rfl⟩)
    (fun r hr ↦ noise_from_zero ς hς G hG H W ω hn ht' r hr i)).2
  rw [act_zero ς hς G hG H W ω] at hb
  unfold referenceActivity at hb
  linarith

theorem display_offered (hn : SmallNoise (run) (3 / 2) bPrep) (hin : DisplayInput (run))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (89 / 100) * (1 - Real.exp (-100 * t)) - 2 * bPrep ≤ mindActivity ((run).state t) 0 ∧
      mindActivity ((run).state t) 0 ≤ (9 / 10) * (1 - Real.exp (-100 * t)) + 2 * bPrep := by
  have ht' : t ∈ Icc (0 : ℝ) (3 / 2) := ⟨ht.1, by linarith [ht.2]⟩
  have hb := ((run).activity_from_bounds 0 le_rfl ht.1 (lo := 89 / 100) (hi := 9 / 10) (b := bPrep)
    (by norm_num) (by norm_num) (by norm_num) bPrep_nonneg
    (fun r hr ↦ ⟨(display_targets ς hς G hG H W ω hn hin ⟨hr.1, hr.2.trans ht.2⟩).1,
      (target_lt ς hς G hG H W ω 0 r).2.le⟩)
    (fun r hr ↦ noise_from_zero ς hς G hG H W ω hn ht' r hr 0))
  rw [act_zero ς hς G hG H W ω] at hb
  have hν : (run).data.activity.ν = 100 := rfl
  unfold referenceActivity at hb
  rw [hν] at hb
  simp only [sub_zero] at hb
  constructor <;> linarith [hb.1, hb.2]

/-- `J = (1 - e⁻¹) - (e⁻¹ - e⁻¹⁰⁰)/99`, the display's trace integral of the unit rise. -/
def traceRise : ℝ := (1 - Real.exp (-1)) - (Real.exp (-1) - Real.exp (-100)) / 99

theorem traceRise_bounds : (6284045 / 10000000 : ℝ) < traceRise ∧ traceRise < 6284047 / 10000000 := by
  have h1 : Real.exp (-1) < 3678795 / 10000000 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have h2 : 3678794 / 10000000 < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_lt_d9]
  have h3 : Real.exp (-100) < Real.exp (-20) := Real.exp_lt_exp.mpr (by norm_num)
  have h4 := PageBank.exp_neg_twenty_bound
  have h5 := Real.exp_pos (-100)
  unfold traceRise
  constructor <;> nlinarith

/-- At the end of the display the offered content's trace lies in `(.55928, .56557)`, and the
two addresses' traces are at most `2𝔟` throughout. -/
theorem display_traces (hn : SmallNoise (run) (3 / 2) bPrep) (hin : DisplayInput (run)) :
    (55928 / 100000 : ℝ) < mindTrace ((run).state 1) 0 () ∧
      mindTrace ((run).state 1) 0 () < 56557 / 100000 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, i ≠ 0 → mindTrace ((run).state t) i () ≤ 2 * bPrep := by
  have hr0 (i : Fin 3) : mindTrace ((run).state 0) i () = 0 := by
    rw [start_zero ς hς G hG H W ω]; rfl
  have hcont (c e : ℝ) : Continuous (fun s : ℝ ↦ c * (1 - Real.exp (-100 * (s - 0))) + e) := by
    fun_prop
  have hA := trace_between_run ς hς G hG H W ω 0 le_rfl zero_le_one
    (lo := fun s ↦ (89 / 100) * (1 - Real.exp (-100 * (s - 0))) + (-(2 * bPrep)))
    (hi := fun s ↦ (9 / 10) * (1 - Real.exp (-100 * (s - 0))) + 2 * bPrep)
    (hcont _ _) (hcont _ _) (fun s hs ↦ by
      have h := display_offered ς hς G hG H W ω hn hin hs
      simp only [sub_zero]
      constructor <;> linarith [h.1, h.2])
  rw [hr0, mul_zero, zero_add, zero_add, envelope_average _ _ _ _ _ (by norm_num),
    envelope_average _ _ _ _ _ (by norm_num)] at hA
  have hJ := traceRise_bounds
  have hrise : Real.exp (-(1 - 0)) * (Real.exp ((1 - 100) * (1 - 0)) - 1) / (1 - 100) =
      (Real.exp (-1) - Real.exp (-100)) / 99 := by
    rw [show -(1 - 0 : ℝ) = -1 by norm_num, show ((1 : ℝ) - 100) * (1 - 0) = -99 by norm_num,
      mul_sub, ← Real.exp_add]
    norm_num
    ring
  rw [hrise] at hA
  have he1 : Real.exp (-(1 - 0 : ℝ)) = Real.exp (-1) := by norm_num
  rw [he1] at hA
  have hb0 : bPrep = 1 / 10 ^ 9 := rfl
  have hE : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num); linarith
  have hE1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
  have hTR : traceRise = (1 - Real.exp (-1)) - (Real.exp (-1) - Real.exp (-100)) / 99 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have : (89 / 100 + -(2 * bPrep)) * (1 - Real.exp (-1)) -
        89 / 100 * ((Real.exp (-1) - Real.exp (-100)) / 99) =
        89 / 100 * traceRise - 2 * bPrep * (1 - Real.exp (-1)) := by rw [hTR]; ring
    rw [hb0] at this hA
    nlinarith [hA.1]
  · have : (9 / 10 + 2 * bPrep) * (1 - Real.exp (-1)) -
        9 / 10 * ((Real.exp (-1) - Real.exp (-100)) / 99) =
        9 / 10 * traceRise + 2 * bPrep * (1 - Real.exp (-1)) := by rw [hTR]; ring
    rw [hb0] at this hA
    nlinarith [hA.2]
  · intro t ht i hi
    have hB := trace_between_run ς hς G hG H W ω i le_rfl ht.1 (lo := fun _ ↦ 0)
      (hi := fun _ ↦ 2 * bPrep) continuous_const continuous_const (fun s hs ↦
        ⟨((run).realPath s).property.1 i, display_silent ς hς G hG H W ω hn hin ⟨hs.1, hs.2.trans ht.2⟩ i hi⟩)
    rw [hr0, mul_zero, zero_add] at hB
    have hint : ∫ s in (0 : ℝ)..t, Real.exp (-(t - s)) * (2 * bPrep) =
        2 * bPrep * (1 - Real.exp (-(t - 0))) := by
      have := envelope_average 0 (2 * bPrep) 100 0 t (by norm_num)
      simpa using this
    rw [hint] at hB
    have : 0 < Real.exp (-(t - 0)) := Real.exp_pos _
    nlinarith [hB.2, bPrep_nonneg]

/-- At the end of the display, and throughout it, both addresses' rows are below `5·10⁻⁷`. -/
theorem display_rows (hn : SmallNoise (run) (3 / 2) bPrep) (hin : DisplayInput (run))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) (hi : i ≠ 0) (j : Fin 3) :
    |mindRelation ((run).state t) i j| ≤ 5 / 10 ^ 7 := by
  have ht' : t ∈ Icc (0 : ℝ) (3 / 2) := ⟨ht.1, by linarith [ht.2]⟩
  let F : ℝ := (1 / 100) * ((1 / 100) * 1 * (1 / 1000 + 3 / 1000) + (99 / 100) * (2 * bPrep) * 1)
  let c : ℝ := (1 / 100) * ((1 / 100) * 1 * (3 * (901 / 1000)) + (99 / 100) * (2 * bPrep))
  have hb0 := bPrep_nonneg
  have hF : 0 ≤ F := by positivity
  have hc : 0 < c := by positivity
  have hh := (run).nonfloor_linear_from
    (fun l : Fin 3 ↦ (Sum.inl (i, l) : CoordinateIndex (Fin 3) 2 Unit Unit)) (fun _ ↦ rfl)
    le_rfl ht.1 (W := 0) (b := bPrep) (c := c) (F := F) le_rfl hb0 hF hc
    (by intro l; rw [start_zero ς hς G hG H W ω]; simp)
    (fun r hr l ↦ rel_noise_from_zero ς hς G hG H W ω hn ht' r hr i l) (by
      intro r hr l
      have hr1 : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ht.2⟩
      have hr' : r ∈ Icc (0 : ℝ) (3 / 2) := ⟨hr.1.le, hr.2.trans ht'.2⟩
      have hz := ((run).realPath r).property
      let Wr := ‖fun l' ↦ (run).state r (Sum.inl (i, l') : CoordinateIndex (Fin 3) 2 Unit Unit)‖
      have hrow (l' : Fin 3) : |mindRelation ((run).state r) i l'| ≤ Wr :=
        norm_le_pi_norm (fun l' ↦ (run).state r (Sum.inl (i, l') : CoordinateIndex (Fin 3) 2 Unit Unit)) l'
      have hb := drift_abs_le hς ((run).state r) hz ((run).input r) ((run).pulse r)
        ((run).pulse_mem r) i l (Ui := 1 / 1000) (X := 901 / 1000) (Xi := 2 * bPrep) (Cj := 1)
        (Wrow := Wr) (Wij := Wr) ⟨(run).input_nonneg r i, (hin r hr1).2.2 i hi⟩
        (fun k ↦ act_le' ς hς G hG H W ω hn hr' k)
        (display_silent ς hς G hG H W ω hn hin ⟨hr1.1.le, hr1.2⟩ i hi)
        (Saturation.ratio_bounds (hz.2 l ())).2.le hrow (hrow l)
      exact hb.trans (le_of_eq (by simp only [F, c]; ring))) j
  have hg := gronwall_num (W0 := 0 + bPrep) (F := F) (c := c) (s := t - 0) (D := 1)
    (by linarith) hF hc (by linarith [ht.1]) (by linarith [ht.2])
    (by simp only [c, bPrep]; norm_num)
  refine hh.trans (hg.trans ?_)
  simp only [F, c, bPrep]
  norm_num

/-- At the end of the display, and throughout it, the offered content's two cross relations are
below `5·10⁻⁷`: the silent senders' presences are at most `2𝔟`. -/
theorem display_cross (hn : SmallNoise (run) (3 / 2) bPrep) (hin : DisplayInput (run))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (j : Fin 3) (hj : j ≠ 0) :
    |mindRelation ((run).state t) 0 j| ≤ 5 / 10 ^ 7 := by
  have ht' : t ∈ Icc (0 : ℝ) (3 / 2) := ⟨ht.1, by linarith [ht.2]⟩
  let F : ℝ := (1 / 100) * ((1 / 100) * (2 * bPrep) * (600001 / 1000 + 3 / 1000 + 3 * (71 / 1000) * (901 / 1000)) +
    (99 / 100) * (901 / 1000) * (2 * bPrep))
  let c : ℝ := (1 / 100) * ((99 / 100) * (901 / 1000))
  have hb0 := bPrep_nonneg
  have hF : 0 ≤ F := by positivity
  have hc : 0 < c := by positivity
  have hh := (run).nonfloor_linear_from
    (fun _ : Unit ↦ (Sum.inl (0, j) : CoordinateIndex (Fin 3) 2 Unit Unit)) (fun _ ↦ rfl)
    le_rfl ht.1 (W := 0) (b := bPrep) (c := c) (F := F) le_rfl hb0 hF hc
    (by intro l; rw [start_zero ς hς G hG H W ω]; simp)
    (fun r hr _ ↦ rel_noise_from_zero ς hς G hG H W ω hn ht' r hr 0 j) (by
      intro r hr _
      have hr1 : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ht.2⟩
      have hr' : r ∈ Icc (0 : ℝ) (3 / 2) := ⟨hr.1.le, hr.2.trans ht'.2⟩
      have hz := ((run).realPath r).property
      have hC : Saturation.ratio (mindTrace ((run).state r) j ()) ≤ 2 * bPrep :=
        (ratio_le_self (hz.2 j ())).trans
          ((display_traces ς hς G hG H W ω hn hin).2.2 r ⟨hr1.1.le, hr1.2⟩ j hj)
      have hb := drift_abs_le hς ((run).state r) hz ((run).input r) ((run).pulse r)
        ((run).pulse_mem r) 0 j (Ui := 600001 / 1000) (X := 901 / 1000) (Xi := 901 / 1000)
        (Cj := 2 * bPrep) (Wrow := 71 / 1000)
        (Wij := ‖fun _ : Unit ↦ (run).state r (Sum.inl (0, j) : CoordinateIndex (Fin 3) 2 Unit Unit)‖)
        ⟨(run).input_nonneg r 0, (hin r hr1).2.1⟩
        (fun k ↦ act_le' ς hς G hG H W ω hn hr' k) (act_le' ς hς G hG H W ω hn hr' 0) hC
        (fun l ↦ display_relations ς hς G hG H W ω hn hin ⟨hr1.1.le, hr1.2⟩ 0 l)
        (norm_le_pi_norm (fun _ : Unit ↦ (run).state r (Sum.inl (0, j) : CoordinateIndex (Fin 3) 2 Unit Unit)) ())
      exact hb.trans (le_of_eq (by simp only [F, c]; ring))) ()
  have hg := gronwall_num (W0 := 0 + bPrep) (F := F) (c := c) (s := t - 0) (D := 1)
    (by linarith) hF hc (by linarith [ht.1]) (by linarith [ht.2])
    (by simp only [c]; norm_num)
  refine hh.trans (hg.trans ?_)
  simp only [F, c, bPrep]
  norm_num

end
end MindFormal.A705SupportPrograms.Page
