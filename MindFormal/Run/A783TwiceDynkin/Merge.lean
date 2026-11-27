import MindFormal.Run.A695LogicPaper.ClockWindows
import MindFormal.Run.A595Trade.CompleteIto
import MindFormal.Tools.A783TwiceDynkin.Exit
set_option linter.style.header false

/-! **Nested native windows.** Two stopped native equations of a complete experiment at one
horizon merge into one, ending at the later of their two ends (`mergeWindow`): the drift is the
first window's up to its end and the second's after it, the rows likewise, and the merged
equation holds path by path because each window's noise integral up to its own end is the path
minus its start, push and drift integral. Merging the native windows one by one at a common
horizon gives windows whose ends increase and, on almost every path, reach the horizon
(`nestedWindow`). -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B}

theorem ite_yes {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

theorem ite_no {α : Type*} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by simp [h]

section merge
variable {r : ObservedContinuation μ ℱ A N n V Λ J} {T : ℝ≥0}
  (w₁ w₂ : r.EquationWindow hB T)

/-- The stopping interval of the first window. -/
def S₁ : Set (ℝ≥0 × Ω) := stopSet (fun ω ↦ (w₁.time ω : WithTop ℝ≥0))

/-- The part of the second window's stopping interval after the first window's end. -/
def S₂₁ : Set (ℝ≥0 × Ω) :=
  stopSet (fun ω ↦ (w₂.time ω : WithTop ℝ≥0)) \ stopSet (fun ω ↦ (w₁.time ω : WithTop ℝ≥0))

omit [Countable J] in
theorem measurable_S₁ : MeasurableSet[ℱ.predictable] (S₁ w₁) := measurableSet_stopSet w₁.stopping

omit [Countable J] in
theorem measurable_S₂₁ : MeasurableSet[ℱ.predictable] (S₂₁ w₁ w₂) :=
  (measurableSet_stopSet w₂.stopping).diff (measurableSet_stopSet w₁.stopping)

omit [Countable J] in
theorem mem_S₁ {z : ℝ≥0 × Ω} : z ∈ S₁ w₁ ↔ z.1 ≤ w₁.time z.2 := mem_stopSet_iff _ z

omit [Countable J] in
theorem mem_S₂₁ {z : ℝ≥0 × Ω} : z ∈ S₂₁ w₁ w₂ ↔ w₁.time z.2 < z.1 ∧ z.1 ≤ w₂.time z.2 := by
  simp only [S₂₁, Set.mem_sdiff, mem_stopSet_iff, not_le]
  exact and_comm

/-- The merged drift: the first window's up to its end, the second's after it. -/
def mergeDrift (a : A) : ℝ≥0 × Ω → MindState (Fin (N a)) (n a) (V a) (Λ a) :=
  (S₁ w₁).indicator (w₁.drift a) + (S₂₁ w₁ w₂).indicator (w₂.drift a)

omit [Countable J] in
/-- The merged drift is the native drift up to the later end, and zero after it. -/
theorem mergeDrift_native : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 T)), ∀ a,
    mergeDrift w₁ w₂ a (t, ω) = if t ≤ max (w₁.time ω) (w₂.time ω) then
      assembledDrift (r.member a).drift (r.input t ω a) (r.rawMode t ω a) (r.path a t ω)
      else 0 := by
  filter_upwards [w₁.drift_native, w₂.drift_native] with ω h1 h2
  filter_upwards [h1, h2] with t e1 e2 a
  simp only [mergeDrift, Pi.add_apply]
  by_cases ht1 : t ≤ w₁.time ω
  · rw [indicator_of_mem ((mem_S₁ w₁).mpr ht1), indicator_of_notMem (fun h ↦
      not_le.mpr ((mem_S₂₁ w₁ w₂).mp h).1 ht1), add_zero, e1 a, ite_yes ht1,
      ite_yes (ht1.trans (le_max_left _ _))]
  · push Not at ht1
    rw [indicator_of_notMem (fun h ↦ not_le.mpr ht1 ((mem_S₁ w₁).mp h)), zero_add]
    by_cases ht2 : t ≤ w₂.time ω
    · rw [indicator_of_mem ((mem_S₂₁ w₁ w₂).mpr ⟨ht1, ht2⟩), e2 a, ite_yes ht2,
        ite_yes (ht2.trans (le_max_right _ _))]
    · rw [indicator_of_notMem (fun h ↦ ht2 ((mem_S₂₁ w₁ w₂).mp h).2),
        ite_no (not_le.mpr (max_lt ht1 (not_le.mp ht2)))]

/-- The merged rows: the first window's up to its end, the second's after it. -/
def mergeRows (a : A) (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) : OriginalRow ℱ μ T J :=
  restrictRow T (S₁ w₁) (measurable_S₁ w₁) (w₁.rows a i) +
    restrictRow T (S₂₁ w₁ w₂) (measurable_S₂₁ w₁ w₂) (w₂.rows a i)

omit [Countable J] in
theorem mergeRows_coeFn (a : A) (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) (j : J) :
    ⇑(mergeRows w₁ w₂ a i j) =ᵐ[predMeasure ℱ μ T]
      fun z ↦ (S₁ w₁).indicator (w₁.rows a i j) z + (S₂₁ w₁ w₂).indicator (w₂.rows a i j) z := by
  have h := Lp.coeFn_add (restrictRow T (S₁ w₁) (measurable_S₁ w₁) (w₁.rows a i) j)
    (restrictRow T (S₂₁ w₁ w₂) (measurable_S₂₁ w₁ w₂) (w₂.rows a i) j)
  filter_upwards [h, restrictRow_coeFn (S₁ w₁) (measurable_S₁ w₁) (w₁.rows a i) j,
    restrictRow_coeFn (S₂₁ w₁ w₂) (measurable_S₂₁ w₁ w₂) (w₂.rows a i) j] with z h1 h2 h3
  change ((restrictRow T (S₁ w₁) (measurable_S₁ w₁) (w₁.rows a i) j +
    restrictRow T (S₂₁ w₁ w₂) (measurable_S₂₁ w₁ w₂) (w₂.rows a i) j : Lp ℝ 2 _) : _) z = _
  rw [h1, Pi.add_apply, h2, h3]

theorem mergeRows_native : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 T)), ∀ a i j,
    mergeRows w₁ w₂ a i j (t, ω) = if t ≤ max (w₁.time ω) (w₂.time ω) then
      (r.member a).amplitude (r.path a t ω, r.input t ω a, r.rawMode t ω a) i j else 0 := by
  have hc := A695LogicPaper.ClockHorizon.ae_sections (ae_all_iff.mpr fun a ↦
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    mergeRows_coeFn w₁ w₂ a i j)
  filter_upwards [w₁.rows_native, w₂.rows_native, hc] with ω h1 h2 h3
  filter_upwards [h1, h2, h3] with t e1 e2 e3 a i j
  rw [e3 a i j]
  by_cases ht1 : t ≤ w₁.time ω
  · rw [indicator_of_mem ((mem_S₁ w₁).mpr ht1), indicator_of_notMem (fun h ↦
      not_le.mpr ((mem_S₂₁ w₁ w₂).mp h).1 ht1), add_zero, e1 a i j, ite_yes ht1,
      ite_yes (ht1.trans (le_max_left _ _))]
  · push Not at ht1
    rw [indicator_of_notMem (fun h ↦ not_le.mpr ht1 ((mem_S₁ w₁).mp h)), zero_add]
    by_cases ht2 : t ≤ w₂.time ω
    · rw [indicator_of_mem ((mem_S₂₁ w₁ w₂).mpr ⟨ht1, ht2⟩), e2 a i j, ite_yes ht2,
        ite_yes (ht2.trans (le_max_right _ _))]
    · rw [indicator_of_notMem (fun h ↦ ht2 ((mem_S₂₁ w₁ w₂).mp h).2),
        ite_no (not_le.mpr (max_lt ht1 (not_le.mp ht2)))]

omit [Countable J] in
theorem min_stopping : IsStoppingTime ℱ
    (fun ω ↦ ((min (w₁.time ω) (w₂.time ω) : ℝ≥0) : WithTop ℝ≥0)) := by
  have h := w₁.stopping.min w₂.stopping
  convert h using 1

omit [Countable J] in
theorem restrict_S₂₁ (f : OriginalRow ℱ μ T J) :
    restrictRow T (S₂₁ w₁ w₂) (measurable_S₂₁ w₁ w₂) f =
      restrictRow T _ (measurableSet_stopSet w₂.stopping) f -
        restrictRow T _ (measurableSet_stopSet (min_stopping w₁ w₂)) f := by
  refine Subtype.ext (funext fun j ↦ Lp.ext ?_)
  have h := Lp.coeFn_sub (restrictRow T _ (measurableSet_stopSet w₂.stopping) f j)
    (restrictRow T _ (measurableSet_stopSet (min_stopping w₁ w₂)) f j)
  filter_upwards [restrictRow_coeFn (S₂₁ w₁ w₂) (measurable_S₂₁ w₁ w₂) f j, h,
    restrictRow_coeFn _ (measurableSet_stopSet w₂.stopping) f j,
    restrictRow_coeFn _ (measurableSet_stopSet (min_stopping w₁ w₂)) f j] with z h1 h2 h3 h4
  change _ = ((restrictRow T _ (measurableSet_stopSet w₂.stopping) f j -
    restrictRow T _ (measurableSet_stopSet (min_stopping w₁ w₂)) f j : Lp ℝ 2 _) : _) z
  rw [h1, h2, Pi.sub_apply, h3, h4]
  by_cases hz2 : z.1 ≤ w₂.time z.2
  · by_cases hz1 : z.1 ≤ w₁.time z.2
    · rw [indicator_of_notMem (fun h ↦ not_le.mpr ((mem_S₂₁ w₁ w₂).mp h).1 hz1),
        indicator_of_mem ((mem_stopSet_iff _ z).mpr hz2),
        indicator_of_mem ((mem_stopSet_iff (fun ω ↦ min (w₁.time ω) (w₂.time ω)) z).mpr
          (le_min hz1 hz2)), sub_self]
    · push Not at hz1
      rw [indicator_of_mem ((mem_S₂₁ w₁ w₂).mpr ⟨hz1, hz2⟩),
        indicator_of_mem ((mem_stopSet_iff _ z).mpr hz2),
        indicator_of_notMem (fun h ↦ not_le.mpr hz1 (((mem_stopSet_iff
          (fun ω ↦ min (w₁.time ω) (w₂.time ω)) z).mp h).trans (min_le_left _ _))), sub_zero]
  · rw [indicator_of_notMem (fun h ↦ hz2 ((mem_S₂₁ w₁ w₂).mp h).2),
      indicator_of_notMem (fun h ↦ hz2 ((mem_stopSet_iff _ z).mp h)),
      indicator_of_notMem (fun h ↦ hz2 (((mem_stopSet_iff
        (fun ω ↦ min (w₁.time ω) (w₂.time ω)) z).mp h).trans (min_le_right _ _))), sub_zero]

omit [Countable J] in
/-- The noise integral of a native window up to its end is the path minus its start, push and
the merged drift integral. -/
theorem window_noise (w : r.EquationWindow hB T)
    (hagree : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ a,
      s ≤ w.time ω → w.drift a (s, ω) = mergeDrift w₁ w₂ a (s, ω)) :
    ∀ᵐ ω ∂μ, ∀ a (u : ℝ≥0), u ≤ w.time ω → ∀ i, rowCont hB T (w.rows a i) u ω =
      r.path a u ω i - r.path a 0 ω i - driftPath (mergeDrift w₁ w₂ a) T u ω i -
        r.push a u ω i := by
  filter_upwards [w.equation, hagree] with ω he hag a u hu i
  have huT : u ≤ T := hu.trans (w.time_le ω)
  have h := congrFun (he a u huT) i
  rw [min_eq_left hu] at h
  have hd : driftPath (w.drift a) T u ω = driftPath (mergeDrift w₁ w₂ a) T u ω := by
    simp only [driftPath, min_eq_left huT]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right huT) hag,
      ae_restrict_mem measurableSet_Ioc] with s hs hsm using hs a (hsm.2.trans hu)
  rw [hd] at h
  simp only [Pi.add_apply] at h
  linarith

omit [Countable J] in
theorem drift_agree (w : r.EquationWindow hB T) (hw : ∀ ω, w.time ω ≤ max (w₁.time ω)
    (w₂.time ω)) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ a,
      s ≤ w.time ω → w.drift a (s, ω) = mergeDrift w₁ w₂ a (s, ω) := by
  filter_upwards [w.drift_native, mergeDrift_native w₁ w₂] with ω h1 h2
  filter_upwards [h1, h2] with s e1 e2 a hs
  rw [e1 a, e2 a, ite_yes hs, ite_yes (hs.trans (hw ω))]

/-- **The merged equation.** -/
theorem merge_equation : ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ T →
    r.path a (min t (max (w₁.time ω) (w₂.time ω))) ω = r.path a 0 ω +
      driftPath (mergeDrift w₁ w₂ a) T t ω +
      r.push a (min t (max (w₁.time ω) (w₂.time ω))) ω +
        fun i ↦ rowCont hB T (mergeRows w₁ w₂ a i) t ω := by
  have hn1 := window_noise w₁ w₂ w₁ (drift_agree w₁ w₂ w₁ fun ω ↦ le_max_left _ _)
  have hn2 := window_noise w₁ w₂ w₂ (drift_agree w₁ w₂ w₂ fun ω ↦ le_max_right _ _)
  have hadd := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_add hB T
    (restrictRow T (S₁ w₁) (measurable_S₁ w₁) (w₁.rows a i))
    (restrictRow T (S₂₁ w₁ w₂) (measurable_S₂₁ w₁ w₂) (w₂.rows a i))
  have hs1 := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    rowCont_stopSet hB T (w₁.rows a i) w₁.stopping
  have hs2 := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    rowCont_stopSet hB T (w₂.rows a i) w₂.stopping
  have hs12 := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
    rowCont_stopSet hB T (w₂.rows a i) (min_stopping w₁ w₂)
  have hsub := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rowCont_sub hB T
    (restrictRow T _ (measurableSet_stopSet w₂.stopping) (w₂.rows a i))
    (restrictRow T _ (measurableSet_stopSet (min_stopping w₁ w₂)) (w₂.rows a i))
  have hzero : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 T)), ∀ a,
      max (w₁.time ω) (w₂.time ω) < s → mergeDrift w₁ w₂ a (s, ω) = 0 := by
    filter_upwards [mergeDrift_native w₁ w₂] with ω h
    filter_upwards [h] with s e a hs
    rw [e a, ite_no (not_le.mpr hs)]
  filter_upwards [hn1, hn2, hadd, hs1, hs2, hs12, hsub, hzero] with ω n1 n2 ad s1 s2 s12 sb hz
    a t ht
  set m := max (w₁.time ω) (w₂.time ω)
  have hmT : m ≤ T := max_le (w₁.time_le ω) (w₂.time_le ω)
  -- the drift integral is flat after the later end
  have hdm : driftPath (mergeDrift w₁ w₂ a) T t ω =
      driftPath (mergeDrift w₁ w₂ a) T (min t m) ω := by
    simp only [driftPath, min_eq_left ht, min_eq_left ((min_le_right t m).trans hmT)]
    have he : (∫ s in Ioc 0 t, mergeDrift w₁ w₂ a (s, ω) ∂timeMeasure) =
        ∫ s in Ioc 0 t, (Iic m).indicator (fun s ↦ mergeDrift w₁ w₂ a (s, ω)) s ∂timeMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) hz,
        ae_restrict_mem measurableSet_Ioc] with s hs hsm
      by_cases hsm' : s ≤ m
      · rw [indicator_of_mem (mem_Iic.mpr hsm')]
      · rw [indicator_of_notMem (fun h ↦ hsm' (mem_Iic.mp h)), hs a (not_le.mp hsm')]
    rw [he, setIntegral_indicator measurableSet_Iic]
    have hset : Ioc 0 t ∩ Iic m = Ioc 0 (min t m) := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Iic, le_min_iff]
      tauto
    rw [hset]
  -- the noise integral of the merged rows
  have hrow : ∀ i, rowCont hB T (mergeRows w₁ w₂ a i) t ω =
      r.path a (min t m) ω i - r.path a 0 ω i - driftPath (mergeDrift w₁ w₂ a) T (min t m) ω i -
        r.push a (min t m) ω i := by
    intro i
    have e1 := s1 a i t
    have e2 := s2 a i t
    have e12 := s12 a i t
    rw [stopped_apply] at e1 e2 e12
    have hsplit : rowCont hB T (mergeRows w₁ w₂ a i) t ω =
        rowCont hB T (w₁.rows a i) (min t (w₁.time ω)) ω +
          (rowCont hB T (w₂.rows a i) (min t (w₂.time ω)) ω -
            rowCont hB T (w₂.rows a i) (min t (min (w₁.time ω) (w₂.time ω))) ω) := by
      rw [mergeRows, ad a i t, restrict_S₂₁, ← sb a i t, ← e1, ← e2, ← e12]
      rfl
    rw [hsplit, n1 a _ (min_le_right _ _) i, n2 a _ (min_le_right _ _) i,
      n2 a _ ((min_le_right _ _).trans (min_le_right _ _)) i]
    rcases le_total (w₁.time ω) (w₂.time ω) with h12 | h12
    · have hm : m = w₂.time ω := max_eq_right h12
      rw [min_eq_left h12, hm]
      ring
    · have hm : m = w₁.time ω := max_eq_left h12
      rw [min_eq_right h12, hm]
      ring
  rw [hdm]
  funext i
  simp only [Pi.add_apply]
  rw [hrow i]
  ring
end merge

/-- **Two native windows merged**, ending at the later of their ends. -/
def mergeWindow {r : ObservedContinuation μ ℱ A N n V Λ J} {T : ℝ≥0}
    (w₁ w₂ : r.EquationWindow hB T) : r.EquationWindow hB T where
  time ω := max (w₁.time ω) (w₂.time ω)
  stopping := by
    have h := w₁.stopping.max w₂.stopping
    convert h using 1
    funext ω
    exact WithTop.coe_max _ _
  time_le ω := max_le (w₁.time_le ω) (w₂.time_le ω)
  drift := mergeDrift w₁ w₂
  drift_predictable a := ((w₁.drift_predictable a).indicator (measurable_S₁ w₁)).add
    ((w₂.drift_predictable a).indicator (measurable_S₂₁ w₁ w₂))
  drift_square a := ((w₁.drift_square a).indicator (measurable_S₁ w₁)).add
    ((w₂.drift_square a).indicator (measurable_S₂₁ w₁ w₂))
  rows := mergeRows w₁ w₂
  drift_native := mergeDrift_native w₁ w₂
  rows_native := mergeRows_native w₁ w₂
  equation := merge_equation w₁ w₂

theorem mergeWindow_time {r : ObservedContinuation μ ℱ A N n V Λ J} {T : ℝ≥0}
    (w₁ w₂ : r.EquationWindow hB T) (ω : Ω) :
    (mergeWindow w₁ w₂).time ω = max (w₁.time ω) (w₂.time ω) := rfl

section nested
variable [Fintype J] (r : ObservedContinuation μ ℱ A N n V Λ J) (eqs : r.NativeEquations hB)
  (T₀ : ℝ≥0)

/-- **The native windows merged one by one at a common horizon**: their ends increase. -/
def nestedWindow : ℕ → r.EquationWindow hB T₀
  | 0 => A695LogicPaper.ClockTransport.rewindow r T₀ (eqs.window 0)
  | k + 1 => mergeWindow (nestedWindow k)
      (A695LogicPaper.ClockTransport.rewindow r T₀ (eqs.window (k + 1)))

theorem nestedWindow_succ_time (k : ℕ) (ω : Ω) :
    (nestedWindow r eqs T₀ (k + 1)).time ω =
      max ((nestedWindow r eqs T₀ k).time ω) (min T₀ ((eqs.window (k + 1)).time ω)) := by
  change max _ _ = _
  rw [A695LogicPaper.ClockTransport.rewindow_time]

theorem nestedWindow_mono (ω : Ω) : Monotone fun k ↦ (nestedWindow r eqs T₀ k).time ω := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [nestedWindow_succ_time]
  exact le_max_left _ _

theorem le_nestedWindow (k : ℕ) (ω : Ω) :
    min T₀ ((eqs.window k).time ω) ≤ (nestedWindow r eqs T₀ k).time ω := by
  cases k with
  | zero =>
    change min T₀ _ ≤ (A695LogicPaper.ClockTransport.rewindow r T₀ (eqs.window 0)).time ω
    rw [A695LogicPaper.ClockTransport.rewindow_time]
  | succ k =>
    rw [nestedWindow_succ_time]
    exact le_max_right _ _

/-- **The nested windows reach the common horizon on almost every path.** -/
theorem nestedWindow_cover : ∀ᵐ ω ∂μ, ∃ k, (nestedWindow r eqs T₀ k).time ω = T₀ := by
  filter_upwards [eqs.coverage] with ω hω
  obtain ⟨k, hk⟩ := hω T₀
  refine ⟨k, le_antisymm ((nestedWindow r eqs T₀ k).time_le ω) ?_⟩
  exact (le_of_eq (min_eq_left hk).symm).trans (le_nestedWindow r eqs T₀ k ω)

/-- **The chance that the nested window ends before a time `s ≤ T₀` vanishes.** -/
theorem nestedWindow_fail_tendsto (s : ℝ≥0) (hs : s ≤ T₀) :
    Tendsto (fun k ↦ μ.real {ω | (nestedWindow r eqs T₀ k).time ω < s}) atTop (𝓝 0) := by
  have hmeas : ∀ k, MeasurableSet {ω | (nestedWindow r eqs T₀ k).time ω < s} := fun k ↦
    measurableSet_lt (stopping_measurable (nestedWindow r eqs T₀ k).stopping) measurable_const
  have hanti : Antitone fun k ↦ {ω | (nestedWindow r eqs T₀ k).time ω < s} := fun i j hij ω hω ↦
    lt_of_le_of_lt (nestedWindow_mono r eqs T₀ ω hij) hω
  have hnull : μ (⋂ k, {ω | (nestedWindow r eqs T₀ k).time ω < s}) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (nestedWindow_cover r eqs T₀))
    simp only [mem_iInter, mem_ofPred_eq] at hω
    simp only [mem_ofPred_eq, not_exists]
    intro k hk
    have := hω k
    rw [hk] at this
    exact absurd hs (not_le.mpr this)
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun k ↦ (hmeas k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simp only [Function.comp_def, ENNReal.toReal_zero] at h'
  exact h'

end nested

end
end MindFormal.A783TwiceDynkin
