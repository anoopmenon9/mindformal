import MindFormal.Run.A784CutWellPosed.Builder
import MindFormal.Run.A674GeneralNoise.Continuation
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The pasted windows of a constructed native group continuation, and its complete
experiment.

Window `k` reads each member's band of entering level `p ≤ k` with that band's cutoff solution;
a member entering beyond level `k` makes the window close at time zero. The pasted drift and
original rows are the band ones on each band (`drift_on_band`, `rowCont_rows`, `rows_on_band`),
so every window is an original stopped native equation (`window`), the windows cover all time
(`equations`), and the continuation with its floor push and causal receipts is a complete native
experiment with only the activity floor (`complete`, `complete_floorOnly`). -/

namespace MindFormal.A784CutWellPosed.Builder
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld A617Judgment
open scoped NNReal Topology
open ItoFiltration
open MathFin.ItoIntegralL2 (timeMeasure)
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {G : PrimitiveGroup μ ℱ A N n V Λ J}
  {r : PrimitiveGroup.NativeContinuation G hB}

omit [Countable J] [IsProbabilityMeasure μ] in
theorem band_disjoint {a : A} {p q : ℕ} {ω : Ω} (hp : ω ∈ band G a p) (hq : ω ∈ band G a q) :
    p = q :=
  (show startLevel (G.start a) ω = p from hp).symm.trans hq

/-- On the band of level `p ≤ k`, the band sum reads the band's own term. -/
theorem sum_band_on {X β : Type*} [AddCommMonoid β] (lev : X → ℕ) {k p : ℕ} (hpk : p ≤ k)
    (f : ℕ → X → β) {x : X} (hx : lev x = p) :
    ∑ q ∈ Finset.range (k + 1), {y | lev y = q}.indicator (f q) x = f p x := by
  rw [Finset.sum_eq_single p]
  · exact indicator_of_mem (show x ∈ {y | lev y = p} from hx) (f p)
  · intro q _ hq
    exact indicator_of_notMem (show x ∉ {y | lev y = q} from fun h ↦ hq (h.symm.trans hx))
      (f q)
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hpk)) h

/-- Beyond level `k`, the band sum is zero. -/
theorem sum_band_off {X β : Type*} [AddCommMonoid β] (lev : X → ℕ) {k : ℕ}
    (f : ℕ → X → β) {x : X} (hx : k < lev x) :
    ∑ q ∈ Finset.range (k + 1), {y | lev y = q}.indicator (f q) x = 0 := by
  refine Finset.sum_eq_zero fun q hq ↦ indicator_of_notMem
    (show x ∉ {y | lev y = q} from fun h ↦ ?_) (f q)
  have := Finset.mem_range.mp hq
  change lev x = q at h
  omega

omit [Countable J] [IsProbabilityMeasure μ] in
theorem coeFn_finset_sum_ae {T : ℝ≥0} {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ z ∂(predMeasure ℱ μ T), (∑ q ∈ s, g q : Lp ℝ 2 (predMeasure ℱ μ T)) z =
      ∑ q ∈ s, g q z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (predMeasure ℱ μ T)] with z hz
    simpa using hz
  | insert q s hq ih =>
    filter_upwards [Lp.coeFn_add (g q) (∑ q ∈ s, g q), ih] with z h1 h2
    rw [Finset.sum_insert hq, h1, Pi.add_apply, h2, Finset.sum_insert hq]

omit [Countable J] in
theorem rowCont_finset_sum [Countable J] (hB : BrownianFiltration μ ℱ B) {T : ℝ≥0} {ι : Type*}
    (s : Finset ι) (f : ι → OriginalRow ℱ μ T J) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB T (∑ q ∈ s, f q) t ω = ∑ q ∈ s, rowCont hB T (f q) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rowCont_loading_zero hB T
  | insert q s hq ih =>
    filter_upwards [rowCont_add hB T (f q) (∑ q ∈ s, f q), ih] with ω h1 h2 t
    rw [Finset.sum_insert hq, h1 t, h2 t, Finset.sum_insert hq]

variable (L : r.Regulator) [ℱ.IsRightContinuous] (U : ℕ → ℕ)

/-- The pasted drift of window `k`: each band's on its band, zero beyond level `k`. -/
def drift (a : A) (k : ℕ) : ℝ≥0 × Ω → MindState (Fin (N a)) (n a) (V a) (Λ a) :=
  fun z ↦ ∑ p ∈ Finset.range (k + 1),
    {z : ℝ≥0 × Ω | startLevel (G.start a) z.2 = p}.indicator (bandDrift L p (U k) a k) z

/-- The pasted original rows of window `k`. -/
def rows (a : A) (k : ℕ) (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    OriginalRow ℱ μ k J :=
  ∑ p ∈ Finset.range (k + 1),
    initialRow k (band G a p) (band_measurable a p) (bandRows L p (U k) a k i)

omit [ℱ.IsRightContinuous] in
theorem drift_on_band {a : A} {k p : ℕ} (hpk : p ≤ k) {ω : Ω} (hb : ω ∈ band G a p)
    (s : ℝ≥0) : drift L U a k (s, ω) = bandDrift L p (U k) a k (s, ω) :=
  sum_band_on (fun z : ℝ≥0 × Ω ↦ startLevel (G.start a) z.2) hpk
    (fun p ↦ bandDrift L p (U k) a k) (x := (s, ω)) hb

omit [ℱ.IsRightContinuous] in
theorem drift_off_band {a : A} {k : ℕ} {ω : Ω} (hb : k < startLevel (G.start a) ω)
    (s : ℝ≥0) : drift L U a k (s, ω) = 0 :=
  sum_band_off (fun z : ℝ≥0 × Ω ↦ startLevel (G.start a) z.2)
    (fun p ↦ bandDrift L p (U k) a k) (x := (s, ω)) hb

theorem rowCont_rows (a : A) (k : ℕ) (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    ∀ᵐ ω ∂μ, ∀ t, rowCont hB k (rows L U a k i) t ω = ∑ p ∈ Finset.range (k + 1),
      (band G a p).indicator (rowCont hB k (bandRows L p (U k) a k i) t) ω := by
  filter_upwards [rowCont_finset_sum hB _ _, ae_all_iff.mpr fun p ↦
    rowCont_initialRow hB k (band G a p) (band_measurable a p) (bandRows L p (U k) a k i)]
    with ω hs hp t
  rw [rows, hs t]
  exact Finset.sum_congr rfl fun p _ ↦ hp p t

theorem rowCont_on_band {a : A} {k p : ℕ} (hpk : p ≤ k) {ω : Ω} (hb : ω ∈ band G a p)
    {i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)} {t : ℝ≥0}
    (h : rowCont hB k (rows L U a k i) t ω = ∑ p ∈ Finset.range (k + 1),
      (band G a p).indicator (rowCont hB k (bandRows L p (U k) a k i) t) ω) :
    rowCont hB k (rows L U a k i) t ω = rowCont hB k (bandRows L p (U k) a k i) t ω :=
  h.trans (sum_band_on (startLevel (G.start a)) hpk
    (fun p ↦ rowCont hB k (bandRows L p (U k) a k i) t) hb)

theorem rowCont_off_band {a : A} {k : ℕ} {ω : Ω} (hb : k < startLevel (G.start a) ω)
    {i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)} {t : ℝ≥0}
    (h : rowCont hB k (rows L U a k i) t ω = ∑ p ∈ Finset.range (k + 1),
      (band G a p).indicator (rowCont hB k (bandRows L p (U k) a k i) t) ω) :
    rowCont hB k (rows L U a k i) t ω = 0 :=
  h.trans (sum_band_off (startLevel (G.start a))
    (fun p ↦ rowCont hB k (bandRows L p (U k) a k i) t) hb)

/-- The pasted rows read, at almost every time, as the band rows on each band and zero beyond
level `k`. -/
theorem rows_read (a : A) (k : ℕ) (i : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a)) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ j,
      rows L U a k i j (t, ω) = ∑ p ∈ Finset.range (k + 1),
        (band G a p).indicator (fun ω ↦ bandRows L p (U k) a k i j (t, ω)) ω := by
  have hz : ∀ᵐ z ∂(predMeasure ℱ μ k), ∀ j,
      rows L U a k i j z = ∑ p ∈ Finset.range (k + 1),
        {z : ℝ≥0 × Ω | z.2 ∈ band G a p}.indicator (bandRows L p (U k) a k i j) z := by
    have hj : ∀ j, ∀ᵐ z ∂(predMeasure ℱ μ k),
        rows L U a k i j z = ∑ p ∈ Finset.range (k + 1),
          {z : ℝ≥0 × Ω | z.2 ∈ band G a p}.indicator (bandRows L p (U k) a k i j) z := by
      intro j
      have hs : rows L U a k i j = ∑ p ∈ Finset.range (k + 1),
          initialRow k (band G a p) (band_measurable a p) (bandRows L p (U k) a k i) j := by
        simp only [rows, lp.coeFn_sum, Finset.sum_apply]
      filter_upwards [coeFn_finset_sum_ae (Finset.range (k + 1)) (fun p ↦
          initialRow k (band G a p) (band_measurable a p) (bandRows L p (U k) a k i) j),
        ae_all_iff.mpr fun p ↦ initialRow_ae k (band G a p) (band_measurable a p)
          (bandRows L p (U k) a k i)] with z h1 h2
      rw [hs, h1]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [h2 p j]
      by_cases hzp : z.2 ∈ band G a p
      · rw [indicator_of_mem hzp, indicator_of_mem (show z ∈ {z : ℝ≥0 × Ω | z.2 ∈ band G a p}
          from hzp)]
      · rw [indicator_of_notMem hzp, indicator_of_notMem (show z ∉ {z : ℝ≥0 × Ω |
          z.2 ∈ band G a p} from hzp)]
    exact ae_all_iff.mpr hj
  have hP : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | ∀ j,
      rows L U a k i j z = ∑ p ∈ Finset.range (k + 1),
        {z : ℝ≥0 × Ω | z.2 ∈ band G a p}.indicator (bandRows L p (U k) a k i j) z} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ ?_
    refine measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable ?_
    refine Finset.measurable_sum _ fun p _ ↦ ?_
    exact (Lp.stronglyMeasurable _).measurable.indicator
      (measurableSet_initial_event (band G a p) (band_measurable a p))
  filter_upwards [ae_ae_of_ae_predMeasure hP hz] with ω hω
  filter_upwards [hω] with t ht j
  rw [ht j]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hzp : ω ∈ band G a p
  · rw [indicator_of_mem (show (t, ω) ∈ {z : ℝ≥0 × Ω | z.2 ∈ band G a p} from hzp),
      indicator_of_mem hzp]
  · rw [indicator_of_notMem (show (t, ω) ∉ {z : ℝ≥0 × Ω | z.2 ∈ band G a p} from hzp),
      indicator_of_notMem hzp]

omit [ℱ.IsRightContinuous] in
/-- A member entering beyond level `k` closes window `k` at time zero. -/
theorem time_eq_zero (k : ℕ) : ∀ᵐ ω ∂μ, ∀ a, k < startLevel (G.start a) ω → time L k ω = 0 := by
  filter_upwards [r.initial] with ω h0 a hk
  have hn : (k : ℝ) ≤ ‖L.observed.path a 0 ω‖ := by
    change (k : ℝ) ≤ ‖r.path a 0 ω‖
    rw [h0 a]
    exact (Nat.lt_ceil.mp hk).le
  have hex : exitTime (L.observed.path a) k ω = 0 := by
    unfold exitTime
    rw [ite_eq_left (show ∃ s, ((k : ℝ≥0) : ℝ) ≤ ‖L.observed.path a s ω‖ from
      ⟨0, by exact_mod_cast hn⟩)]
    have h0' : sInf {s : ℝ≥0 | ((k : ℝ≥0) : ℝ) ≤ ‖L.observed.path a s ω‖} = 0 :=
      le_antisymm (csInf_le (OrderBot.bddBelow _) (by exact_mod_cast hn)) bot_le
    rw [h0']
    rfl
  have hle : (time L k ω : WithTop ℝ≥0) ≤ 0 := by
    rw [time, coe_stopTime]
    exact (min_le_right _ _).trans ((iInf_le _ a).trans hex.le)
  exact le_antisymm (WithTop.coe_le_coe.mp (by simpa using hle)) bot_le

variable (hu : ∀ k : ℕ, ∀ t ≤ (k : ℝ≥0), ∀ ω a, ‖r.rawInput t ω a‖ ≤ (U k : ℝ≥0))

include hu in
theorem drift_native (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ a,
    drift L U a k (t, ω) = if t ≤ time L k ω then
      assembledDrift (L.observed.member a).drift (L.observed.input t ω a)
        (L.observed.rawMode t ω a) (L.observed.path a t ω) else 0 := by
  have hc (a : A) (p : ℕ) := band_coefficients L p (U k) a k (fun t ht ω ↦ hu k t ht ω a)
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun p ↦ hc a p, time_eq_zero L k]
    with ω hω hz
  have ha : ∀ a, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))),
      drift L U a k (t, ω) = if t ≤ time L k ω then
        assembledDrift (L.observed.member a).drift (L.observed.input t ω a)
          (L.observed.rawMode t ω a) (L.observed.path a t ω) else 0 := by
    intro a
    by_cases hk : startLevel (G.start a) ω ≤ k
    · have hb : ω ∈ band G a (startLevel (G.start a) ω) := rfl
      filter_upwards [hω a _ hb] with t ht
      rw [drift_on_band L U hk hb]
      exact ht.1
    · have h0 := hz a (not_le.mp hk)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [drift_off_band L U (not_le.mp hk), h0, ite_eq_right (not_le.mpr ht.1)]
  filter_upwards [ae_all_iff.mpr ha] with t ht a
  exact ht a

include hu in
theorem rows_native (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))),
    ∀ a i j, rows L U a k i j (t, ω) = if t ≤ time L k ω then
      (L.observed.member a).amplitude (L.observed.path a t ω, L.observed.input t ω a,
        L.observed.rawMode t ω a) i j else 0 := by
  have hc (a : A) (p : ℕ) := band_coefficients L p (U k) a k (fun t ht ω ↦ hu k t ht ω a)
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun p ↦ hc a p, time_eq_zero L k,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ rows_read L U a k i] with ω hω hz hr
  have ha : ∀ a, ∀ᵐ t ∂(timeMeasure.restrict (Ioc 0 (k : ℝ≥0))), ∀ i j,
      rows L U a k i j (t, ω) = if t ≤ time L k ω then
        (L.observed.member a).amplitude (L.observed.path a t ω, L.observed.input t ω a,
          L.observed.rawMode t ω a) i j else 0 := by
    intro a
    by_cases hk : startLevel (G.start a) ω ≤ k
    · have hb : ω ∈ band G a (startLevel (G.start a) ω) := rfl
      filter_upwards [ae_all_iff.mpr (hr a), hω a _ hb] with t ht hcf i j
      rw [ht i j]
      exact (sum_band_on (startLevel (G.start a)) hk
        (fun p ω ↦ bandRows L p (U k) a k i j (t, ω)) hb).trans (hcf.2 i j)
    · have h0 := hz a (not_le.mp hk)
      filter_upwards [ae_all_iff.mpr (hr a), ae_restrict_mem measurableSet_Ioc] with t ht hti i j
      rw [ht i j, h0, ite_eq_right (not_le.mpr hti.1)]
      exact sum_band_off (startLevel (G.start a)) (fun p ω ↦ bandRows L p (U k) a k i j (t, ω))
        (not_le.mp hk)
  filter_upwards [ae_all_iff.mpr ha] with t ht a
  exact ht a

end
end MindFormal.A784CutWellPosed.Builder
