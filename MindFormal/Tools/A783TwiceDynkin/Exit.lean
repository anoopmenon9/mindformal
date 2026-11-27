import MindFormal.Tools.A783TwiceDynkin.Expansion
import MindFormal.Tools.GroupsWorld.BandProcess
set_option linter.style.header false

/-! **The window ends early only rarely, given the information at the cut.**

A floor push moves a coordinate no more than the unreflected part moves (`push_le`: at the last
time the push grows the coordinate is on the floor). So on a window whose drift is bounded by
`Mβ`, a move of the state by `δ` before `c + t`, with `2 Mβ t ≤ δ/2`, forces the noise after the
cut to move by `δ/4` in some coordinate. The noise after the cut on an event known at the cut is
a `CutNoise`, so by the sixth-moment bound that has chance `O(t³)` times the event's chance. -/

namespace MindFormal.A783TwiceDynkin
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set GroupsWorld ItoFiltration StieltjesParts
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal Topology

/-- **The floor push grows no more than the unreflected part moves.** If `x = y + k ≥ 0` on
`[c, v]`, `k` nondecreasing and flat while `x > 0`, then `k v − k c ≤ |y u − y c|` at some
`u ∈ [c, v]`. -/
theorem push_le {x y k : ℝ≥0 → ℝ} {c v : ℝ≥0} (hcv : c ≤ v) (hxc : Continuous x)
    (hkc : Continuous k) (hx : ∀ u ∈ Icc c v, x u = y u + k u) (hx0 : ∀ u ∈ Icc c v, 0 ≤ x u)
    (hflat : ∀ a b, c ≤ a → a ≤ b → b ≤ v → (∀ r ∈ Icc a b, 0 < x r) → k a = k b) :
    ∃ u ∈ Icc c v, k v - k c ≤ |y u - y c| := by
  set Z := {u ∈ Icc c v | k u = k v}
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_eq hkc continuous_const)
  have hvZ : v ∈ Z := ⟨⟨hcv, le_rfl⟩, rfl⟩
  have hne : Z.Nonempty := ⟨v, hvZ⟩
  have hbdd : BddBelow Z := ⟨c, fun u hu ↦ hu.1.1⟩
  set u := sInf Z
  have huZ : u ∈ Z := hZc.csInf_mem hne hbdd
  rcases eq_or_lt_of_le huZ.1.1 with hcu | hcu
  · refine ⟨c, ⟨le_rfl, hcv⟩, ?_⟩
    rw [hcu, huZ.2, sub_self, sub_self, abs_zero]
  · have hx0u : x u = 0 := by
      by_contra hne0
      have hpos : 0 < x u := lt_of_le_of_ne (hx0 u huZ.1) (Ne.symm hne0)
      obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hxc.continuousAt (x u / 2)
        (by linarith)
      set e : ℝ≥0 := (η / 2).toNNReal
      have he : (e : ℝ) = η / 2 := Real.coe_toNNReal _ (by linarith)
      set a := max c (u - e)
      have hepos : (0 : ℝ≥0) < e := Real.toNNReal_pos.mpr (by linarith)
      have hau : a < u := max_lt hcu (tsub_lt_self (lt_of_le_of_lt (zero_le) hcu) hepos)
      have hae : (u : ℝ) - e ≤ a := by
        have h1 : ((u - e : ℝ≥0) : ℝ) = max ((u : ℝ) - e) 0 := NNReal.coe_sub_def
        have h2 : ((u - e : ℝ≥0) : ℝ) ≤ a := by exact_mod_cast le_max_right c (u - e)
        linarith [le_max_left ((u : ℝ) - e) 0]
      have hflat' := hflat a u (le_max_left _ _) hau.le huZ.1.2 fun r hr ↦ by
        have h1 : (a : ℝ) ≤ r := by exact_mod_cast hr.1
        have h2 : (r : ℝ) ≤ u := by exact_mod_cast hr.2
        have hd : dist r u < η := by
          rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        have := hball hd
        rw [Real.dist_eq] at this
        have := abs_lt.mp this
        linarith
      have haZ : a ∈ Z := ⟨⟨le_max_left _ _, hau.le.trans huZ.1.2⟩, hflat'.trans huZ.2⟩
      exact absurd (csInf_le hbdd haZ) (not_le.mpr hau)
    refine ⟨u, huZ.1, ?_⟩
    have h1 := hx u huZ.1
    have h2 := hx c ⟨le_rfl, hcv⟩
    have h3 := hx0 c ⟨le_rfl, hcv⟩
    rw [← huZ.2]
    rw [hx0u] at h1
    calc k u - k c = (y c - y u) - x c := by linarith
      _ ≤ y c - y u := by linarith
      _ ≤ |y u - y c| := by rw [abs_sub_comm]; exact le_abs_self _

variable {Ω I J : Type*} [mΩ : MeasurableSpace Ω] [Finite I] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {T : ℝ≥0}

/-- The increment of the noise part of coordinate `i` from the cut `c` to `s ∧ ρ`, on `A`. -/
def cutIncrement (S : Semimartingale (I := I) hB T) (c : ℝ≥0) (ρ : Ω → ℝ≥0) (A : Set Ω) (i : I)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  A.indicator (fun ω ↦ (S.X (min s (ρ ω)) ω i - S.X (min s c) ω i) -
    (S.fv i (min s (ρ ω)) ω - S.fv i (min s c) ω)) ω

omit [Finite I] [Countable J] in
theorem cutIncrement_continuous (S : Semimartingale (I := I) hB T) (c : ℝ≥0) (ρ : Ω → ℝ≥0)
    (A : Set Ω) (i : I) (ω : Ω) : Continuous fun s ↦ cutIncrement S c ρ A i s ω := by
  by_cases hω : ω ∈ A
  · simp only [cutIncrement, indicator_of_mem hω]
    have hX := S.continuous ω
    have hf := S.fv_continuous i ω
    have h1 : Continuous fun s : ℝ≥0 ↦ min s (ρ ω) := continuous_id.min continuous_const
    have h2 : Continuous fun s : ℝ≥0 ↦ min s c := continuous_id.min continuous_const
    exact ((((continuous_apply i).comp hX).comp h1).sub
      (((continuous_apply i).comp hX).comp h2)).sub
      ((hf.comp h1).sub (hf.comp h2))
  · simp only [cutIncrement, indicator_of_notMem hω]
    exact continuous_const

omit [Countable J] in
theorem cutIncrement_adapted (S : Semimartingale (I := I) hB T) {c : ℝ≥0} {ρ : Ω → ℝ≥0}
    (hρ : IsStoppingTime ℱ (fun ω ↦ (ρ ω : WithTop ℝ≥0))) (hcρ : ∀ ω, c ≤ ρ ω) {A : Set Ω}
    (hA : MeasurableSet[ℱ c] A) (i : I) : StronglyAdapted ℱ (cutIncrement S c ρ A i) := by
  intro s
  by_cases hsc : s ≤ c
  · have h0 : cutIncrement S c ρ A i s = fun _ ↦ 0 := by
      funext ω
      have h1 : min s (ρ ω) = s := min_eq_left (hsc.trans (hcρ ω))
      have h2 : min s c = s := min_eq_left hsc
      simp only [cutIncrement, indicator]
      split_ifs
      · rw [h1, h2]; ring
      · rfl
    rw [h0]
    exact stronglyMeasurable_const
  · push Not at hsc
    have hXρ : StronglyMeasurable[ℱ s] fun ω ↦ S.X (min s (ρ ω)) ω i :=
      (continuous_apply i).comp_stronglyMeasurable (stopped_adapted S hρ s)
    have hXc : StronglyMeasurable[ℱ s] fun ω ↦ S.X (min s c) ω i := by
      rw [min_eq_right hsc.le]
      exact ((continuous_apply i).comp_stronglyMeasurable (S.adapted c)).mono (ℱ.mono hsc.le)
    have hfρ : StronglyMeasurable[ℱ s] fun ω ↦ S.fv i (min s (ρ ω)) ω := by
      have h := (S.fv_adapted i).stoppedProcess (S.fv_continuous i) hρ s
      convert h using 1
      funext ω
      rw [stopped_apply]
    have hfc : StronglyMeasurable[ℱ s] fun ω ↦ S.fv i (min s c) ω := by
      rw [min_eq_right hsc.le]
      exact (S.fv_adapted i c).mono (ℱ.mono hsc.le)
    exact ((hXρ.sub hXc).sub (hfρ.sub hfc)).indicator (ℱ.mono hsc.le A hA)

omit [Finite I] [Countable J] in
theorem cutIncrement_abs_le (S : Semimartingale (I := I) hB T) {c : ℝ≥0} {ρ : Ω → ℝ≥0}
    (hcρ : ∀ ω, c ≤ ρ ω) (A : Set Ω) (i : I) {b : ℝ}
    (hMb : ∀ ω u, c ≤ u → u ≤ ρ ω → |(S.X u ω i - S.X c ω i) - (S.fv i u ω - S.fv i c ω)| ≤ b)
    (s : ℝ≥0) (ω : Ω) : |cutIncrement S c ρ A i s ω| ≤ |b| := by
  by_cases hω : ω ∈ A
  · rw [cutIncrement, indicator_of_mem hω]
    by_cases hsc : s ≤ c
    · rw [min_eq_left (hsc.trans (hcρ ω)), min_eq_left hsc, sub_self, sub_self, sub_self,
        abs_zero]
      exact abs_nonneg _
    · push Not at hsc
      rw [min_eq_right hsc.le]
      exact (hMb ω _ (le_min hsc.le (hcρ ω)) (min_le_right _ _)).trans (le_abs_self _)
  · rw [cutIncrement, indicator_of_notMem hω, abs_zero]
    exact abs_nonneg _

omit [Finite I] [Countable J] [IsProbabilityMeasure μ] in
theorem indicator_one_measurable {A : Set Ω} {c : ℝ≥0} (hA : MeasurableSet[ℱ c] A) :
    Measurable[ℱ c] (A.indicator fun _ ↦ (1 : ℝ)) :=
  measurable_const.indicator hA

omit mΩ [Finite I] [Countable J] [IsProbabilityMeasure μ] in
theorem indicator_one_le (A : Set Ω) (ω : Ω) : |A.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
  by_cases h : ω ∈ A <;> simp [h]

/-- **The noise of coordinate `i` after the cut, on an event known at the cut, up to the window
stopped at `c + t`, is a cut noise** with energy at most the window's covariance bound. -/
def cutNoise (S : Semimartingale (I := I) hB T) {c : ℝ≥0} {τ : Ω → ℝ≥0} {U : Set (I → ℝ)}
    {β : (I → ℝ) → I → ℝ} {a : (I → ℝ) → I → I → ℝ} {floor : Set I}
    (W : Window S c τ U β a floor) {t : ℝ≥0} (hct : c + t ≤ T) {A : Set Ω}
    (hA : MeasurableSet[ℱ c] A) (i : I) {b : ℝ}
    (hMb : ∀ ω u, c ≤ u → u ≤ τ ω →
      |(S.X u ω i - S.X c ω i) - (S.fv i u ω - S.fv i c ω)| ≤ b)
    {Sa : ℝ} (hSa : 0 ≤ Sa) (haS : ∀ x ∈ U, a x i i ≤ Sa) :
    CutNoise hB T (cutIncrement S c (fun ω ↦ min (τ ω) (c + t)) A i) A c (c + t) Sa where
  row := rowBand T (le_self_add.trans hct) (A.indicator fun _ ↦ (1 : ℝ))
    (indicator_one_measurable hA) (indicator_one_le A)
    (stopRows S (fun ω ↦ min (τ ω) (c + t)) ((W.restrict le_self_add).stopping) i)
  continuous := cutIncrement_continuous S c _ A i
  adapted := cutIncrement_adapted S (W.restrict le_self_add).stopping
    (W.restrict le_self_add).cut_le hA i
  zero ω := by
    have h1 : min (0 : ℝ≥0) (min (τ ω) (c + t)) = 0 := min_eq_left (zero_le)
    have h2 : min (0 : ℝ≥0) c = 0 := min_eq_left (zero_le)
    simp only [cutIncrement, indicator]
    split_ifs
    · rw [h1, h2]; ring
    · rfl
  version := by
    have hρ := (W.restrict (le_self_add : c ≤ c + t)).stopping
    filter_upwards [rowCont_band hB T (le_self_add.trans hct) (A.indicator fun _ ↦ (1 : ℝ))
      (indicator_one_measurable hA) (indicator_one_le A)
      (stopRows S (fun ω ↦ min (τ ω) (c + t)) hρ i),
      rowCont_stopSet hB T (S.rows i) hρ, S.decomposition] with ω h1 h2 h3 s
    rw [h1 s]
    have h2' : ∀ u, rowCont hB T (stopRows S (fun ω ↦ min (τ ω) (c + t)) hρ i) u ω =
        S.X (min u (min (τ ω) (c + t))) ω i - S.start ω i -
          S.fv i (min u (min (τ ω) (c + t))) ω := fun u ↦ by
      have := h2 u
      simp only [stopRows] at this ⊢
      rw [this, stopped_apply, h3 _ i]
      ring
    rw [h2', h2']
    have hρT : min (τ ω) (c + t) ≤ T := (min_le_right _ _).trans hct
    have hcρ : c ≤ min (τ ω) (c + t) := le_min (W.cut_le ω) le_self_add
    have e1 : min (min s T) (min (τ ω) (c + t)) = min s (min (τ ω) (c + t)) := by
      rw [min_assoc, min_eq_right hρT]
    have e2 : min (min s c) (min (τ ω) (c + t)) = min s c :=
      min_eq_left ((min_le_right _ _).trans hcρ)
    rw [e1, e2]
    simp only [cutIncrement, indicator]
    split_ifs <;> ring
  bound := ⟨|b|, cutIncrement_abs_le S (W.restrict le_self_add).cut_le A i
    (fun ω u h1 h2 ↦ hMb ω u h1 (h2.trans (min_le_left _ _)))⟩
  measurable_event := ℱ.le c A hA
  off s ω hω := by simp only [cutIncrement, indicator_of_notMem hω]
  energy_nonneg := hSa
  energy := by
    have hρ := (W.restrict (le_self_add : c ≤ c + t)).stopping
    set ρ : Ω → ℝ≥0 := fun ω ↦ min (τ ω) (c + t)
    set Z := A.indicator fun _ ↦ (1 : ℝ)
    have hZ := indicator_one_measurable hA
    have hab : c ≤ T := le_self_add.trans hct
    have hz : ∀ᵐ z ∂(predMeasure ℱ μ T), rowEnergyDensity (rowBand T hab Z hZ (indicator_one_le A)
        (stopRows S ρ hρ i)) z = bandWeight c T Z z ^ 2 *
          (stopSet (fun ω ↦ (ρ ω : WithTop ℝ≥0))).indicator (rowEnergyDensity (S.rows i)) z := by
      filter_upwards [ae_all_iff.mpr fun j ↦ coeFn_mulBand T hab Z hZ (indicator_one_le A)
        (stopRows S ρ hρ i j), ae_all_iff.mpr fun j ↦ restrictRow_coeFn _
          (measurableSet_stopSet hρ) (S.rows i) j] with z h1 h2
      rw [rowEnergyDensity_eq]
      change ∑' j, (mulBand T hab Z hZ (indicator_one_le A) (stopRows S ρ hρ i j) z) ^ 2 = _
      simp only [h1]
      change ∑' j, (bandWeight c T Z z * (restrictRow T _ (measurableSet_stopSet hρ)
        (S.rows i) j) z) ^ 2 = _
      simp only [h2]
      by_cases hzS : z ∈ stopSet (fun ω ↦ ((min (τ ω) (c + t) : ℝ≥0) : WithTop ℝ≥0))
      · have hzS' : z ∈ stopSet (fun ω ↦ (ρ ω : WithTop ℝ≥0)) := hzS
        simp only [indicator_of_mem hzS, indicator_of_mem hzS', mul_pow]
        rw [tsum_mul_left, rowEnergyDensity_eq]
      · have hzS' : z ∉ stopSet (fun ω ↦ (ρ ω : WithTop ℝ≥0)) := hzS
        simp only [indicator_of_notMem hzS, indicator_of_notMem hzS', mul_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero]
    have hP : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | rowEnergyDensity (rowBand T hab Z hZ
        (indicator_one_le A) (stopRows S ρ hρ i)) z = bandWeight c T Z z ^ 2 *
          (stopSet (fun ω ↦ (ρ ω : WithTop ℝ≥0))).indicator (rowEnergyDensity (S.rows i)) z} := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurableSet_eq_fun (rowEnergyDensity_measurable _)
        (((measurable_bandWeight hab hZ).pow_const 2).mul
          ((rowEnergyDensity_measurable _).indicator (measurableSet_stopSet hρ)))
    filter_upwards [ae_ae_of_ae_predMeasure hP hz, W.cov, W.local_ae] with ω h1 h2 h3
    obtain ⟨hU, -⟩ := h3
    filter_upwards [h1, h2] with s e1 e2
    rw [e1]
    have he : rowEnergyDensity (S.rows i) (s, ω) = rowCovDensity (S.rows i) (S.rows i) (s, ω) := by
      rw [rowEnergyDensity_eq]
      simp only [rowCovDensity, sq]
    have hE0 : 0 ≤ rowEnergyDensity (S.rows i) (s, ω) := rowEnergyDensity_nonneg _ _
    simp only [bandWeight, Z, Set.indicator, mem_stopSet_iff]
    split_ifs with hs hA' hsρ hsct hsct' <;>
      simp only [one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, mul_zero, le_refl] <;> try exact hSa
    · have hsτ : s ≤ τ ω := hsρ.trans (min_le_left _ _)
      rw [he, e2 hs.1 hsτ i i]
      exact haS _ (hU (hs.1.trans_le hsτ) s hs.1.le hsτ)
    · exact absurd ⟨hs.1, hsρ.trans (min_le_right _ _)⟩ hsct


omit [Finite I] in
/-- **The window ends before `c + t` only rarely, given the information at the cut.** If the
window ends early only by a failure event, a move of the state by `δ`, or a move of the noise
part by `b`, then on every event `A` known at the cut the chance of an early end is at most the
failure's chance plus `|I| · 15 S³ t³ μ(A) / min(δ/4, b)⁶`. -/
theorem exit_bound [Fintype I] (S : Semimartingale (I := I) hB T) {c : ℝ≥0} {τ : Ω → ℝ≥0}
    {U : Set (I → ℝ)} {β : (I → ℝ) → I → ℝ} {a : (I → ℝ) → I → I → ℝ} {floor : Set I}
    (W : Window S c τ U β a floor) {t : ℝ≥0} (hct : c + t ≤ T)
    (hfloorU : ∀ x ∈ U, ∀ i ∈ floor, 0 ≤ x i) {Mβ : ℝ} (hβb : ∀ x ∈ U, ∀ i, |β x i| ≤ Mβ)
    {Sa : ℝ} (hSa : 0 ≤ Sa) (haS : ∀ x ∈ U, ∀ i, a x i i ≤ Sa)
    {δ b : ℝ≥0} (hδ : 0 < δ) (hb : 0 < b) (ht : 2 * Mβ * t ≤ (δ : ℝ) / 2)
    (hMb : ∀ ω u i, c ≤ u → u ≤ τ ω →
      |(S.X u ω i - S.X c ω i) - (S.fv i u ω - S.fv i c ω)| ≤ b)
    {Fail : Set Ω}
    {A : Set Ω} (hA : MeasurableSet[ℱ c] A)
    (hexit : ∀ᵐ ω ∂μ, ω ∈ A → τ ω < c + t → ω ∈ Fail ∨ (δ : ℝ) ≤ dist (S.X (τ ω) ω) (S.X c ω) ∨
      ∃ i, (b : ℝ) ≤ |(S.X (τ ω) ω i - S.X c ω i) - (S.fv i (τ ω) ω - S.fv i c ω)|) :
    μ.real (A ∩ exitEvent τ c t) ≤ μ.real Fail +
      Fintype.card I *
        (15 * Sa ^ 3 * (t : ℝ) ^ 3 * μ.real A / ((min (δ / 4) b : ℝ≥0) : ℝ) ^ 6) := by
  set b' : ℝ≥0 := min (δ / 4) b
  have hb' : 0 < b' := lt_min (by positivity) hb
  have hb'δ : (b' : ℝ) ≤ δ / 4 := by
    have : b' ≤ δ / 4 := min_le_left _ _
    exact_mod_cast this
  have hb'b : (b' : ℝ) ≤ b := by exact_mod_cast (min_le_right _ _ : b' ≤ b)
  set ρ : Ω → ℝ≥0 := fun ω ↦ min (τ ω) (c + t)
  set E : I → Set Ω := fun i ↦ {ω | ∃ s ≤ T, (b' : ℝ) ≤ |cutIncrement S c ρ A i s ω|}
  have hE : ∀ i, μ.real (E i) ≤ 15 * Sa ^ 3 * (t : ℝ) ^ 3 * μ.real A / (b' : ℝ) ^ 6 := by
    intro i
    have hN := cutNoise S W hct hA i (fun ω u h1 h2 ↦ hMb ω u i h1 h2) hSa (fun x hx ↦ haS x hx i)
    have hm := hN.maximal hb'
    have hcl : cutLength c (c + t) T = t := by
      rw [cutLength, min_eq_right (by exact_mod_cast hct : ((c + t : ℝ≥0) : ℝ) ≤ T)]
      push_cast
      rw [max_eq_left (by linarith [t.coe_nonneg])]
      ring
    rw [hcl] at hm
    exact hm
  have hsub : A ∩ exitEvent τ c t ≤ᵐ[μ] (Fail ∪ ⋃ i, E i : Set Ω) := by
    filter_upwards [hexit, W.local_ae] with ω hω hloc hmem
    obtain ⟨hωA, hωe⟩ := hmem
    obtain ⟨hU, hfv, hmono, hoff, hsupp⟩ := hloc
    have hτlt : τ ω < c + t := hωe
    have hρ : ρ ω = τ ω := min_eq_left hτlt.le
    have hτT : τ ω ≤ T := hτlt.le.trans hct
    have hcτ := W.cut_le ω
    -- the cut increment at a time of the window is the noise increment
    have hval : ∀ i u, c ≤ u → u ≤ τ ω → cutIncrement S c ρ A i u ω =
        (S.X u ω i - S.X c ω i) - (S.fv i u ω - S.fv i c ω) := by
      intro i u h1 h2
      simp only [cutIncrement, indicator_of_mem hωA, hρ, min_eq_left h2, min_eq_right h1]
    rcases hω hωA hτlt with hF | hd | ⟨i, hi⟩
    · exact Or.inl hF
    · right
      have hlt : c < τ ω := by
        rcases eq_or_lt_of_le hcτ with he | hl
        · rw [← he, dist_self] at hd
          exact absurd hd (not_le.mpr (by exact_mod_cast hδ))
        · exact hl
      obtain ⟨i, hi⟩ : ∃ i, (δ : ℝ) ≤ |S.X (τ ω) ω i - S.X c ω i| := by
        by_contra hno
        push Not at hno
        have := (dist_pi_lt_iff (by exact_mod_cast hδ)).mpr fun i ↦ by
          rw [Real.dist_eq]; exact hno i
        exact absurd hd (not_le.mpr this)
      have hUr : ∀ r, c ≤ r → r ≤ τ ω → S.X r ω ∈ U := fun r h1 h2 ↦ hU hlt r h1 h2
      have hint : ∀ u, c ≤ u → u ≤ τ ω →
          |∫ r in Ioc c u, β (S.X r ω) i ∂timeMeasure| ≤ Mβ * t := by
        intro u h1 h2
        rw [← Real.norm_eq_abs]
        refine (norm_setIntegral_le_of_norm_le_const (C := Mβ)
          (measure_Ioc_lt_top (μ := timeMeasure)) fun r hr ↦ ?_).trans ?_
        · rw [Real.norm_eq_abs]
          exact hβb _ (hUr r hr.1.le (hr.2.trans h2)) i
        · rw [timeMeasure_real_Ioc h1]
          have hM0 : 0 ≤ Mβ := (abs_nonneg _).trans (hβb _ (hUr c le_rfl hcτ) i)
          have : (u : ℝ) - c ≤ t := by
            have : (u : ℝ) ≤ c + t := by exact_mod_cast h2.trans hτlt.le
            linarith
          exact mul_le_mul_of_nonneg_left this hM0
      -- the noise increments at the two times
      set ΔM := fun u ↦ (S.X u ω i - S.X c ω i) - (S.fv i u ω - S.fv i c ω)
      have hK : ∃ u, c ≤ u ∧ u ≤ τ ω ∧
          W.push i (τ ω) ω - W.push i c ω ≤ Mβ * t + |ΔM u| := by
        by_cases hfl : i ∈ floor
        · obtain ⟨u, hu, hle⟩ := push_le (x := fun r ↦ S.X r ω i)
            (y := fun r ↦ S.X r ω i - W.push i r ω) (k := fun r ↦ W.push i r ω) hcτ
            ((continuous_apply i).comp (S.continuous ω)) (W.push_continuous i ω)
            (fun r _ ↦ by ring) (fun r hr ↦ hfloorU _ (hUr r hr.1 hr.2) i hfl)
            (fun a' b' h1 h2 h3 h4 ↦ hsupp i hfl a' b' h1 h2 h3 h4)
          refine ⟨u, hu.1, hu.2, hle.trans ?_⟩
          have hy : (S.X u ω i - W.push i u ω) - (S.X c ω i - W.push i c ω) =
              (∫ r in Ioc c u, β (S.X r ω) i ∂timeMeasure) + ΔM u := by
            have := hfv i u hu.1 hu.2
            simp only [ΔM]
            linarith
          rw [hy]
          exact (abs_add_le _ _).trans (by linarith [hint u hu.1 hu.2])
        · refine ⟨c, le_rfl, hcτ, ?_⟩
          rw [hoff i hfl (τ ω) hcτ le_rfl, sub_self]
          exact add_nonneg ((abs_nonneg _).trans (hint c le_rfl hcτ)) (abs_nonneg _)
      obtain ⟨u, hcu, huτ, hKle⟩ := hK
      have hK0 : 0 ≤ W.push i (τ ω) ω - W.push i c ω :=
        sub_nonneg.mpr (hmono i ⟨le_rfl, hcτ⟩ ⟨hcτ, le_rfl⟩ hcτ)
      have hdec : S.X (τ ω) ω i - S.X c ω i = (∫ r in Ioc c (τ ω), β (S.X r ω) i ∂timeMeasure) +
          (W.push i (τ ω) ω - W.push i c ω) + ΔM (τ ω) := by
        have := hfv i (τ ω) hcτ le_rfl
        simp only [ΔM]
        linarith
      have h1 := hint (τ ω) hcτ le_rfl
      have hsum : (δ : ℝ) ≤ Mβ * t + (Mβ * t + |ΔM u|) + |ΔM (τ ω)| := by
        rw [hdec] at hi
        refine hi.trans ((abs_add_le _ _).trans ?_)
        have := abs_add_le (∫ r in Ioc c (τ ω), β (S.X r ω) i ∂timeMeasure)
          (W.push i (τ ω) ω - W.push i c ω)
        rw [abs_of_nonneg hK0] at this
        linarith
      have hbig : (δ : ℝ) / 4 ≤ |ΔM u| ∨ (δ : ℝ) / 4 ≤ |ΔM (τ ω)| := by
        by_contra hno
        push Not at hno
        linarith [hno.1, hno.2]
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rcases hbig with hu' | hτ'
      · refine ⟨u, huτ.trans hτT, ?_⟩
        rw [hval i u hcu huτ]
        exact hb'δ.trans hu'
      · refine ⟨τ ω, hτT, ?_⟩
        rw [hval i (τ ω) hcτ le_rfl]
        exact hb'δ.trans hτ'
    · right
      refine mem_iUnion.mpr ⟨i, τ ω, hτT, ?_⟩
      rw [hval i (τ ω) hcτ le_rfl]
      exact hb'b.trans hi
  calc μ.real (A ∩ exitEvent τ c t) ≤ μ.real (Fail ∪ ⋃ i, E i) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ μ.real Fail + μ.real (⋃ i, E i) := measureReal_union_le _ _
    _ ≤ μ.real Fail + ∑ i, μ.real (E i) := add_le_add le_rfl (measureReal_iUnion_fintype_le _)
    _ ≤ μ.real Fail + ∑ _i : I, 15 * Sa ^ 3 * (t : ℝ) ^ 3 * μ.real A / (b' : ℝ) ^ 6 :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hE i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end
end MindFormal.A783TwiceDynkin
