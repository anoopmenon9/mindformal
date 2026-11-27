import MindFormal.Tools.A630TwoRaces.Variation
import MindFormal.Run.CountableScopeRepair.CompleteVariation
set_option linter.style.header false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair OriginalWindows
open scoped NNReal ENNReal Topology BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Countable J] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {H : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {loading : ℝ≥0 × Ω → J → ℝ}

/-- The part of a window after a deterministic time uses the same original
sources and the predictable complement of its initial interval. -/
def windowAfter (w : Window hB H X loading) (a : ℝ≥0) :
    Window hB H (fun t ω ↦ X t ω - X (min t a) ω)
      (fun z j ↦ if a < z.1 then loading z j else 0) where
  time := w.time
  time_le := w.time_le
  stopping := w.stopping
  row := w.row - (w.stop (fun _ ↦ (a : WithTop ℝ≥0))
    (isStoppingTime_const ℱ a)).row
  row_native := by
    let v := w.stop (fun _ ↦ (a : WithTop ℝ≥0)) (isStoppingTime_const ℱ a)
    have hs := ae_time_of_pred (ae_all_iff.mpr fun j ↦ Lp.coeFn_sub (w.row j) (v.row j))
    filter_upwards [w.row_native, v.row_native, hs] with ω hw hv hs
    filter_upwards [hw, hv, hs] with t hw hv hs j
    refine (hs j).trans ?_
    change w.row j (t, ω) - v.row j (t, ω) = _
    rw [hw j, hv j]
    change (if t ≤ w.time ω then loading (t, ω) j else 0) -
      (if t ≤ w.time ω then
        (stopSet (fun _ : Ω ↦ (a : WithTop ℝ≥0))).indicator
          (fun z ↦ loading z j) (t, ω) else 0) = _
    have hm : (t, ω) ∈ stopSet (fun _ : Ω ↦ (a : WithTop ℝ≥0)) ↔ t ≤ a :=
      WithTop.coe_le_coe
    by_cases ht : t ≤ w.time ω
    · simp only [ht, ↓reduceIte]
      by_cases ha : a < t
      · rw [ite_eq_left ha, indicator_of_notMem (hm.not.mpr (not_le.mpr ha)), sub_zero]
      · rw [ite_eq_right ha, indicator_of_mem (hm.mpr (not_lt.mp ha)), sub_self]
    · simp only [ht, ↓reduceIte, sub_self]
  path_native := by
    let v := w.stop (fun _ ↦ (a : WithTop ℝ≥0)) (isStoppingTime_const ℱ a)
    filter_upwards [w.path_native, rowCont_sub hB H w.row v.row,
      rowCont_stopSet hB H w.row (isStoppingTime_const ℱ a)] with ω hp hs hc t ht
    change rowCont hB H (w.row - v.row) t ω = _
    rw [← hs t]
    change rowCont hB H w.row t ω -
      rowCont hB H (restrictRow H (stopSet (fun _ : Ω ↦ (a : WithTop ℝ≥0)))
        (measurableSet_stopSet (isStoppingTime_const ℱ a)) w.row) t ω = _
    rw [hc t]
    change rowCont hB H w.row t ω - rowCont hB H w.row (stopTime (a : WithTop ℝ≥0) t) ω = _
    have hstop : stopTime (a : WithTop ℝ≥0) t = min t a := by
      apply WithTop.coe_injective
      simp only [coe_stopTime, WithTop.coe_min]
    rw [hstop, hp t ht, hp _ ((min_le_left _ _).trans ht)]
    congr 2
    ac_rfl

omit [Countable J] in
theorem window_bv_loading_zero [Finite J] (w : Window hB H X loading) :
    ∀ᵐ ω ∂μ, w.time ω = H → BoundedVariationOn (fun t ↦ X t ω) (Icc 0 H) →
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc 0 H),
        ∀ j, loading (t, ω) j = 0 := by
  filter_upwards [row_bv_loading_zero hB H w.row, w.path_native, w.row_native]
    with ω hz hp hn hH hv
  have he : EqOn (fun t ↦ rowCont hB H w.row t ω) (fun t ↦ X t ω) (Icc 0 H) := by
    intro t ht
    simpa only [hH, min_eq_left ht.2] using hp t ht.2
  have hr : BoundedVariationOn (fun t ↦ rowCont hB H w.row t ω) (Icc 0 H) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact hv
  filter_upwards [hz hr, hn, ae_restrict_mem measurableSet_Ioc] with t hz hn ht j
  simpa only [hH, ite_eq_left ht.2] using (hn j).symm.trans (hz j)

variable {A : Type*} [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] [Finite J]
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- Constancy is used pathwise on the same full-measure set as QV convergence,
never as a future-dependent conditioning event. -/
theorem flat_read_loading_zero (a : A)
    (b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ)
    (u H : ℝ≥0) : ∀ᵐ ω ∂μ,
    (∀ t ∈ Icc u H, CompleteProjection.read E a b t ω = CompleteProjection.read E a b u ω) →
      ∀ᵐ t ∂MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc u H),
        ∀ j, CompleteProjection.loading E a b (t, ω) j = 0 := by
  let w := fun k ↦ windowAfter (CompleteProjection.window E a b H k) u
  filter_upwards [ae_all_iff.mpr fun k ↦ window_bv_loading_zero (w k),
    CompleteProjection.window_covers E a b H,
    CompleteProjection.finitePart_variation E a b H] with ω hz ⟨k, hk⟩ hv hc
  have he : EqOn (fun t ↦ CompleteProjection.innovation E a b t ω -
      CompleteProjection.innovation E a b (min t u) ω)
      (fun t ↦ -CompleteProjection.finitePart E a b H t ω +
        CompleteProjection.finitePart E a b H (min t u) ω) (Icc 0 H) := by
    intro t ht
    have hr : CompleteProjection.read E a b t ω =
        CompleteProjection.read E a b (min t u) ω := by
      by_cases hu : t ≤ u
      · rw [min_eq_left hu]
      · rw [min_eq_right (not_le.mp hu).le]
        exact hc t ⟨(not_le.mp hu).le, ht.2⟩
    have h₁ := CompleteProjection.accounting E a b H ω ht.2
    have h₂ := CompleteProjection.accounting E a b H ω ((min_le_left t u).trans ht.2)
    rw [hr] at h₁
    linarith only [h₁, h₂]
  have hstop := boundedVariationOn_stopped
    (fun t ω ↦ CompleteProjection.finitePart E a b H t ω)
    (fun _ ↦ (u : WithTop ℝ≥0)) H ω hv
  have hs : BoundedVariationOn
      (fun t ↦ CompleteProjection.finitePart E a b H (min t u) ω) (Icc 0 H) := by
    have hi : EqOn (fun t ↦ CompleteProjection.finitePart E a b H (min t u) ω)
        (fun t ↦ stoppedProcess (fun t ω ↦ CompleteProjection.finitePart E a b H t ω)
          (fun _ ↦ (u : WithTop ℝ≥0)) t ω) (Icc 0 H) := by
      intro t _
      change _ = CompleteProjection.finitePart E a b H (stopTime (u : WithTop ℝ≥0) t) ω
      congr 1
    unfold BoundedVariationOn
    rw [eVariationOn.congr hi]
    exact hstop
  have hb : BoundedVariationOn (fun t ↦ CompleteProjection.innovation E a b t ω -
      CompleteProjection.innovation E a b (min t u) ω) (Icc 0 H) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr he]
    exact boundedVariationOn_add_real (CompleteProjection.bv_neg hv) hs
  have hl := hz k hk hb
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc bot_le le_rfl) hl, ae_restrict_mem measurableSet_Ioc]
    with t ht hm j
  simpa only [hm.1, ↓reduceIte] using ht j

theorem native_not_constant_interval (a : A) (i : Fin (N a))
    (u H : ℝ≥0) (hu : u < H) :
    ∀ᵐ ω ∂μ, ¬∀ t ∈ Icc u H, E.observed.path a t ω = E.observed.path a u ω := by
  let c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) := .inr (.inl i)
  let b : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a) → ℝ := Pi.single c 1
  have hμ : MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc u H) ≠ 0 := by
    intro hz
    have hh := congrArg (fun m : Measure ℝ≥0 ↦ m univ) hz
    rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc] at hh
    change ENNReal.ofReal ((H : ℝ) - u) = 0 at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (show (u : ℝ) < H from hu))).ne' hh
  have : NeBot (ae (MathFin.ItoIntegralL2.timeMeasure.restrict (Ioc u H))) :=
    MeasureTheory.ae_neBot.mpr hμ
  filter_upwards [flat_read_loading_zero E a b u H, E.observed.physical] with ω hz hp hc
  have hl := hz (fun t ht ↦ by simp only [CompleteProjection.read, hc t ht])
  obtain ⟨t, ht, hl⟩ := (hl.and (ae_restrict_mem measurableSet_Ioc)).exists
  have ha : (E.observed.path a t ω, E.observed.input t ω a, E.observed.rawMode t ω a) ∈
      instanceArgumentDomain :=
    ⟨hp a t, E.observed.input_nonnegative t ω a, E.observed.rawMode_binary t ω a⟩
  apply (E.admitted a).activity_noise_present _ ha i
  funext j
  have hj := ht j
  simpa [CompleteProjection.loading, b, c, Pi.single_apply] using hj

/-- A single full-measure set excludes every real interval, even when the
interval and alleged settled state are selected after observing the path. -/
theorem native_no_flat_intervals (a : A) (i : Fin (N a)) :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ≥0, u < v →
      ¬∀ t ∈ Icc u v, E.observed.path a t ω = E.observed.path a u ω := by
  have hr (p q : ℚ) : ∀ᵐ ω ∂μ,
      (p : ℝ).toNNReal < (q : ℝ).toNNReal →
      ¬∀ t ∈ Icc (p : ℝ).toNNReal (q : ℝ).toNNReal,
        E.observed.path a t ω = E.observed.path a (p : ℝ).toNNReal ω := by
    by_cases h : (p : ℝ).toNNReal < (q : ℝ).toNNReal
    · exact (native_not_constant_interval E a i _ _ h).mono fun _ hω _ ↦ hω
    · exact .of_forall fun _ h' ↦ (h h').elim
  filter_upwards [ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ hr p q]
    with ω h u v huv hc
  obtain ⟨p, hup, hpv⟩ := exists_rat_btwn (show (u : ℝ) < v from huv)
  obtain ⟨q, hpq, hqv⟩ := exists_rat_btwn hpv
  have hp : 0 ≤ (p : ℝ) := u.coe_nonneg.trans hup.le
  have hq : 0 ≤ (q : ℝ) := hp.trans hpq.le
  have hup' : u ≤ (p : ℝ).toNNReal := by
    change (u : ℝ) ≤ ((p : ℝ).toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hp] using hup.le
  have hpq' : (p : ℝ).toNNReal < (q : ℝ).toNNReal := by
    change ((p : ℝ).toNNReal : ℝ) < ((q : ℝ).toNNReal : ℝ)
    simpa only [Real.coe_toNNReal _ hp, Real.coe_toNNReal _ hq] using hpq
  have hqv' : (q : ℝ).toNNReal ≤ v := by
    change ((q : ℝ).toNNReal : ℝ) ≤ (v : ℝ)
    simpa only [Real.coe_toNNReal _ hq] using hqv.le
  apply h p q hpq'
  intro t ht
  exact (hc t ⟨hup'.trans ht.1, ht.2.trans hqv'⟩).trans
    (hc _ ⟨hup', (hpq'.le.trans hqv')⟩).symm

end
end MindFormal.A630TwoRaces
