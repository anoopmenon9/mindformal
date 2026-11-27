import MindFormal.Tools.ScalarOU
import MindFormal.Tools.SolverMeasurability
import MindFormal.Tools.NativeTimes
import Mathlib.Probability.Independence.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- First visit to a closed level by a continuous path on a closed compact
horizon. Constant endpoint extension retains infinity when there is no
visit and does not introduce a later visit. Entering awareness has time zero. -/
def compactFirstHit {H : ℝ} (hH : 0 ≤ H) (α : ℝ)
    (x : C(HorizonTime H, ℝ)) : ℝ≥0∞ :=
  nativeTime (fun t (y : C(HorizonTime H, ℝ)) (_ : Unit) ↦
    y.IccExtend hH t - α) (fun _ ↦ 0) x

theorem compactFirstHit_le {H : ℝ} (hH : 0 ≤ H) (α : ℝ)
    (x : C(HorizonTime H, ℝ)) (t : ℝ≥0) :
    compactFirstHit hH α x ≤ t ↔
      ∃ s : ℝ≥0, s ≤ t ∧ α ≤ x.IccExtend hH s := by
  have hc : ∀ _ : Unit, Continuous (fun s : ℝ≥0 ↦ x.IccExtend hH s - α) :=
    fun _ ↦ ((x.IccExtend hH).continuous.comp NNReal.continuous_coe).sub continuous_const
  change nativeTime (fun t (y : C(HorizonTime H, ℝ)) (_ : Unit) ↦
    y.IccExtend hH t - α) (fun _ ↦ 0) x ≤ (t : WithTop ℝ≥0) ↔ _
  rw [nativeTime_le_iff hc t]
  simp only [zero_le, true_and, exists_const, sub_nonneg]

/-- First passage is a measurable map of the entire continuous path;
the proof uses the closed-level native stopping time, including time zero. -/
theorem compactFirstHit_measurable {H : ℝ} (hH : 0 ≤ H) (α : ℝ) :
    Measurable (compactFirstHit hH α) := by
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(HorizonTime H, ℝ)) :=
    Filtration.const ℝ≥0 inferInstance le_rfl
  have ha : ∀ _ : Unit, StronglyAdapted ℱ
      (fun t (x : C(HorizonTime H, ℝ)) ↦ x.IccExtend hH t - α) := by
    intro _ t
    change StronglyMeasurable (fun x : C(HorizonTime H, ℝ) ↦ x.IccExtend hH t - α)
    exact ((ContinuousMap.measurable_eval (Set.projIcc 0 H hH t)).sub_const α).stronglyMeasurable
  have hc : ∀ (x : C(HorizonTime H, ℝ)) (_ : Unit),
      Continuous (fun t : ℝ≥0 ↦ x.IccExtend hH t - α) :=
    fun x _ ↦ ((x.IccExtend hH).continuous.comp NNReal.continuous_coe).sub continuous_const
  exact (isStoppingTime_nativeTime ha hc (isStoppingTime_const ℱ 0)).measurable'

/-- The atom at zero is exactly entering awareness, including equality. -/
theorem compactFirstHit_zero_iff {H : ℝ} (hH : 0 ≤ H) (α : ℝ)
    (x : C(HorizonTime H, ℝ)) :
    compactFirstHit hH α x = 0 ↔ α ≤ x ⟨0, le_rfl, hH⟩ := by
  have hz : x.IccExtend hH (0 : ℝ) = x ⟨0, le_rfl, hH⟩ :=
    Set.IccExtend_val hH x ⟨0, le_rfl, hH⟩
  constructor
  · intro he
    obtain ⟨s, hs, hα⟩ := (compactFirstHit_le hH α x 0).mp (by rw [he]; exact le_rfl)
    have hs0 : s = 0 := le_antisymm hs (zero_le)
    simpa only [hs0, NNReal.coe_zero, hz] using hα
  · intro hα
    apply le_antisymm _ (zero_le)
    exact (compactFirstHit_le hH α x 0).mpr ⟨0, le_rfl, by
      simpa only [NNReal.coe_zero, hz] using hα⟩

/-- A visit on the closed horizon bounds the constructed first-hit time. -/
theorem compactFirstHit_le_of_hit {H : ℝ} (hH : 0 ≤ H) (α : ℝ)
    (x : C(HorizonTime H, ℝ)) (t : HorizonTime H) (ht : α ≤ x t) :
    compactFirstHit hH α x ≤ (t.val.toNNReal : ℝ≥0∞) := by
  apply (compactFirstHit_le hH α x _).mpr
  exact ⟨_, le_rfl, by
    simpa only [Real.coe_toNNReal _ t.property.1, ContinuousMap.coe_IccExtend,
      Set.IccExtend_val] using ht⟩

/-- Closed-level attainment and strict non-arrival before a finite first
hit are derived from continuity, including a hit at the initial endpoint. -/
theorem compactFirstHit_attained (H : ℝ≥0) (α : ℝ)
    (x : C(HorizonTime (H : ℝ), ℝ)) (hh : compactFirstHit H.coe_nonneg α x ≤ H) :
    ∃ t : HorizonTime (H : ℝ),
      compactFirstHit H.coe_nonneg α x = (t.val.toNNReal : ℝ≥0∞) ∧ α ≤ x t ∧
        ∀ s : HorizonTime (H : ℝ), s < t → x s < α := by
  let r := (compactFirstHit H.coe_nonneg α x).toNNReal
  have hr : compactFirstHit H.coe_nonneg α x = (r : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hh)).symm
  have hrH : (r : ℝ) ≤ H := by
    have hn : r ≤ H := ENNReal.coe_le_coe.mp (by rwa [← hr])
    exact_mod_cast hn
  obtain ⟨s, hsr, hα⟩ := (compactFirstHit_le H.coe_nonneg α x r).mp hr.le
  have hrs : r ≤ s := by
    have hh' := (compactFirstHit_le H.coe_nonneg α x s).mpr ⟨s, le_rfl, hα⟩
    rw [hr] at hh'
    exact ENNReal.coe_le_coe.mp hh'
  have hes : s = r := le_antisymm hsr hrs
  subst s
  let t : HorizonTime (H : ℝ) := ⟨r, r.coe_nonneg, hrH⟩
  refine ⟨t, by simpa only [t, Real.toNNReal_coe] using hr, ?_, ?_⟩
  · change α ≤ x.IccExtend H.coe_nonneg (t : ℝ) at hα
    simpa only [ContinuousMap.coe_IccExtend, Set.IccExtend_val] using hα
  · intro u hut
    by_contra hu
    have hle := compactFirstHit_le_of_hit H.coe_nonneg α x u (le_of_not_gt hu)
    rw [hr] at hle
    have hru : (r : ℝ) ≤ u := by
      have he : (r : ℝ) ≤ (u.val.toNNReal : ℝ) := by
        exact_mod_cast (ENNReal.coe_le_coe.mp hle)
      simpa only [Real.coe_toNNReal _ u.property.1] using he
    exact (not_lt_of_ge hru) hut

/-- The real compact horizon embedded in extended nonnegative time. -/
def horizonClock {H : ℝ} (t : HorizonTime H) : ℝ≥0∞ := t.val.toNNReal

theorem horizonClock_strictMono {H : ℝ} : StrictMono (@horizonClock H) := by
  intro s t hst
  apply ENNReal.coe_lt_coe.mpr
  apply NNReal.coe_lt_coe.mp
  simpa only [Real.coe_toNNReal _ s.property.1,
    Real.coe_toNNReal _ t.property.1] using (show (s : ℝ) < t from hst)

theorem horizonClock_le_horizon (H : ℝ≥0) (t : HorizonTime (H : ℝ)) :
    horizonClock t ≤ H :=
  ENNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr t.property.2)

/-- A path stays strictly below its bar before its first hit. -/
theorem compactFirstHit_before {H : ℝ} (hH : 0 ≤ H) (α : ℝ)
    (x : C(HorizonTime H, ℝ)) (s : HorizonTime H)
    (hs : horizonClock s < compactFirstHit hH α x) : x s < α := by
  by_contra hh
  exact (not_le_of_gt hs) (compactFirstHit_le_of_hit hH α x s (le_of_not_gt hh))

/-- A specified finite first-hit time is itself a hit. -/
theorem compactFirstHit_hit_at (H : ℝ≥0) (α : ℝ)
    (x : C(HorizonTime (H : ℝ), ℝ)) (t : HorizonTime (H : ℝ))
    (ht : compactFirstHit H.coe_nonneg α x = horizonClock t) : α ≤ x t := by
  obtain ⟨s, hs, hh, _⟩ := compactFirstHit_attained H α x
    (ht.le.trans (horizonClock_le_horizon H t))
  have hst : s = t := horizonClock_strictMono.injective (hs.symm.trans ht)
  simpa only [hst] using hh

/-- Constant endpoint extension has only genuine horizon hits or no-hit
mass at infinity; it creates no later finite hit. -/
theorem compactFirstHit_finite_or_top (H : ℝ≥0) (α : ℝ)
    (x : C(HorizonTime (H : ℝ), ℝ)) :
    compactFirstHit H.coe_nonneg α x ≤ H ∨ compactFirstHit H.coe_nonneg α x = ⊤ := by
  by_cases hh : compactFirstHit H.coe_nonneg α x = ⊤
  · exact Or.inr hh
  left
  let r := (compactFirstHit H.coe_nonneg α x).toNNReal
  have hr : compactFirstHit H.coe_nonneg α x = (r : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hh).symm
  obtain ⟨s, _, hs⟩ := (compactFirstHit_le H.coe_nonneg α x r).mp hr.le
  let t := Set.projIcc 0 (H : ℝ) H.coe_nonneg (s : ℝ)
  have ht : α ≤ x t := hs
  exact (compactFirstHit_le_of_hit H.coe_nonneg α x t ht).trans
    (horizonClock_le_horizon H t)

theorem compactFirstHit_horizon_iff (H : ℝ≥0) (α : ℝ)
    (x : C(HorizonTime (H : ℝ), ℝ)) :
    compactFirstHit H.coe_nonneg α x ≤ H ↔ ∃ t, α ≤ x t := by
  constructor
  · intro hh
    obtain ⟨t, _, ht, _⟩ := compactFirstHit_attained H α x hh
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact (compactFirstHit_le_of_hit H.coe_nonneg α x t ht).trans
      (horizonClock_le_horizon H t)

/-- Measurability of the constructed scalar OU solution for arbitrary
measurable start and continuous driver. This lower-layer version is usable
by probability tools without importing a Run or Chapter module. -/
theorem ou_path_measurable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ}
    (hH : 0 ≤ H) (ν : ℝ≥0) (target : ℝ) (start : Ω → ℝ)
    (w : Ω → C(HorizonTime H, ℝ)) (hs : Measurable start) (hw : Measurable w) :
    Measurable (fun z ↦ scalarOU hH ν target (start z) (w z)) := by
  let b := fun (_ : Ω) (_ : ℝ) ↦ scalarOUDrift ν target
  have hi (z : Ω) (x : C(HorizonTime H, Fin 1 → ℝ)) :
      IntervalIntegrable (fun t ↦ b z t (x.IccExtend hH t)) volume 0 H :=
    ((scalarOUDrift_lipschitz ν target).continuous.comp
      (x.IccExtend hH).continuous).intervalIntegrable _ _
  have hv := timeReflectedSolution_measurable hH (fun _ : Fin 1 ↦ true) b
    ((scalarOUDrift_lipschitz ν target).continuous.measurable.comp measurable_snd) hi
    (fun _ ↦ ⟨ν, fun _ _ ↦ scalarOUDrift_lipschitz ν target⟩)
    (fun z _ ↦ start z) (fun z ↦ scalarOUDriver hH (w z))
    (fun z ↦ scalarOUVector hH ν target (start z) (w z))
    (Measurable.of_eval (fun _ ↦ hs)) (by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      apply Measurable.of_eval
      intro i
      change Measurable (fun z ↦ w z t - w z ⟨0, le_rfl, hH⟩)
      exact ((ContinuousMap.measurable_eval t).comp hw).sub
        ((ContinuousMap.measurable_eval (⟨0, le_rfl, hH⟩ : HorizonTime H)).comp hw))
    (fun z ↦ scalarOU_fixed hH ν target (start z) (w z))
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (measurable_pi_apply 0).comp ((ContinuousMap.measurable_eval t).comp hv)

/-- The first-hit time is computed from the constructed reflected solver,
not supplied as a CDF or a claimed passage law. -/
def ouFirstHit {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target start α : ℝ)
    (w : C(HorizonTime H, ℝ)) : ℝ≥0∞ :=
  compactFirstHit hH α (scalarOU hH ν target start w)

theorem ouFirstHit_measurable {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target start α : ℝ) :
    Measurable (ouFirstHit hH ν target start α) :=
  (compactFirstHit_measurable hH α).comp
    (ou_path_measurable hH ν target (fun _ ↦ start) id measurable_const measurable_id)

/-- Independent continuous innovation paths give independent constructed
reflected first-hit times for deterministic targets and entering states.
This proves the independence needed by the Stieltjes race formula even
though the native interacting coordinates need not be independent. -/
theorem independent_ouFirstHit {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target start α : I → ℝ)
    (w : I → Ω → C(HorizonTime H, ℝ)) (hi : iIndepFun w μ) :
    iIndepFun (fun i ω ↦ ouFirstHit hH ν (target i) (start i) (α i) (w i ω)) μ :=
  hi.comp (fun i ↦ ouFirstHit hH ν (target i) (start i) (α i))
    (fun i ↦ ouFirstHit_measurable hH ν (target i) (start i) (α i))

/-- Nonnegative entering states give exactly the required initial atom,
including zero horizon and zero awareness level. -/
theorem ouFirstHit_zero_iff {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (target α : ℝ) (hs : 0 ≤ start) (w : C(HorizonTime H, ℝ)) :
    ouFirstHit hH ν target start α w = 0 ↔ α ≤ start := by
  rw [ouFirstHit, compactFirstHit_zero_iff, scalarOU_initial hH ν target hs]

end
end MindFormal.A699Shared
