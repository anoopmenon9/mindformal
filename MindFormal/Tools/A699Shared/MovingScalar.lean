import MindFormal.Tools.A699Shared.PassageTime
import MindFormal.Tools.A699Shared.RacePrefix
set_option linter.style.header false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Continuous primitive on a compact horizon of a scalar integrable
forcing. Pointwise continuity of the forcing is not required. -/
def scalarPrimitive {H : ℝ} (hH : 0 ≤ H) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 H) : C(HorizonTime H, ℝ) :=
  ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), f s, by
    have hc : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (Icc 0 H) := by
      simpa only [uIcc_of_le hH] using
        intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
    exact hc.domRestrict⟩

theorem scalarDynamics_remove_primitive {H : ℝ} (hH : 0 ≤ H)
    (x w : C(HorizonTime H, ℝ)) (f g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume 0 H)
    (hx : ScalarDynamics hH x (w + scalarPrimitive hH g hg) f) :
    ScalarDynamics hH x w (fun s ↦ f s + g s) := by
  obtain ⟨k, hk0, hkm, hkf, hke⟩ := hx.regulator
  refine ⟨hx.integrable.add hg, ⟨k, hk0, hkm, hkf, ?_⟩, hx.nonnegative⟩
  intro t
  have hsub : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 H := by
    rw [uIcc_of_le t.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2
  rw [intervalIntegral.integral_add (hx.integrable.mono_set hsub) (hg.mono_set hsub)]
  have he := hke t
  change x t = x ⟨0, le_rfl, hH⟩ + (∫ s in (0 : ℝ)..(t : ℝ), f s) +
    (w t + (∫ s in (0 : ℝ)..(t : ℝ), g s) -
      (w ⟨0, le_rfl, hH⟩ + ∫ s in (0 : ℝ)..0, g s)) + k t at he
  rw [intervalIntegral.integral_same, add_zero] at he
  linarith

/-- The reflected scalar solution for an arbitrary deterministic
interval-integrable target curve. Its construction reduces to the installed
zero-target solver by adding the target's primitive to the driver. Thus no
solution path or desired first-passage distribution is an input. -/
def movingScalar {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target : ℝ → ℝ)
    (ht : IntervalIntegrable target volume 0 H) (start : ℝ)
    (w : C(HorizonTime H, ℝ)) : C(HorizonTime H, ℝ) :=
  scalarOU hH ν 0 start (w + scalarPrimitive hH (fun s ↦ ν * target s) (ht.const_mul _))

theorem movingScalar_dynamics {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H) (hs : 0 ≤ start)
    (w : C(HorizonTime H, ℝ)) :
    ScalarDynamics hH (movingScalar hH ν target ht start w) w
      (fun s ↦ ν * (target s - (movingScalar hH ν target ht start w).IccExtend hH s)) := by
  have hx := scalarOU_dynamics hH ν 0 hs
    (w + scalarPrimitive hH (fun s ↦ ν * target s) (ht.const_mul _))
  have he := scalarDynamics_remove_primitive hH _ w _ _ (ht.const_mul _) hx
  have hf : (fun s ↦ (ν : ℝ) * (0 - (movingScalar hH ν target ht start w).IccExtend hH s) +
      ν * target s) =
      (fun s ↦ ν * (target s - (movingScalar hH ν target ht start w).IccExtend hH s)) := by
    funext s
    ring
  change ScalarDynamics hH (movingScalar hH ν target ht start w) w
    (fun s ↦ (ν : ℝ) * (0 - (movingScalar hH ν target ht start w).IccExtend hH s) +
      ν * target s) at he
  rwa [hf] at he

theorem movingScalar_initial {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H) (hs : 0 ≤ start)
    (w : C(HorizonTime H, ℝ)) :
    movingScalar hH ν target ht start w ⟨0, le_rfl, hH⟩ = start :=
  scalarOU_initial hH ν 0 hs _

/-- The moving-target solver is measurable as a map of its continuous
driver, so its passage law is a constructed probability measure. -/
theorem movingScalar_measurable {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H) (start : ℝ) :
    Measurable (movingScalar hH ν target ht start) :=
  ou_path_measurable hH ν 0 (fun _ ↦ start) _ measurable_const
    (measurable_id.add measurable_const)

/-- The actual constructed moving-target scalar first hit, with the
same infinity convention as the native closed-level search. -/
def movingFirstHit {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0) (target : ℝ → ℝ)
    (ht : IntervalIntegrable target volume 0 H) (start α : ℝ)
    (w : C(HorizonTime H, ℝ)) : ℝ≥0∞ :=
  compactFirstHit hH α (movingScalar hH ν target ht start w)

theorem movingFirstHit_measurable {H : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H) (start α : ℝ) :
    Measurable (movingFirstHit hH ν target ht start α) :=
  (compactFirstHit_measurable hH α).comp
    (movingScalar_measurable hH ν target ht start)

theorem movingFirstHit_zero_iff {H start : ℝ} (hH : 0 ≤ H) (ν : ℝ≥0)
    (target : ℝ → ℝ) (ht : IntervalIntegrable target volume 0 H) (hs : 0 ≤ start)
    (α : ℝ) (w : C(HorizonTime H, ℝ)) :
    movingFirstHit hH ν target ht start α w = 0 ↔ α ≤ start := by
  rw [movingFirstHit, compactFirstHit_zero_iff,
    movingScalar_initial hH ν target ht hs]

/-- Derives the race prefix comparison from the primitive scalar reflected
equations and deterministic target enclosures only up to the first actual
arrival. Targets may be merely integrable in time; actual targets may
depend on the entire native history. -/
theorem movingScalar_race_prefix {I : Type*} (H : ℝ≥0) (α : ℝ) (ν : ℝ≥0)
    (x w : I → C(HorizonTime (H : ℝ), ℝ)) (target : I → ℝ → ℝ)
    (lo hi : I → ℝ → ℝ) (hlo : ∀ j, IntervalIntegrable (lo j) volume 0 H)
    (hhi : ∀ j, IntervalIntegrable (hi j) volume 0 H)
    (hx : ∀ j, ScalarDynamics H.coe_nonneg (x j) (w j)
      (fun s ↦ ν * (target j s - (x j).IccExtend H.coe_nonneg s)))
    (hb : ∀ t, (∀ j, ∀ s < t, x j s < α) →
      ∀ j, lo j t ≤ target j t ∧ target j t ≤ hi j t) :
    RacePrefixComparison H α x
      (fun j ↦ movingScalar H.coe_nonneg ν (lo j) (hlo j)
        (x j ⟨0, le_rfl, H.coe_nonneg⟩) (w j))
      (fun j ↦ movingScalar H.coe_nonneg ν (hi j) (hhi j)
        (x j ⟨0, le_rfl, H.coe_nonneg⟩) (w j)) := by
  intro t hbefore j
  have hxs := (hx j).nonnegative ⟨0, le_rfl, H.coe_nonneg⟩
  have hb' (s : HorizonTime (H : ℝ)) (hst : s ≤ t) :=
    hb s (fun k r hrs ↦ hbefore k r (hrs.trans_le hst)) j
  constructor
  · apply scalar_same_innovation_order H.coe_nonneg _ (x j) (w j) _ _
      (movingScalar_dynamics H.coe_nonneg ν (lo j) (hlo j) hxs (w j)) (hx j) t
    · rw [movingScalar_initial H.coe_nonneg ν (lo j) (hlo j) hxs]
    · intro s hst hle
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
      apply mul_le_mul_of_nonneg_left _ ν.coe_nonneg
      linarith [(hb' s hst).1]
  · apply scalar_same_innovation_order H.coe_nonneg (x j) _ (w j) _ _ (hx j)
      (movingScalar_dynamics H.coe_nonneg ν (hi j) (hhi j) hxs (w j)) t
    · rw [movingScalar_initial H.coe_nonneg ν (hi j) (hhi j) hxs]
    · intro s hst hle
      simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_val]
      apply mul_le_mul_of_nonneg_left _ ν.coe_nonneg
      linarith [(hb' s hst).2]

end
end MindFormal.A699Shared
