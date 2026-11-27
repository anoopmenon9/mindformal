import MindFormal.Chapters.Ch06.A761WidthSharpness.Draw
import MindFormal.Tools.A761WidthSharpness.Passage
import MindFormal.Tools.A699Shared.SingleBrownian
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The sought content on one draw. Its activity solves the scalar reflected equation of
11.11 (SE1) with its own complete target and its own innovation `χ B_i`; so it lies above
the comparison with any lower target bound and below the comparison with any upper target
bound (the same innovation, SE3's proof), and within twice the target's integral of the
zero-target comparison. The comparisons are 11.11's `sourceComparison` on the sought
source's one-source ground. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open MindFormal.DeterministicBrownianShift.Joint MindFormal.A699Shared
open MindFormal.A739PassageEvaluation
open scoped NNReal

/-- The sought activity's coordinate. -/
abbrev ci : Coord := .inr (.inl 2)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}
  {m χ ς : ℝ} {hm : 0 < m} {hχ : 0 < χ} {hς : 0 < ς} {e : Entry}

omit [ℱ.IsRightContinuous] in
/-- The sought source's one-source ground. -/
theorem soughtGround (hB : BrownianFiltration μ ℱ B) :
    BrownianFiltration μ ℱ (fun _ : Unit ↦ B ci) := single_source_filtration hB ci

/-- The sought content's innovation on the compact horizon `t`: `χ (B_i(s) - B_i(0))`. -/
def soughtDriver (hB : BrownianFiltration μ ℱ B) (χ : ℝ) (t : ℝ≥0) (ω : Ω) :
    C(HorizonTime (t : ℝ), ℝ) :=
  loadedCompactPath χ t (sourcePaths (soughtGround hB) t ω ())

/-- The sought activity on `[0, t]`. -/
def soughtPath {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (t : ℝ≥0) :
    C(HorizonTime (t : ℝ), ℝ) :=
  ⟨fun s ↦ mindActivity (D.real.path.state s) 2,
    ((continuous_apply _).comp D.real.path.state.continuous).comp continuous_subtype_val⟩

theorem source_zero {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (hχ : 0 < χ) :
    continuousSource hB ci 0 ω = 0 := by
  have h := D.driver 0 bot_le ci
  rw [D.real.path.driver_zero] at h
  change (0 : ℝ) = (if (2 : Fin 3) = 2 then χ else ς) * _ at h
  simp only [↓reduceIte] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hχ.ne'

omit [ℱ.IsRightContinuous] in
theorem soughtDriver_apply (t : ℝ≥0) (ω : Ω) (s : HorizonTime (t : ℝ)) :
    soughtDriver hB χ t ω s =
      χ * (continuousSource hB ci s.val.toNNReal ω - continuousSource hB ci 0 ω) := by
  unfold soughtDriver
  rw [Real.toNNReal_of_nonneg s.property.1]
  rfl

/-- SE1 for the sought content on one draw: its own complete target, its own innovation and
the floor push. -/
theorem sought_dynamics {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (hχ : 0 < χ)
    {t : ℝ≥0} (htH : t ≤ H) :
    ScalarDynamics t.coe_nonneg (soughtPath D t) (soughtDriver hB χ t ω)
      (fun s ↦ (1 : ℝ≥0) * (D.real.path.target 2 s -
        (soughtPath D t).IccExtend t.coe_nonneg s)) := by
  set P := D.real.path
  have hν : P.data.activity.ν = 1 := by
    rw [D.data]; exact mind_ν (m := m) (χ := χ) (ς := ς)
  have hT := P.target_integrable 2 t.coe_nonneg
  have hx : Continuous fun s ↦ (soughtPath D t).IccExtend t.coe_nonneg s :=
    (soughtPath D t).continuous.comp continuous_projIcc
  let k : C(HorizonTime (t : ℝ), ℝ) := ⟨fun s ↦ P.realPush s 2,
    ((continuous_apply (2 : Fin 3)).comp P.realPush.continuous).comp continuous_subtype_val⟩
  refine ⟨?_, ⟨k, ?_, ?_, ?_, ?_⟩, fun s ↦ (P.physical s).1 2⟩
  · exact ((hT.sub (hx.intervalIntegrable _ _)).const_mul _)
  · exact (P.reflection_field 2).1
  · intro a b hab
    exact (P.reflection_field 2).2.2.1 a.property.1 b.property.1 hab
  · intro a b hab hpos
    change P.realPush a 2 = P.realPush b 2
    exact (P.reflection_field 2).2.2.2 a b a.property.1 hab fun u hu ↦ by
      have hu' : u ∈ Icc (0 : ℝ) t := ⟨a.property.1.trans hu.1, hu.2.trans b.property.2⟩
      exact hpos ⟨u, hu'⟩ hu
  · intro s
    have hinc := P.activity_increment 2 le_rfl s.property.1
    have hd0 := source_zero D hχ
    have hds : P.driver (s : ℝ).toNNReal ci = χ * continuousSource hB ci (s : ℝ).toNNReal ω := by
      rw [D.driver _ ((Real.toNNReal_le_iff_le_coe.mpr s.property.2).trans htH)]
      change (if (2 : Fin 3) = 2 then χ else ς) * _ = _
      simp only [↓reduceIte]
    have hd00 : P.driver (0 : ℝ).toNNReal ci = 0 := by
      rw [Real.toNNReal_zero, P.driver_zero]; rfl
    have hint : (∫ u in (0 : ℝ)..(s : ℝ), P.data.activity.ν *
        (P.target 2 u - mindActivity (P.state u) 2)) =
        ∫ u in (0 : ℝ)..(s : ℝ), ((1 : ℝ≥0) : ℝ) *
          (P.target 2 u - (soughtPath D t).IccExtend t.coe_nonneg u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le s.property.1] at hu
      have hu' : u ∈ Icc (0 : ℝ) t := ⟨hu.1, hu.2.trans s.property.2⟩
      simp only [hν, NNReal.coe_one]
      rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem _ _ hu']
      rfl
    rw [hint, hds, hd00] at hinc
    rw [(P.reflection_field 2).1] at hinc
    rw [soughtDriver_apply, soughtDriver_apply, hd0]
    change mindActivity (P.state s) 2 = mindActivity (P.state 0) 2 + _ +
      (χ * (continuousSource hB ci (s : ℝ).toNNReal ω - 0) -
        χ * (continuousSource hB ci ((0 : ℝ).toNNReal) ω - 0)) + P.realPush s 2
    rw [Real.toNNReal_zero, hd0]
    linarith

/-- The comparison driven by the sought innovation with target `c`, start `x0`. -/
def soughtComparison (hB : BrownianFiltration μ ℱ B) (χ : ℝ) (t : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 t) (x0 : ℝ) (ω : Ω) : C(HorizonTime (t : ℝ), ℝ) :=
  sourceComparison (soughtGround hB) t 1 c hc x0 χ ω

omit [ℱ.IsRightContinuous] in
theorem soughtComparison_dynamics (t : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 t) {x0 : ℝ} (hx0 : 0 ≤ x0) (ω : Ω) :
    ScalarDynamics t.coe_nonneg (soughtComparison hB χ t c hc x0 ω) (soughtDriver hB χ t ω)
      (fun s ↦ (1 : ℝ≥0) * (c s -
        (soughtComparison hB χ t c hc x0 ω).IccExtend t.coe_nonneg s)) :=
  movingScalar_dynamics t.coe_nonneg 1 c hc hx0 _

omit [ℱ.IsRightContinuous] in
theorem soughtComparison_initial (t : ℝ≥0) (c : ℝ → ℝ)
    (hc : IntervalIntegrable c volume 0 t) {x0 : ℝ} (hx0 : 0 ≤ x0) (ω : Ω) :
    soughtComparison hB χ t c hc x0 ω ⟨0, le_rfl, t.coe_nonneg⟩ = x0 :=
  movingScalar_initial t.coe_nonneg 1 c hc hx0 _

theorem soughtPath_initial {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (t : ℝ≥0) :
    soughtPath D t ⟨0, le_rfl, t.coe_nonneg⟩ = mindActivity e.start.val 2 := by
  change mindActivity (D.real.path.state 0) 2 = _
  rw [D.state0]

/-- Above the comparison with any lower bound of the actual target. -/
theorem sought_above {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (hχ : 0 < χ)
    {t : ℝ≥0} (htH : t ≤ H) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 t)
    (hlo : ∀ s ∈ Icc (0 : ℝ) t, c s ≤ D.real.path.target 2 s) (s : HorizonTime (t : ℝ)) :
    soughtComparison hB χ t c hc (mindActivity e.start.val 2) ω s ≤ soughtPath D t s := by
  have hx0 : 0 ≤ mindActivity e.start.val 2 := e.start.property.1 2
  apply scalar_same_innovation_order t.coe_nonneg _ _ _ _ _
    (soughtComparison_dynamics t c hc hx0 ω) (sought_dynamics D hχ htH) s
  · rw [soughtComparison_initial t c hc hx0, soughtPath_initial]
  · intro u _ hle
    simp only [ContinuousMap.coe_IccExtend, IccExtend_val, NNReal.coe_one, one_mul]
    linarith [hlo u u.property]

/-- Below the comparison with any upper bound of the actual target. -/
theorem sought_below {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (hχ : 0 < χ)
    {t : ℝ≥0} (htH : t ≤ H) (c : ℝ → ℝ) (hc : IntervalIntegrable c volume 0 t)
    (hhi : ∀ s ∈ Icc (0 : ℝ) t, D.real.path.target 2 s ≤ c s) (s : HorizonTime (t : ℝ)) :
    soughtPath D t s ≤ soughtComparison hB χ t c hc (mindActivity e.start.val 2) ω s := by
  have hx0 : 0 ≤ mindActivity e.start.val 2 := e.start.property.1 2
  apply scalar_same_innovation_order t.coe_nonneg _ _ _ _ _
    (sought_dynamics D hχ htH) (soughtComparison_dynamics t c hc hx0 ω) s
  · rw [soughtComparison_initial t c hc hx0, soughtPath_initial]
  · intro u _ hle
    simp only [ContinuousMap.coe_IccExtend, IccExtend_val, NNReal.coe_one, one_mul]
    linarith [hhi u u.property]

/-- Within twice the target's integral of the zero-target comparison. -/
theorem sought_near_zero {H : ℝ≥0} {ω : Ω} (D : Draw hB hnull hm hχ hς e H ω) (hχ : 0 < χ)
    {t : ℝ≥0} (htH : t ≤ H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hint : ∀ s ∈ Icc (0 : ℝ) t, ∫ u in (0 : ℝ)..s, D.real.path.target 2 u ≤ δ)
    (s : HorizonTime (t : ℝ)) :
    soughtPath D t s ≤ soughtComparison hB χ t (fun _ ↦ 0) intervalIntegrable_const
      (mindActivity e.start.val 2) ω s + 2 * δ := by
  have hx0 : 0 ≤ mindActivity e.start.val 2 := e.start.property.1 2
  set P := D.real.path
  have hT := P.target_integrable 2 t.coe_nonneg
  have hdyn := sought_dynamics D hχ htH
  -- regroup the target into the driver
  have hshift : ScalarDynamics t.coe_nonneg (soughtPath D t)
      (soughtDriver hB χ t ω + scalarPrimitive t.coe_nonneg (fun u ↦ P.target 2 u) hT)
      (fun u ↦ (1 : ℝ≥0) * (0 - (soughtPath D t).IccExtend t.coe_nonneg u)) := by
    obtain ⟨k, hk0, hkm, hkf, hke⟩ := hdyn.regulator
    have hx : Continuous fun u ↦ (soughtPath D t).IccExtend t.coe_nonneg u :=
      (soughtPath D t).continuous.comp continuous_projIcc
    have hci : Continuous fun u ↦ ((1 : ℝ≥0) : ℝ) *
        (0 - (soughtPath D t).IccExtend t.coe_nonneg u) :=
      continuous_const.mul (continuous_const.sub hx)
    refine ⟨hci.intervalIntegrable _ _, ⟨k, hk0, hkm, hkf, fun r ↦ ?_⟩, hdyn.nonnegative⟩
    have hsub : uIcc (0 : ℝ) (r : ℝ) ⊆ uIcc 0 t := by
      rw [uIcc_of_le r.property.1, uIcc_of_le t.coe_nonneg]
      exact Icc_subset_Icc le_rfl r.property.2
    have he := hke r
    have hsplit : (∫ u in (0 : ℝ)..(r : ℝ), (1 : ℝ≥0) * (P.target 2 u -
        (soughtPath D t).IccExtend t.coe_nonneg u)) =
        (∫ u in (0 : ℝ)..(r : ℝ), P.target 2 u) +
        ∫ u in (0 : ℝ)..(r : ℝ), (1 : ℝ≥0) * (0 - (soughtPath D t).IccExtend t.coe_nonneg u) := by
      rw [← intervalIntegral.integral_add (hT.mono_set hsub) (hci.intervalIntegrable _ _)]
      congr 1; funext u; simp; ring
    rw [hsplit] at he
    change soughtPath D t r = soughtPath D t ⟨0, le_rfl, t.coe_nonneg⟩ + _ +
      ((soughtDriver hB χ t ω r + ∫ u in (0 : ℝ)..(r : ℝ), P.target 2 u) -
        (soughtDriver hB χ t ω ⟨0, le_rfl, t.coe_nonneg⟩ +
          ∫ u in (0 : ℝ)..(0 : ℝ), P.target 2 u)) + k r
    rw [intervalIntegral.integral_same, add_zero]
    linarith
  have h := scalar_dissipative_comparison t.coe_nonneg (soughtPath D t)
    (soughtComparison hB χ t (fun _ ↦ 0) intervalIntegrable_const
      (mindActivity e.start.val 2) ω) _ (soughtDriver hB χ t ω) _ _ hshift
    (soughtComparison_dynamics t _ intervalIntegrable_const hx0 ω) s hδ
    (by rw [soughtComparison_initial t _ _ hx0, soughtPath_initial]; linarith)
    (fun r _ ↦ by
      change |((soughtDriver hB χ t ω r + ∫ u in (0 : ℝ)..(r : ℝ), P.target 2 u) -
        (soughtDriver hB χ t ω ⟨0, le_rfl, t.coe_nonneg⟩ +
          ∫ u in (0 : ℝ)..(0 : ℝ), P.target 2 u)) -
        (soughtDriver hB χ t ω r - soughtDriver hB χ t ω ⟨0, le_rfl, t.coe_nonneg⟩)| ≤ δ
      rw [intervalIntegral.integral_same]
      have hnn : 0 ≤ ∫ u in (0 : ℝ)..(r : ℝ), P.target 2 u :=
        intervalIntegral.integral_nonneg r.property.1 fun u _ ↦ (P.target_bounds 2 u).1
      rw [show (soughtDriver hB χ t ω r + ∫ u in (0 : ℝ)..(r : ℝ), P.target 2 u) -
          (soughtDriver hB χ t ω ⟨0, le_rfl, t.coe_nonneg⟩ + 0) -
          (soughtDriver hB χ t ω r - soughtDriver hB χ t ω ⟨0, le_rfl, t.coe_nonneg⟩) =
          ∫ u in (0 : ℝ)..(r : ℝ), P.target 2 u by ring, abs_of_nonneg hnn]
      exact hint r r.property)
    (fun r _ hle ↦ by
      simp only [ContinuousMap.coe_IccExtend, IccExtend_val, NNReal.coe_one, one_mul]
      linarith)
  linarith

end
end MindFormal.A761WidthSharpness
