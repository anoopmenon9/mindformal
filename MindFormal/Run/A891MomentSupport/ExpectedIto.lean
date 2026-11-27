import MindFormal.Run.A891MomentSupport.BoundedRow
import MindFormal.Tools.A891MomentSupport.ConvexQuadratic
import MindFormal.Tools.A699Shared.ReflectedOriginalIto
import MindFormal.Run.A881NativeBudgets.RandomStart

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedFintypeInType false

namespace MindFormal.A891MomentSupport
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter GroupsWorld ItoFiltration
open CountableScopeRepair A630NativeMargins A672Repairs A699Shared
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped NNReal ENNReal BigOperators Topology

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
  (a : A) (i : Fin (N a)) (H : ℝ≥0)

def activityState (t : ℝ≥0) (ω : Ω) : ℝ := nativeActivity E a i (min t H) ω
def activityDrift (t : ℝ≥0) (ω : Ω) : ℝ :=
  CompleteProjection.writer E a t ω (.inr (.inl i))

def activityOriginalRow {G : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2) :
    OriginalL2 (ℱ:=ℱ) (μ:=μ) H (activityLoading E a i) :=
  boundedOriginalRow (activityWindow E a i H) (activityWindow_covers E a i H) bound

omit [Fintype J] in
theorem activityState_continuous (ω : Ω) : Continuous fun t ↦ activityState E a i H t ω := by
  change Continuous fun t ↦ E.observed.path a (min t H) ω (.inr (.inl i))
  exact ((continuous_apply (.inr (.inl i))).comp (E.observed.continuous a ω)).comp
    (continuous_id.min continuous_const)

omit [Fintype J] in
theorem activityState_adapted : StronglyAdapted ℱ (activityState E a i H) := by
  intro t
  exact (continuous_apply (.inr (.inl i))).comp_stronglyMeasurable
    ((E.observed.adapted a (min t H)).mono (ℱ.mono (min_le_left t H)))

omit [Fintype J] in
theorem activityState_predictable : IsStronglyPredictable ℱ (activityState E a i H) :=
  (activityState_adapted E a i H).isStronglyPredictable_of_leftContinuous
    fun ω _ ↦ (activityState_continuous E a i H ω).continuousWithinAt

def activityFinitePart (r : OriginalL2 (ℱ:=ℱ) (μ:=μ) H (activityLoading E a i))
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  activityState E a i H t ω - activityState E a i H 0 ω - rowCont hB H r.row t ω

omit [Fintype J] in
theorem activityFinitePart_measurable
    (r : OriginalL2 (ℱ:=ℱ) (μ:=μ) H (activityLoading E a i)) (t : ℝ≥0) :
    Measurable (activityFinitePart E a i H r t) := by
  have hm (s : ℝ≥0) := ((activityState_adapted E a i H s).mono (ℱ.le s)).measurable
  exact ((hm t).sub (hm 0)).sub (((rowCont_adapted hB H r.row t).mono (ℱ.le t)).measurable)

theorem activityFinitePart_native
    (r : OriginalL2 (ℱ:=ℱ) (μ:=μ) H (activityLoading E a i))
    (noCap : (E.normal.range a).upper (.inr (.inl i)) = none) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 H,
      activityFinitePart E a i H r t ω =
        timePrimitive H (fun s ↦ activityDrift E a i s ω) t +
          E.normal.lower a t ω (.inr (.inl i)) := by
  have hi := originalL2_identifies r (activityWindow E a i H) (activityWindow_covers E a i H)
  filter_upwards [hi, E.normal.net, E.normal.upper_absent] with ω hi hn hu t ht
  have he := hi t ht.2
  unfold activityFinitePart activityState
  rw [min_eq_left ht.2, zero_min, ← he]
  unfold activityInnovation CompleteProjection.coordinateInnovation nativeActivity mindActivity
  rw [hn a t, Pi.sub_apply, hu a (.inr (.inl i)) noCap t, sub_zero]
  simp only [timePrimitive, min_eq_left ht.2, activityDrift]
  ring

/-- Cumulative Itô on the SAME complete native experiment. The covering
windows construct the unstopped original L² row. The original transformed
row is a true square-integrable martingale; the only floor term is zero.
No expectation identity, UI or stopped-limit premise is supplied. -/
theorem native_convex_ito_all
    (floor0 : (E.normal.range a).lower (.inr (.inl i)) = some 0)
    (noCap : (E.normal.range a).upper (.inr (.inl i)) = none) {G R : ℝ}
    (bound : ∀ ω, ∀ t ∈ Ioc 0 H, ∑ j, activityLoading E a i (t,ω) j ^ 2 ≤ G ^ 2)
    (hR : 0 < R) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      (∀ t, MemLp (M t) 2 μ) ∧ (∀ t, (∫ ω, M t ω ∂μ) = 0) ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ H,
        convexQuadratic R (nativeActivity E a i t ω) -
          convexQuadratic R (nativeActivity E a i 0 ω) =
        (∫ s in Ioc 0 t,
          convexFirst R (nativeActivity E a i s ω) * activityDrift E a i s ω +
            (1/2:ℝ) * convexSecond R (nativeActivity E a i s ω) *
              rowEnergyDensity (activityOriginalRow E a i H bound).row (s,ω) ∂timeMeasure) + M t ω := by
  let r := activityOriginalRow E a i H bound
  let X := activityState E a i H
  let D := activityFinitePart E a i H r
  let K := fun t ω ↦ E.normal.lower a t ω (.inr (.inl i))
  have hp := activityState_predictable E a i H
  have hc : Measurable (X 0) := ((activityState_adapted E a i H 0).mono (ℱ.le 0)).measurable
  have hdecomp : ∀ᵐ ω ∂μ, ∀ s, X s ω = X 0 ω + D s ω + rowCont hB H r.row s ω :=
    .of_forall fun ω s ↦ by dsimp [D, activityFinitePart, X]; ring
  have hb : ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ activityDrift E a i s ω) (Ioc 0 H) timeMeasure :=
    (CompleteProjection.writer_integrable E H).mono fun _ h ↦ h a (.inr (.inl i))
  have hKc : ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ K s ω) (Icc 0 H) := by
    apply Eventually.of_forall
    intro ω
    change ContinuousOn (fun s ↦ E.normal.lower a s ω (.inr (.inl i))) _
    exact ((continuous_apply (.inr (.inl i))).comp (E.normal.lower_continuous a ω)).continuousOn
  have hKm : ∀ᵐ ω ∂μ, MonotoneOn (fun s ↦ K s ω) (Icc 0 H) :=
    E.normal.lower_monotone.mono fun _ h ↦ (h a (.inr (.inl i))).monotoneOn _
  have hKf : ∀ᵐ ω ∂μ, ∀ b d : ℝ≥0, b ≤ d → d ≤ H →
      (∀ s ∈ Icc b d, 0 < X s ω) → K b ω = K d ω := by
    filter_upwards [E.normal.lower_support] with ω hf b d hbd hd hs
    apply hf a (.inr (.inl i)) 0 floor0 b d hbd
    intro s hsd
    have hh := hs s hsd
    simpa only [X,activityState,nativeActivity,mindActivity,
      min_eq_left (hsd.2.trans hd)] using hh
  have hXp : ∀ᵐ ω ∂μ, ∀ s ∈ Icc 0 H, 0 ≤ X s ω := by
    filter_upwards [E.observed.physical] with ω h s hs
    exact (h a (min s H)).1 i
  have hC : ∀ s ω, |deriv (convexQuadratic R) (X s ω)| ≤ 2*R := by
    intro s ω
    rw [deriv_convex hR]
    exact convex_first_bound hR _
  let M := rowCont hB H (scalarItoRow H r.row hp (convex_smooth hR) hC)
  refine ⟨M, fun t ↦ rowCont_memLp hB H t _, fun t ↦ rowCont_integral_zero hB H t _, ?_⟩
  have hi := reflected_original_ito_all hB H r.row (X 0) D X
    (activityDrift E a i) K hdecomp hc (activityFinitePart_measurable E a i H r)
    hp (activityState_continuous E a i H) hb
    (activityFinitePart_native E a i H r noCap) hKc hKm hKf hXp (convex_smooth hR) hC
  filter_upwards [hi] with ω hi t ht
  have he := hi t ht
  simp only [scalarItoGenerator,deriv_convex hR,deriv_convex_first hR,
    convex_first_zero,zero_mul,add_zero] at he
  simp only [X,activityState,min_eq_left ht,zero_min,M,mul_assoc] at he ⊢
  rw [he]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [min_eq_left (hs.2.trans ht)]

end
end MindFormal.A891MomentSupport
