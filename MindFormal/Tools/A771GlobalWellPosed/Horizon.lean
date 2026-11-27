import MindFormal.Tools.A771GlobalWellPosed.Localization
import MindFormal.Tools.GroupsWorld.ScalarHorizon
import MindFormal.Tools.ReflectedRestart
set_option linter.style.header false

/-!
02.12, G01: **a shorter horizon.** The integral against the sources on a horizon `S`, of the
restriction of an integrand on a longer horizon `T`, is almost surely the integral on `T` at every
time up to `S` (`itoVecCont_horizon`, from the scalar identity `itoCont_horizon_at` at each time
and continuity). The zero-floor product reflection on `[0, T]`, read at a time up to `S`, is the
reflection on `[0, S]` (`reflectPath_floor_horizon`, the prefix identity
`productReflection_prefix`).
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 (timeMeasure)
open MindFormal.ItoFiltration MindFormal.GroupsWorld

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}

/-- **The integral on a shorter horizon**: almost surely, at every time up to `S`, the integral on
`S` of the restricted integrand is the integral on `T`. -/
theorem itoVecCont_horizon [IsProbabilityMeasure μ] (hB : BrownianFiltration μ ℱ B) {S T : ℝ≥0}
    (hST : S ≤ T) (f : J → Lp ℝ 2 (predMeasure ℱ μ T)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ S,
      itoVecCont B S (fun j ↦ horizonRestrict hST (f j)) t ω = itoVecCont B T f t ω := by
  have h : ∀ j, ∀ᵐ ω ∂μ, ∀ t, itoCont B j S (horizonRestrict hST (f j)) t ω =
      itoCont B j T (f j) (min t S) ω := by
    intro j
    refine ae_forall_eq_of_continuous (itoCont_continuous hB j S _) ?_
      fun t ↦ itoCont_horizon_at hB j hST (f j) t
    filter_upwards [itoCont_continuous hB j T (f j)] with ω hω
    exact hω.comp (continuous_id.min continuous_const)
  filter_upwards [ae_all_iff.mpr h] with ω hω t ht
  simp only [itoVecCont]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hω j t, min_eq_left ht]

variable {I : Type*} [Fintype I]

/-- **The floor reflection on a shorter horizon**: for a continuous path, the zero-floor product
reflection on `[0, T]` and on `[0, S]` agree at every time up to `S ≤ T`. -/
theorem reflectPath_floor_horizon (mask : I → Bool) {S T : ℝ≥0} (hST : S ≤ T)
    {p : ℝ≥0 → I → ℝ} (hp : Continuous p) {t : ℝ≥0} (ht : t ≤ S) :
    reflectPath (PathReflection.floor mask) T p t =
      reflectPath (PathReflection.floor mask) S p t := by
  rw [reflectPath_of_continuous _ _ hp, reflectPath_of_continuous _ _ hp]
  set a : HorizonTime (T : ℝ) := ⟨S, S.coe_nonneg, by exact_mod_cast hST⟩
  have hpre : toHorizon S p hp = prefixPath a (toHorizon T p hp) := by
    ext u
    rfl
  change productReflection mask (toHorizon T p hp) (horizonPoint T t) =
    productReflection mask (toHorizon S p hp) (horizonPoint S t)
  rw [hpre, productReflection_prefix a mask (toHorizon T p hp)]
  change productReflection mask (toHorizon T p hp) (horizonPoint T t) =
    productReflection mask (toHorizon T p hp) (prefixTime a (horizonPoint S t))
  congr 1
  apply Subtype.ext
  change ((min t T : ℝ≥0) : ℝ) = ((min t S : ℝ≥0) : ℝ)
  rw [min_eq_left (ht.trans hST), min_eq_left ht]

end
end MindFormal.A771GlobalWellPosed
