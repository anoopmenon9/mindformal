import MindFormal.Run.A630NativeMargins.Margins
import MindTag

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630NativeMargins
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration A678NativeEncounter
open CountableScopeRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- RP12 on the complete native product. The printed local enclosure,
full-writer Lipschitz/mismatch, input-exit, original loading and artificial
clearance conditions are conditional premises. The common probability event
and all actual path errors are derived by the installed finite enclosure.
Every II writer, III kind/horizon, D4 trace, gain, actual input, mode and
unfinished pulse remains in `groupWriter`; the physical zero floor needs no
clearance. The four verified functional sensitivities protect an arbitrary
countable conjunction on that one event, with its probability paid once.
This does not assume a native winner or preservation of a release clock. -/
@[clause "02.20" 4]
theorem result_02_20_4_L636
    (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
    {H : ℝ≥0}
    (R : CheckedReference (N := N) (n := n) (V := V) (Λ := Λ) hB H)
    (floor : A674GeneralNoise.FloorOnly E)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    {d0 b L Δ radius ε : ℝ} (hd0 : 0 ≤ d0) (hb : 0 < b) (hL : 0 ≤ L) (hΔ : 0 ≤ Δ)
    (cap : GroupCoordinate (N := N) (n := n) (V := V) (Λ := Λ) → ℝ)
    (hc : ∀ c, 0 ≤ cap c)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (budget : ∀ ω ∈ enclosure, TransferBudget E R τ ω d0 b L Δ radius cap)
    (close : 2 * (d0 + b + Δ) * Real.exp (2 * L * H) < radius)
    (Sx Sv : Bool → ℝ) (hx : ∀ c, 0 ≤ Sx c) (hv : ∀ c, 0 ≤ Sv c)
    (hs : ScoreSensitivity E R enclosure radius Sx Sv)
    {K : Type*} [Countable K]
    (F : K → MarginView (N := N) (n := n) (V := V) H → ℝ)
    (Lx Lv Lo Ly : K → ℝ)
    (sensitivity : ∀ k, MarginSensitivity (F k) (Lx k) (Lv k) (Lo k) (Ly k))
    (measurable : ∀ k, Measurable (fun ω ↦ F k (stateView E (groupPath E H ω))))
    (margin : ∀ ω ∈ enclosure, ∀ k,
      let δ := 2 * (d0 + b + Δ) * Real.exp (2 * L * H)
      Lx k * δ + Lv k * δ + Lo k * (Sx false * δ + Sv false * δ) +
        Ly k * (Sx true * δ + Sv true * δ) < F k (stateView E (R.path ω))) :
    MeasurableSet {ω | ∀ k, 0 < F k (stateView E (groupPath E H ω))} ∧
      1 - min 1 (ε + ∑ c, rowPrice b (cap c)) ≤
        μ.real {ω | ∀ k, 0 < F k (stateView E (groupPath E H ω))} := by
  obtain ⟨good, _, hge, hmass, hbound⟩ :=
    complete_transfer E R floor τ hτ hd0 hb hL hΔ cap hc enclosure hm he budget close
  refine ⟨?_, ?_⟩
  · simpa only [Set.ofPred_forall] using
      (MeasurableSet.iInter fun k ↦ measurableSet_lt (measurable_const (a := (0 : ℝ)))
        (measurable k))
  have hδ : 0 ≤ 2 * (d0 + b + Δ) * Real.exp (2 * L * H) := by positivity
  exact margin_on_common_corridor _ _ good hmass hδ hδ
    (add_nonneg (mul_nonneg (hx false) hδ) (mul_nonneg (hv false) hδ))
    (add_nonneg (mul_nonneg (hx true) hδ) (mul_nonneg (hv true) hδ))
    (fun ω hω ↦ state_view_close E R hs hx hv (hge hω) hδ (hbound ω hω))
    F Lx Lv Lo Ly sensitivity (fun ω hω ↦ margin ω (hge hω))

end
end MindFormal.A630NativeMargins
