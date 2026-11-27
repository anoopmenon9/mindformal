import MindFormal.Equations.A897NativeProbability.ValueSteering
import MindFormal.Run.A897NativeProbability.ValueSupport
import MindFormal.Run.GroupsWorld.CompleteNative
import MindFormal.Tools.A773ChangeOfMeasure.Stopped
set_option linter.style.header false

/-! The III inverse control evaluated on the actual feedback run is
progressive and bounded after localization. The installed Girsanov theorem
then gives an equivalent measure and the corrected VALUE Brownian law.
This module does not assert identification of the controlled native equation
or a prescribed output word. Those require the source loading decomposition
and the native robust-event induction. -/

namespace MindFormal.A897NativeProbability
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld
open DeterministicBrownianShift.Joint
open MathFin.ItoIntegralL2 (timeMeasure)
open scoped Matrix NNReal
attribute [local instance] Classical.propDecidable

variable {Ω A K J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Fintype J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

def nativeValueControl (R : ObservedContinuation μ ℱ A N n V Λ K) (a : A)
    (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ) (k : ℝ≥0)
    (velocity : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ)
    (t : ℝ≥0) (ω : Ω) : J → ℝ :=
  boundedValueControl (R.member a).drift σv k (velocity t ω)
    (R.input t ω a) (R.rawMode t ω a) (R.path a t ω)

/-- This reads the actual input and installed native focus mode. The
input may depend on past output actions, so causal feedback stays live. -/
theorem nativeValueControl_progressive (R : ObservedContinuation μ ℱ A N n V Λ K)
    (a : A) (hd : PhysicalCoefficientRegularity (R.member a).drift)
    (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ) (k : ℝ≥0)
    {velocity : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ}
    (hv : Progressive ℱ velocity) : Progressive ℱ (nativeValueControl R a σv k velocity) := by
  have hu := progressive_group_apply R.input_progressive a
  have hq := progressive_group_apply R.rawMode_progressive a
  have hs := (R.adapted a).isStronglyProgressive_of_continuous (R.continuous a)
  intro T
  exact (boundedValueControl_continuous (R.member a).drift hd σv k).comp_stronglyMeasurable
    ((hv T).prodMk ((hu T).prodMk ((hq T).prodMk (hs T))))

theorem nativeValueControl_bound (R : ObservedContinuation μ ℱ A N n V Λ K)
    (a : A) (hd : PhysicalCoefficientRegularity (R.member a).drift)
    (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ) (k : ℝ≥0)
    (velocity : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ) :
    ∃ U : ℝ≥0, ∀ t ω, ‖nativeValueControl R a σv k velocity t ω‖ ≤ U := by
  obtain ⟨U, hU⟩ := boundedValueControl_bound (R.member a).drift hd σv k
  exact ⟨U, fun t ω ↦ hU _ _ _ _⟩

/-- The actual physical III velocity is the requested one wherever the
state, input and target derivative have not left their finite control box.
The native focus mode is already bounded by its binary clock rule. -/
theorem nativeValueControl_cancels (R : ObservedContinuation μ ℱ A N n V Λ K) (a : A)
    (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ)
    (hσv : (σv * σv.transpose).PosDef) (k : ℝ≥0) (hk : 1 ≤ k)
    (velocity : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ) :
    ∀ᵐ ω ∂μ, ∀ t, ‖velocity t ω‖ ≤ k → ‖R.input t ω a‖ ≤ k →
      ‖R.path a t ω‖ ≤ k →
      valueDrift (R.member a).drift (R.input t ω a) (R.rawMode t ω a) (R.path a t ω) +
        σv *ᵥ nativeValueControl R a σv k velocity t ω = velocity t ω := by
  filter_upwards [R.physical] with ω hω t hv hu hs
  have hq := binary_mode_norm (R.rawMode_binary t ω a)
  exact boundedValueControl_cancels (R.member a).drift σv hσv k _ _ _ _
    hv hu (hq.trans (by exact_mod_cast hk)) hs (R.input_nonnegative t ω a)
    (R.rawMode_binary t ω a) ((hω a t).2)

def stoppedValueControl (R : ObservedContinuation μ ℱ A N n V Λ K) (a : A)
    (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ) (k : ℝ≥0)
    (velocity : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : J → ℝ :=
  if (t : WithTop ℝ≥0) ≤ τ ω then nativeValueControl R a σv k velocity t ω else 0

variable [IsProbabilityMeasure μ] {Bv : J → ℝ≥0 → Ω → ℝ}

/-- An actual finite stopped value control, without a desired support
event as premise. Equivalence and the joint corrected Wiener law are
conclusions of the already installed bounded change of measure. -/
theorem stopped_native_value_change (R : ObservedContinuation μ ℱ A N n V Λ K)
    (a : A) (hd : PhysicalCoefficientRegularity (R.member a).drift)
    (hBv : BrownianFiltration μ ℱ Bv)
    (σv : Matrix (ValueIndex (Fin (N a)) (n a) (V a)) J ℝ) (k H : ℝ≥0)
    {velocity : ℝ≥0 → Ω → ValueIndex (Fin (N a)) (n a) (V a) → ℝ}
    (hv : Progressive ℱ velocity) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ (Q ≪ μ ∧ μ ≪ Q) ∧
      ∃ W : Ω → J → C(Icc (0 : ℝ≥0) H, ℝ),
        Measurable W ∧ IdentDistrib W (sourcePaths hBv H) Q μ ∧
        (∀ᵐ ω ∂μ, ∀ j t, W ω j t = Bv j t ω -
          ∫ s in Ioc 0 (t : ℝ≥0), stoppedValueControl R a σv k velocity τ s ω j
            ∂timeMeasure) := by
  obtain ⟨U, hU⟩ := nativeValueControl_bound R a hd σv k velocity
  have hp := A773ChangeOfMeasure.progressive_stopped hτ
    (nativeValueControl_progressive R a hd σv k hv)
  have hb : ∀ t ω, ‖stoppedValueControl R a σv k velocity τ t ω‖ ≤ U := by
    intro t ω
    unfold stoppedValueControl
    split_ifs
    · exact hU t ω
    · simp
  obtain ⟨Q, hQ, he, W, hm, hl, hi, _⟩ :=
    A695LearningValue.progressive_change_price hBv hp U hb H univ MeasurableSet.univ
      (fun _ h ↦ False.elim (h (mem_univ _)))
  exact ⟨Q, hQ, he, W, hm, hl, hi⟩

end
end MindFormal.A897NativeProbability
