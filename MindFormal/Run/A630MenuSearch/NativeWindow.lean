import MindFormal.Run.A630MenuSearch.NativeRead
import MindFormal.Run.A595Trade.CompleteIto
import MindFormal.Tools.GroupsWorld.StoppedReads
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld ItoFiltration
open scoped NNReal
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A) (i : Fin (M a))

def windowInput (t : ℝ≥0) (ω : Ω) : ℝ :=
  E.observed.input (min (min t H) (w.time ω)) ω a i

omit [Countable J] in
theorem windowInput_adapted : StronglyAdapted ℱ (windowInput E w a i) := by
  intro t
  have hs : IsStoppingTime ℱ (fun ω ↦
      ((min (min t H) (w.time ω) : ℝ≥0) : WithTop ℝ≥0)) := by
    simpa only [WithTop.coe_min] using
      (isStoppingTime_const ℱ (min t H)).min w.stopping
  have hu := (measurable_progressive_sample E.observed.input_progressive hs).mono
    (hs.measurableSpace_le_of_le_const (fun ω ↦
      WithTop.coe_le_coe.mpr
        ((min_le_left _ _).trans (min_le_left _ _)))) le_rfl
  exact (continuous_apply i).comp_stronglyMeasurable
    ((continuous_apply a).comp_stronglyMeasurable hu.stronglyMeasurable)

def worldPatch := continuousPatch (windowInput E w a i)

def augmentedState (t : ℝ≥0) (ω : Ω) : AugCoord (M a) (n a) (V a) (Λ a) → ℝ :=
  fun c ↦ match c with
    | none => worldPatch E w a i t ω
    | some c => A595Trade.windowState E w a t ω c

def augmentedFV : AugCoord (M a) (n a) (V a) (Λ a) → ℝ≥0 → Ω → ℝ
  | none => fun t ω ↦ worldPatch E w a i t ω-worldPatch E w a i 0 ω
  | some c => A595Trade.windowFV E w a c

def augmentedStart (ω : Ω) : AugCoord (M a) (n a) (V a) (Λ a) → ℝ :=
  fun c ↦ match c with
    | none => worldPatch E w a i 0 ω
    | some c => E.observed.path a 0 ω c

def augmentedRows : AugCoord (M a) (n a) (V a) (Λ a) → OriginalRow ℱ μ H J
  | none => 0
  | some c => w.rows a c

omit [Countable J] in
theorem augmentedState_adapted
    (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S)
    (hU : ∀ᵐ ω ∂μ, Continuous (fun t ↦ windowInput E w a i t ω)) :
    StronglyAdapted ℱ (augmentedState E w a i) := by
  intro t
  have hc : Continuous (fun p : ℝ ×
      (CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a) → ℝ) ↦
      fun c : AugCoord (M a) (n a) (V a) (Λ a) ↦
        (match c with | none => p.1 | some c => p.2 c : ℝ)) := by
    apply continuous_pi
    intro c
    cases c with
    | none => exact continuous_fst
    | some c => exact (continuous_apply c).comp continuous_snd
  exact hc.comp_stronglyMeasurable
    ((continuousPatch_adapted hnull (windowInput_adapted E w a i) hU t).prodMk
      (A595Trade.windowState_adapted E w a t))

omit [Countable J] in
theorem augmentedState_continuous
    (ω : Ω) :
    Continuous (fun t ↦ augmentedState E w a i t ω) := by
  apply continuous_pi
  intro c
  cases c with
  | none => exact continuousPatch_continuous _ ω
  | some c => exact (continuous_apply c).comp (A595Trade.windowState_continuous E w a ω)

omit [Countable J] in
theorem augmentedStart_measurable
    (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S)
    (hU : ∀ᵐ ω ∂μ, Continuous (fun t ↦ windowInput E w a i t ω)) :
    Measurable (augmentedStart E w a i) := by
  apply Measurable.of_eval
  intro c
  cases c with
  | none => exact ((continuousPatch_adapted hnull (windowInput_adapted E w a i) hU 0).mono
      (ℱ.le 0)).measurable
  | some c =>
    exact (measurable_pi_apply c).comp
      (((E.observed.adapted a 0).mono (ℱ.le 0)).measurable)

omit [Countable J] in
theorem augmentedFV_adapted
    (hnull : ∀ S : Set Ω, μ S = 0 → MeasurableSet[ℱ 0] S)
    (hU : ∀ᵐ ω ∂μ, Continuous (fun t ↦ windowInput E w a i t ω))
    (c : AugCoord (M a) (n a) (V a) (Λ a)) : StronglyAdapted ℱ (augmentedFV E w a i c) := by
  cases c with
  | none =>
    intro t
    exact (continuousPatch_adapted hnull (windowInput_adapted E w a i) hU t).sub
      ((continuousPatch_adapted hnull (windowInput_adapted E w a i) hU 0).mono (ℱ.mono bot_le))
  | some c => exact A595Trade.windowFV_adapted E w hnull a c

omit [Countable J] in
theorem augmentedFV_continuous
    (c : AugCoord (M a) (n a) (V a) (Λ a)) (ω : Ω) :
    Continuous (fun t ↦ augmentedFV E w a i c t ω) := by
  cases c with
  | none => exact (continuousPatch_continuous _ ω).sub continuous_const
  | some c => exact A595Trade.windowFV_continuous E w a c ω

omit [Countable J] in
theorem augmentedFV_variation
    (hc : ∀ᵐ ω ∂μ, Continuous (fun t ↦ windowInput E w a i t ω))
    (hU : ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ windowInput E w a i t ω) (Icc 0 H))
    (c : AugCoord (M a) (n a) (V a) (Λ a)) :
    ∀ᵐ ω ∂μ, BoundedVariationOn (fun t ↦ augmentedFV E w a i c t ω) (Icc 0 H) := by
  cases c with
  | none =>
    filter_upwards [hU, continuousPatch_ae hc] with ω hω he
    simpa only [augmentedFV, worldPatch, he, sub_eq_add_neg] using
      boundedVariationOn_add_real hω
        (boundedVariationOn_const_real (-windowInput E w a i 0 ω) (Icc 0 H))
  | some c => exact A595Trade.windowFV_variation E w a c

omit [Countable J] in
theorem augmented_decomposition :
    ∀ᵐ ω ∂μ, ∀ t c, augmentedState E w a i t ω c = augmentedStart E w a i ω c+
      augmentedFV E w a i c t ω+rowCont hB H (augmentedRows E w a c) t ω := by
  filter_upwards [A595Trade.window_decomposition E w a, rowCont_loading_zero hB H]
    with ω he hz t c
  cases c with
  | none =>
    dsimp only [augmentedState, augmentedStart, augmentedFV, augmentedRows]
    rw [hz t]
    ring
  | some c => exact he t c

omit [Countable J] in
/-- A continuous finite-variation world branch needs no completed
filtration: its actual process is already adapted. -/
theorem augmentedState_adapted_regular
    (hU : ∀ ω, Continuous (fun t ↦ windowInput E w a i t ω)) :
    StronglyAdapted ℱ (augmentedState E w a i) := by
  intro t
  let F := fun p : ℝ ×
      (CoordinateIndex (Fin (M a)) (n a) (V a) (Λ a) → ℝ) ↦
    fun c : AugCoord (M a) (n a) (V a) (Λ a) ↦
      (match c with | none => p.1 | some c => p.2 c : ℝ)
  have hF : Continuous F := by
    apply continuous_pi
    intro c
    cases c with
    | none => exact continuous_fst
    | some c => exact (continuous_apply c).comp continuous_snd
  have he : augmentedState E w a i t =
      fun ω ↦ F (windowInput E w a i t ω,A595Trade.windowState E w a t ω) := by
    funext ω c
    cases c with
    | none => exact ite_eq_left (hU ω)
    | some c => rfl
  rw [he]
  exact hF.comp_stronglyMeasurable
    ((windowInput_adapted E w a i t).prodMk (A595Trade.windowState_adapted E w a t))

omit [Countable J] in
theorem augmentedStart_measurable_regular
    (hU : ∀ ω, Continuous (fun t ↦ windowInput E w a i t ω)) :
    Measurable (augmentedStart E w a i) := by
  have he : augmentedStart E w a i = augmentedState E w a i 0 := by
    funext ω c
    cases c with
    | none => rfl
    | some c => simp [augmentedStart,augmentedState,A595Trade.windowState]
  rw [he]
  exact ((augmentedState_adapted_regular E w a i hU 0).mono (ℱ.le 0)).measurable

end
end MindFormal.A630MenuSearch
