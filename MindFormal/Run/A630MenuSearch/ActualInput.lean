import MindFormal.Run.A630MenuSearch.ProductIto
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A630MenuSearch
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GroupsWorld ItoFiltration
open scoped NNReal BigOperators Topology
attribute [local instance] Classical.decEq
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := M) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (w : E.observed.EquationWindow hB H) (a : A) (i : Fin (M a))

def windowDrive (t : ℝ≥0) (ω : Ω) : ℝ :=
  (E.observed.member a).drive (windowInput E w a i t ω)
    (E.observed.rawMode (min (min t H) (w.time ω)) ω a i)
    (mindValue (A595Trade.windowState E w a t ω) i)
def windowResidue (t : ℝ≥0) (ω : Ω) : ℝ :=
  (E.observed.member a).residue (mindTrace (A595Trade.windowState E w a t ω) i)
def windowRaw (t : ℝ≥0) (ω : Ω) : ℝ :=
  rawRead (E.observed.member a).drift
    (E.observed.input (min (min t H) (w.time ω)) ω a)
    (E.observed.rawMode (min (min t H) (w.time ω)) ω a)
    (A595Trade.windowState E w a t ω) i

def productBound (R : ℝ≥0) : ℝ :=
  (native_product_ito E w a i R).choose
theorem productBound_spec (R : ℝ≥0) : ∀ c t ω,
    |stateFirst (predictionRead (n := n) (V := V) (Λ := Λ) a i)
      (productState E w a R t ω) c| ≤ productBound E w a i R :=
  (native_product_ito E w a i R).choose_spec.choose

def productMartingale (R : ℝ≥0) (ω : Ω) : ℝ :=
  finiteStochasticTerm hB H (predictionSmooth (n := n) (V := V) (Λ := Λ) a i)
    (stateLocalization_predictable (A595Trade.windowState_adapted E w a)
      (A595Trade.windowState_continuous E w a) R)
    (productBound_spec E w a i R) (productRow E w a R) ω

def productVariation (R : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, (StieltjesParts.localIntegral H
      (fun t ↦ productFV E w a R (.inr (.inl j)) t ω)
      (fun t ↦ mindRelation (productState E w a R t ω) i j)+
    StieltjesParts.localIntegral H (fun t ↦ productFV E w a R (.inl (i,j)) t ω)
      (fun t ↦ mindActivity (productState E w a R t ω) j))
def productBracket (R : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j, rowCovPath (productRow E w a R (.inl (i,j)))
    (productRow E w a R (.inr (.inl j))) H ω

/-- Artificial exits are removed on every finite continuous prefix.
The native drive includes its actual world/focus jumps; all local
martingale and cross-variation terms retain their original sources. -/
def ActualInputLaw : Prop :=
  ∀ᵐ ω ∂μ, ∀ᶠ R : ℕ in atTop,
    windowRaw E w a i H ω-windowRaw E w a i 0 ω =
      (windowDrive E w a i H ω-windowDrive E w a i 0 ω)+
      (windowResidue E w a i H ω-windowResidue E w a i 0 ω)+
      productVariation E w a i R ω+productMartingale E w a i R ω+
      productBracket E w a i R ω

theorem actual_input_product : ActualInputLaw E w a i := by
  have he (R : ℕ) := (native_product_ito E w a i R).choose_spec.choose_spec
  filter_upwards [ae_all_iff.mpr he] with ω hω
  filter_upwards [eventually_stateLocalization_eq
    (A595Trade.windowState_continuous E w a ω) H] with R hR
  have hh := hω R
  have hH := hR H le_rfl
  have h0 := hR 0 bot_le
  change productState E w a R H ω = _ at hH
  change productState E w a R 0 ω = _ at h0
  change predictionRead (n := n) (V := V) (Λ := Λ) a i (productState E w a R H ω)-
      predictionRead (n := n) (V := V) (Λ := Λ) a i (productState E w a R 0 ω) =
    productVariation E w a i R ω+productMartingale E w a i R ω+
      productBracket E w a i R ω at hh
  rw [hH,h0] at hh
  change windowDrive E w a i H ω+windowResidue E w a i H ω+
      predictionRead (n := n) (V := V) (Λ := Λ) a i (A595Trade.windowState E w a H ω)-
    (windowDrive E w a i 0 ω+windowResidue E w a i 0 ω+
      predictionRead (n := n) (V := V) (Λ := Λ) a i (A595Trade.windowState E w a 0 ω)) = _
  linarith only [hh]

omit [Countable J] in
theorem input_window_coverage : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ k : ℕ,
    T ≤ (E.equations.window k).time ω ∧ ∀ t ≤ T,
      A595Trade.windowState E (E.equations.window k) a t ω = E.observed.path a t ω := by
  filter_upwards [E.equations.coverage] with ω hω T
  obtain ⟨k,hk⟩ := hω T
  refine ⟨k,hk,fun t ht ↦ ?_⟩
  have htk := (ht.trans hk).trans ((E.equations.window k).time_le ω)
  simp only [A595Trade.windowState, min_eq_left htk, min_eq_left (ht.trans hk)]

end
end MindFormal.A630MenuSearch
