import MindFormal.Run.RedundantPrice.ValueRead
import MindFormal.Run.RedundantPrice.NativeComparison

set_option linter.style.header false
set_option linter.style.whitespace false

/-! General transfer uses the admitted original aggregate driver, not a finite
list of sources. All coefficient/target comparisons are on arbitrary box states;
only the paid primitive innovation event is supplied probabilistically. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

variable {R : PhysicalGlobalData N n T Λ} {H : ℝ} {B : AggregateBox R H}

def scoreError (C : AggregateComparison R H B) (w : Fin n → T → ℝ) (Ev0 : ℝ) : ℝ :=
  C.activityError+Ev0+valueWeight w*(B.Kv*H+B.dv)

def referenceScore (C : AggregateComparison R H B) (V : Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ := C.reference i t+V i

/-- Whole first-eligible windows: the primitive box pays every score error,
including all earlier releases and all qualified competitors. -/
theorem certified_window (C : AggregateComparison R H B) (hn : B.Innovations)
    (w : Fin n → T → ℝ) (V : Fin N → ℝ) (Ev0 : ℝ)
    (initial : ∀ i,|valueRead w (R.state 0) i-V i| ≤ Ev0)
    (read : ∀ t ∈ Icc (0:ℝ) H,∀ i,R.reads.scores false (R.realPath t) i=
      mindActivity (R.state t) i+valueRead w (R.state t) i)
    (k : ℕ) (winner : Fin N) (L U : ℝ) (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H)
    (release0 : 0 ≤ (R.native H false).release k)
    (release : (R.native H false).release k ≤ U) (out : R.reads.outputs winner=true)
    (before : ∀ t,(R.native H false).release k ≤ t → t < L → ∀ j,
      R.reads.outputs j=true → referenceScore C V t j+scoreError C w Ev0 < R.reads.actionBar)
    (qualifies : R.reads.actionBar ≤ referenceScore C V U winner-scoreError C w Ev0)
    (rivals : ∀ t ∈ Icc L U,∀ j,j ≠ winner → R.reads.outputs j=true →
      referenceScore C V t j+scoreError C w Ev0 <
        referenceScore C V t winner-scoreError C w Ev0) :
    ∃ t ∈ Icc L U,record R H k=some (t,winner) := by
  apply native_window R H k (referenceScore C V) (fun _ _ ↦ scoreError C w Ev0)
    winner L U ?_ release hU out before ?_ qualifies rivals hLU
  · intro t ht i
    exact affine_score_error_at C hn w V Ev0 initial read t
      ⟨hL.trans ht.1,ht.2.trans hU⟩ i
  · intro t hrt htL j
    exact affine_score_error_at C hn w V Ev0 initial read t
      ⟨release0.trans hrt,(htL.le.trans hLU).trans hU⟩ j

/-- Random-reference thin-strip enclosure. Its only stochastic premise is the
measurable original-innovation event and its one failure bill. Qualified reference
margins, primitive coefficients, initial residuals and the actual release certify
all successful-state and native-event conclusions rather than assuming them. -/
theorem certified_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → PhysicalGlobalData N n T Λ) (H : ℝ)
    (B : ∀ ω,AggregateBox (R ω) H) (C : ∀ ω,AggregateComparison (R ω) H (B ω))
    (w : Ω → Fin n → T → ℝ) (V : Ω → Fin N → ℝ) (Ev0 : Ω → ℝ)
    (k : ℕ) (a d : Fin N) (r : Ω → ℝ) (good : Set Ω) (failure : ℝ)
    (hgood : MeasurableSet good) (mass : 1-failure ≤ μ.real good)
    (noise : ∀ ω ∈ good,(B ω).Innovations)
    (initial : ∀ ω ∈ good,∀ i,|valueRead (w ω) ((R ω).state 0) i-V ω i| ≤ Ev0 ω)
    (read : ∀ ω ∈ good,∀ t ∈ Icc (0:ℝ) H,∀ i,
      (R ω).reads.scores false ((R ω).realPath t) i=
        mindActivity ((R ω).state t) i+valueRead (w ω) ((R ω).state t) i)
    (release : ∀ ω ∈ good,((R ω).native H false).release k=r ω ∧ r ω ∈ Icc (0:ℝ) H)
    (outputs : ∀ ω ∈ good,(R ω).reads.outputs a=true ∧ (R ω).reads.outputs d=true)
    (qualifies : ∀ ω ∈ good,(R ω).reads.actionBar ≤
      max (referenceScore (C ω) (V ω) (r ω) a-scoreError (C ω) (w ω) (Ev0 ω))
        (referenceScore (C ω) (V ω) (r ω) d-scoreError (C ω) (w ω) (Ev0 ω)))
    (rivals : ∀ ω ∈ good,∀ j,j ≠ a → j ≠ d → (R ω).reads.outputs j=true →
      referenceScore (C ω) (V ω) (r ω) j+scoreError (C ω) (w ω) (Ev0 ω) <
        max (referenceScore (C ω) (V ω) (r ω) a-scoreError (C ω) (w ω) (Ev0 ω))
          (referenceScore (C ω) (V ω) (r ω) d-scoreError (C ω) (w ω) (Ev0 ω)))
    (hD : Measurable (fun ω ↦ referenceScore (C ω) (V ω) (r ω) a-
      referenceScore (C ω) (V ω) (r ω) d))
    (hED : Measurable (fun ω ↦ 2*scoreError (C ω) (w ω) (Ev0 ω)))
    (hact : MeasurableSet {ω | record (R ω) H k=some (r ω,a)}) :
    max 0 (μ.real {ω | 2*scoreError (C ω) (w ω) (Ev0 ω) <
      referenceScore (C ω) (V ω) (r ω) a-referenceScore (C ω) (V ω) (r ω) d}-failure) ≤
        μ.real {ω | record (R ω) H k=some (r ω,a)} ∧
    μ.real {ω | record (R ω) H k=some (r ω,a)} ≤
      min 1 (μ.real {ω | -(2*scoreError (C ω) (w ω) (Ev0 ω)) ≤
        referenceScore (C ω) (V ω) (r ω) a-referenceScore (C ω) (V ω) (r ω) d}+failure) := by
  have he (ω : Ω) (hω : ω ∈ good) (i : Fin N) :
      |(R ω).reads.scores false ((R ω).realPath (r ω)) i-
        referenceScore (C ω) (V ω) (r ω) i| ≤ scoreError (C ω) (w ω) (Ev0 ω) :=
    affine_score_error_at (C ω) (noise ω hω) (w ω) (V ω) (Ev0 ω)
      (initial ω hω) (read ω hω) (r ω) (release ω hω).2 i
  have hmax (ω : Ω) (hω : ω ∈ good) :
      max (referenceScore (C ω) (V ω) (r ω) a-scoreError (C ω) (w ω) (Ev0 ω))
        (referenceScore (C ω) (V ω) (r ω) d-scoreError (C ω) (w ω) (Ev0 ω)) ≤
      max ((R ω).reads.scores false ((R ω).realPath (r ω)) a)
        ((R ω).reads.scores false ((R ω).realPath (r ω)) d) :=
    max_le_max (by linarith [(abs_le.mp (he ω hω a)).1])
      (by linarith [(abs_le.mp (he ω hω d)).1])
  apply probability_enclosure μ R H k r a d _ _ good failure hgood mass hD hED hact
    (fun ω hω ↦ ⟨(release ω hω).1,(release ω hω).2.2⟩) outputs ?_ ?_ ?_
  · intro ω hω
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp (he ω hω a)).1,(abs_le.mp (he ω hω a)).2,
      (abs_le.mp (he ω hω d)).1,(abs_le.mp (he ω hω d)).2]
  · intro ω hω
    exact (qualifies ω hω).trans (hmax ω hω)
  · intro ω hω j hja hjd hj
    have hr := rivals ω hω j hja hjd hj
    exact lt_of_lt_of_le (by linarith [(abs_le.mp (he ω hω j)).2]) (hmax ω hω)

end
end MindFormal.RedundantPrice
