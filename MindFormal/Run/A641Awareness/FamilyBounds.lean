import MindFormal.Run.A641Awareness.MultiEnclosure

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableScopeRepair
open scoped NNReal ENNReal BigOperators

variable {Ω A J K : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J] [Fintype K]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- Primitive conditional bounds for a finite family of complete native
histories. No numerical activity enclosure, acquired event or winner is
included: these fields bound actual targets and original loadings. -/
structure ActivityFamilyBounds
    (E : K → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (member : K → A) (content : (k : K) → Fin (N (member k))) (H : ℝ≥0) where
  allowance : K → ℝ
  loading : K → ℝ
  positive : ∀ k,0 < allowance k
  lower : K → Ω → ℝ → ℝ
  upper : K → Ω → ℝ → ℝ
  startLo : K → Ω → ℝ
  startHi : K → Ω → ℝ
  floor : ∀ k,((E k).normal.range (member k)).lower (.inr (.inl (content k)))=some 0
  uncapped : ∀ k,((E k).normal.range (member k)).upper (.inr (.inl (content k)))=none
  enclosure : Set Ω
  measurable : MeasurableSet enclosure
  failure : ℝ
  mass : 1-failure ≤ μ.real enclosure
  initial : ∀ ω ∈ enclosure,∀ k,0 ≤ startLo k ω ∧
    startLo k ω ≤ mindActivity ((E k).observed.path (member k) 0 ω) (content k) ∧
    mindActivity ((E k).observed.path (member k) 0 ω) (content k) ≤ startHi k ω
  integrable : ∀ ω ∈ enclosure,∀ k,
    IntervalIntegrable (lower k ω) volume 0 H ∧ IntervalIntegrable (upper k ω) volume 0 H
  target : ∀ ω ∈ enclosure,∀ k (t : ℝ≥0),t ≤ H →
    0 ≤ lower k ω t ∧ lower k ω t ≤ GivenCompleteHistory.target (E k).observed (member k) t ω (content k) ∧
    GivenCompleteHistory.target (E k).observed (member k) t ω (content k) ≤ upper k ω t
  original_loading : ∀ ω ∈ enclosure,∀ k (t : ℝ≥0),t ∈ Ioc 0 H →
    (∑' j,‖((E k).observed.member (member k)).amplitude
      ((E k).observed.path (member k) t ω,(E k).observed.input t ω (member k),
        (E k).observed.rawMode t ω (member k)) (.inr (.inl (content k))) j‖ₑ^2) ≤
      ENNReal.ofReal (loading k^2)

namespace ActivityFamilyBounds
variable {E : K → CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB}
  {member : K → A} {content : (k : K) → Fin (N (member k))} {H : ℝ≥0}
  (D : ActivityFamilyBounds E member content H)

def price : ℝ := min 1 (D.failure+∑ k,rowPrice (D.allowance k/2) (D.loading k^2*(H:ℝ)))
def lo (ω : Ω) (t : ℝ≥0) (k : K) : ℝ :=
  expConv ((E k).observed.member (member k)).activity.ν (D.startLo k ω) (D.lower k ω) t-D.allowance k
def hi (ω : Ω) (t : ℝ≥0) (k : K) : ℝ :=
  expConv ((E k).observed.member (member k)).activity.ν (D.startHi k ω) (D.upper k ω) t+D.allowance k

theorem certificate : ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ D.enclosure ∧
    1-D.price ≤ μ.real good ∧ ∀ ω ∈ good,∀ k (t : ℝ≥0),t ≤ H →
      D.lo ω t k ≤ mindActivity ((E k).observed.path (member k) t ω) (content k) ∧
      mindActivity ((E k).observed.path (member k) t ω) (content k) ≤ D.hi ω t k :=
  native_family_enclosure_raw E member content H D.allowance D.loading D.positive
    D.lower D.upper D.startLo D.startHi D.floor D.uncapped D.enclosure D.measurable D.mass
    D.initial D.integrable D.target D.original_loading

end ActivityFamilyBounds
end
end MindFormal.A641Awareness
