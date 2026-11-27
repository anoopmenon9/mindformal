import MindTag
import MindFormal.Run.A641Awareness.Enclosure
import MindFormal.Tools.A641Awareness.EnclosurePrice
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)

/-- AS1.10. P: the supplied complete finite native group, including all
clocks, pulses, actual output rivals and strict-past input returns. H: one
measurable complete enclosure, initial/target bounds and actual original-row
loading bounds through H. C: the all-time convolved numerical corridor and
every inner/outer aware-set inclusion, simultaneously across recipients,
with exactly one common enclosure charge and the printed exponential price.
The same finite battery gives the single-mind and compared-continuation
specializations. The references are constructed from their integrable
nonnegative target bounds; no successful native event or closeness is supplied. -/
@[clause "23.6" 31 32 33 34 39]
theorem result_23_6_enclosure_L645 {K : Type*} [Fintype K]
    (member : K → A) (content : (k : K) → Fin (N (member k)))
    (H : ℝ≥0) (hH : 0 < H) (ε σ : K → ℝ) (hε : ∀ k,0 < ε k)
    (lower upper : K → Ω → ℝ → ℝ) (startLo startHi : K → Ω → ℝ)
    (hlo : ∀ k,(E.normal.range (member k)).lower (.inr (.inl (content k)))=some 0)
    (hup : ∀ k,(E.normal.range (member k)).upper (.inr (.inl (content k)))=none)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) {Q₀ : ℝ}
    (hprob : 1-Q₀ ≤ μ.real enclosure)
    (hstart : ∀ ω ∈ enclosure,∀ k,0 ≤ startLo k ω ∧
      startLo k ω ≤ mindActivity (E.observed.path (member k) 0 ω) (content k) ∧
      mindActivity (E.observed.path (member k) 0 ω) (content k) ≤ startHi k ω)
    (hTi : ∀ ω ∈ enclosure,∀ k,
      IntervalIntegrable (lower k ω) volume 0 H ∧ IntervalIntegrable (upper k ω) volume 0 H)
    (hT : ∀ ω ∈ enclosure,∀ k (t : ℝ≥0),t ≤ H →
      0 ≤ lower k ω t ∧ lower k ω t ≤ GivenCompleteHistory.target E.observed (member k) t ω (content k) ∧
      GivenCompleteHistory.target E.observed (member k) t ω (content k) ≤ upper k ω t)
    (hrow : ∀ ω ∈ enclosure,∀ k (t : ℝ≥0),t ∈ Ioc 0 H →
      (∑' j,‖(E.observed.member (member k)).amplitude
        (E.observed.path (member k) t ω,E.observed.input t ω (member k),
          E.observed.rawMode t ω (member k)) (.inr (.inl (content k))) j‖ₑ^2) ≤ ENNReal.ofReal (σ k^2)) :
    ∃ good : Set Ω,MeasurableSet good ∧ good ⊆ enclosure ∧
      1-min 1 (Q₀+∑ k,2*Real.exp (-ε k^2/(8*activityVariance (σ k) (E.observed.member (member k)).activity.ν H))) ≤ μ.real good ∧
      ∀ ω ∈ good,∀ k (t : ℝ≥0),t ≤ H →
        expConv (E.observed.member (member k)).activity.ν (startLo k ω) (lower k ω) t-ε k ≤
          mindActivity (E.observed.path (member k) t ω) (content k) ∧
        mindActivity (E.observed.path (member k) t ω) (content k) ≤
          expConv (E.observed.member (member k)).activity.ν (startHi k ω) (upper k ω) t+ε k ∧
        ∀ bar : ℝ,
          (bar+ε k ≤ expConv (E.observed.member (member k)).activity.ν
            (startLo k ω) (lower k ω) t →
            bar ≤ mindActivity (E.observed.path (member k) t ω) (content k)) ∧
          (bar ≤ mindActivity (E.observed.path (member k) t ω) (content k) →
            bar-ε k ≤ expConv (E.observed.member (member k)).activity.ν
              (startHi k ω) (upper k ω) t) := by
  obtain ⟨good,hm',he',hp,hg⟩ := native_enclosure_raw E member content H ε σ hε
    lower upper startLo startHi hlo hup enclosure hm hprob hstart hTi hT hrow
  refine ⟨good,hm',he',?_,?_⟩
  · have hb := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦
      enclosure_price_le (ε := ε k) (E.observed.member (member k)).activity.ν_pos
        (show (0:ℝ) < H from hH) (σ:=σ k))
    have hb' : Q₀+(∑ k,rowPrice (ε k/2) (σ k^2*(H:ℝ))) ≤
        Q₀+∑ k,2*Real.exp (-ε k^2/(8*activityVariance (σ k)
          (E.observed.member (member k)).activity.ν H)) := by linarith only [hb]
    exact (sub_le_sub_left (min_le_min_left 1 hb') 1).trans hp
  · intro ω hω k t ht
    have hh := hg ω hω k t ht
    exact ⟨hh.1,hh.2,fun bar ↦ ⟨fun h ↦ by linarith [hh.1],fun h ↦ by linarith [hh.2]⟩⟩

/-- AS1.10's allowance direction orders its certified inner/outer sets.
It imposes no direction on the probability of the actual sign set. -/
@[clause "23.6" 49]
theorem result_23_6_49_L645 {I : Type*} (lo hi ε δ : I → ℝ) (bar : ℝ)
    (hεδ : ∀ i,ε i ≤ δ i) :
    {i | bar+δ i ≤ lo i} ⊆ {i | bar+ε i ≤ lo i} ∧
    {i | bar-ε i ≤ hi i} ⊆ {i | bar-δ i ≤ hi i} :=
  allowance_sets lo hi ε δ bar hεδ

end
end MindFormal.A641Awareness
