import MindFormal.Run.A595Finite.Event
import MindFormal.Equations.ComparisonLoad
import MindFormal.Tools.PiecewiseComparison
import MindFormal.Tools.JudgmentMargins.Calculus
set_option linter.style.header false

namespace MindFormal.A595Finite
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal Topology BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0}

/-- F1's independently computed cell loads. Each load is indexed by the
entire native content pool, including primary inputs, outputs and unreported
contents. Only the comparison is held within a cell. The complete state,
both writers, mode and causal inputs continue to move. -/
structure Read (P : Parameters E a H) where
  cells : ℕ
  cut : ℕ → ℝ
  ordered : Monotone cut
  first : cut 0 = 0
  last : cut cells = H
  (load error : ℕ → Fin (N a) → ℝ)
  load_nonneg : ∀ k i, 0 ≤ load k i
  (start startError : Fin (N a) → ℝ)
  initial : ∀ ω ∈ P.stream, ∀ i,
    |mindActivity (E.observed.path a 0 ω) i - start i| ≤ startError i
  cellInputs : ℕ → Set (Fin (N a) → ℝ)
  input : ∀ ω ∈ P.stream, ∀ k < cells, ∀ t ∈ Ioo (cut k) (cut (k + 1)),
    E.observed.input t.toNNReal ω a ∈ cellInputs k
  support : ∀ k < cells, ∀ s, InCorridorBox 0 P.X P.Xr P.W P.v s →
    ∀ u q : Fin (N a) → ℝ, 0 ≤ u → u ∈ P.inputs → u ∈ cellInputs k →
    (∀ i, q i ∈ ({0, 1} : Set ℝ)) → ∀ i,
      |assembledInputs (E.observed.member a).drift u q s i - load k i| ≤ error k i

namespace Read
variable {P : Parameters E a H} (C : Read P)

def reference (i : Fin (N a)) (t : ℝ) : ℝ :=
  piecewiseComparison (E.observed.member a).activity.ν (C.start i) C.cut
    (fun k ↦ normalizedTarget (E.observed.member a).activity.σ
      (E.observed.member a).activity.g (C.load k) i) C.cells t

/-- The literal J13 bill: discounted entering uncertainty, complete-pool
cell errors, and four own-innovation excursions. -/
def errorBound (i : Fin (N a)) (t : ℝ) : ℝ :=
  Real.exp (-(E.observed.member a).activity.ν * t) * C.startError i +
    (∑ k ∈ Finset.range C.cells,
      comparisonWeight (E.observed.member a).activity.ν t (C.cut k) (C.cut (k + 1)) *
        comparisonTargetError (E.observed.member a).activity.σ (C.load k) (C.error k) i) +
    4 * P.allowance (.inr (.inl i))

/-- The deterministic integration step uses the installed floor comparison.
Its path conditions are outputs of `Noise.event`, not premises of the final
template theorem. It keeps every time, including comparison partition endpoints. -/
theorem path_error {ω : Ω} (R : SharpRealization E a ω) (hω : ω ∈ P.stream)
    (hbox : ∀ t ≤ H, InCorridorBox 0 P.X P.Xr P.W P.v (E.observed.path a t ω))
    (hnoise : ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ P.allowance c)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    |mindActivity (E.observed.path a t.toNNReal ω) i - C.reference i t| ≤
      C.errorBound i t := by
  have hcell : ∀ k < C.cells, ∀ s ∈ Ioo (C.cut k) (C.cut (k + 1)),
      |R.path.target i s - normalizedTarget (E.observed.member a).activity.σ
        (E.observed.member a).activity.g (C.load k) i| ≤
      comparisonTargetError (E.observed.member a).activity.σ (C.load k) (C.error k) i := by
    intro k hk s hs
    have hsH : s ∈ Icc 0 (H : ℝ) :=
      ⟨(C.first ▸ C.ordered (Nat.zero_le k)).trans hs.1.le,
        hs.2.le.trans (C.last ▸ C.ordered (Nat.succ_le_of_lt hk))⟩
    have hsH' := Real.toNNReal_le_iff_le_coe.mpr hsH.2
    have hb := C.support k hk _ (hbox _ hsH') _ _
      (E.observed.input_nonnegative s.toNNReal ω a) (P.input ω hω _ hsH')
      (C.input ω hω k hk s hs) (E.observed.rawMode_binary s.toNNReal ω a)
    have he := comparison_target_bound (E.observed.member a).activity.σ_pos
      (g := (E.observed.member a).activity.g) _ (C.load k) (C.error k)
      (fun _ ↦ (E.observed.member a).drift.transform.nonneg _) (C.load_nonneg k) hb i
    rw [SharpPath.target, R.data, R.input, R.mode, R.state]
    exact he
  have hconv := piecewiseComparison_error (E.observed.member a).activity.ν_pos ht C.cut
    C.cells C.ordered C.first C.last
    (fun k ↦ normalizedTarget (E.observed.member a).activity.σ
      (E.observed.member a).activity.g (C.load k) i)
    (fun k ↦ comparisonTargetError (E.observed.member a).activity.σ (C.load k) (C.error k) i)
    (R.path.target_integrable i H.coe_nonneg)
    (show |mindActivity (R.path.state 0) i - C.start i| ≤ C.startError i by
      simpa only [R.state, Real.toNNReal_zero] using C.initial ω hω i) hcell
  have hx := R.path.activity_near_targetConv i (fun s hs ↦
    hnoise (.inr (.inl i)) s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) t ht
  have hν : R.path.data.activity.ν = (E.observed.member a).activity.ν := by rw [R.data]; rfl
  change |expConv (E.observed.member a).activity.ν
    (mindActivity (R.path.state 0) i) (R.path.target i) t - C.reference i t| ≤ _ at hconv
  rw [← hν] at hconv
  change |R.path.targetConv i t - C.reference i t| ≤ _ at hconv
  simp only [hν] at hconv
  rw [R.state] at hx
  have htri := abs_sub_le (mindActivity (E.observed.path a t.toNNReal ω) i)
    (R.path.targetConv i t) (C.reference i t)
  unfold errorBound
  linarith [P.allowance_nonneg (.inr (.inl i))]

/-- Derived simultaneous enclosure; never an input to the event constructor. -/
structure Certified (ω : Ω) : Prop where
  stream : ω ∈ P.stream
  exit : (H : WithTop ℝ≥0) < P.stop ω
  box : ∀ t ≤ H, InCorridorBox 0 P.X P.Xr P.W P.v (E.observed.path a t ω)
  activity : ∀ t ∈ Icc 0 (H : ℝ), ∀ i,
    |mindActivity (E.observed.path a t.toNNReal ω) i - C.reference i t| ≤ C.errorBound i t

theorem certified_event [Finite J] (Q : Noise P) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - Q.failure ≤ μ.real good ∧
      ∀ ω ∈ good, C.Certified ω := by
  obtain ⟨good, hm, hs, hp, he⟩ := Q.event
  refine ⟨good, hm, hp, ?_⟩
  intro ω hω
  obtain ⟨R, hx, hb, hn⟩ := he ω hω
  exact ⟨hs hω, hx, hb, fun _ ht i ↦ C.path_error R (hs hω) hb hn ht i⟩

theorem Certified.likelihood {ω : Ω} (h : C.Certified ω) (χ : ℝ) (hχ : 0 < χ)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    |GivenCompleteHistory.likelihood E.observed a χ t.toNNReal ω i -
      C.reference i t / χ| ≤ C.errorBound i t / χ := by
  change |mindActivity (E.observed.path a t.toNNReal ω) i / χ - C.reference i t / χ| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hχ]
  exact div_le_div_of_nonneg_right (h.activity t ht i) hχ.le

/-- One source-specific parameter/noise/read contract produces the entire
native enclosure and every calibrated read on the same measurable event.
No likelihood enclosure, probability event or desired response is supplied. -/
theorem event [Finite J] (Q : Noise P) (χ : ℝ) (hχ : 0 < χ) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ P.stream ∧
      1 - Q.failure ≤ μ.real good ∧ ∀ ω ∈ good,
        (H : WithTop ℝ≥0) < P.stop ω ∧
        (∀ t ≤ H, InCorridorBox 0 P.X P.Xr P.W P.v (E.observed.path a t ω)) ∧
        ∀ t ∈ Icc 0 (H : ℝ), ∀ i,
          |GivenCompleteHistory.likelihood E.observed a χ t.toNNReal ω i -
            C.reference i t / χ| ≤ C.errorBound i t / χ := by
  obtain ⟨good, hm, hp, he⟩ := C.certified_event Q
  refine ⟨good, hm, fun _ hω ↦ (he _ hω).stream, hp, ?_⟩
  intro ω hω
  exact ⟨(he ω hω).exit, (he ω hω).box,
    fun _ ht i ↦ (he ω hω).likelihood C χ hχ ht i⟩

end Read
end
end MindFormal.A595Finite
