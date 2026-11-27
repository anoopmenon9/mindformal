import MindFormal.Run.A695GamesRoles.Transfer
import MindFormal.Run.A630GameLearning.NativeCredit
import MindFormal.Tools.A630EncounterLaws.MarkLimit

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A674GeneralNoise
open Filter Topology Page
open scoped NNReal

variable {Ω A J X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype A] [Finite J] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : X → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  {H : ℝ≥0} (D : ∀ x, FiniteComparison (E x) H)
  (a : A) (port : Fin (N a)) (slot : ∀ x, Fin ((D x).count a false))

/-- Conditional continuations are the declared actual native continuations
of the complete node starts. This is their computed pass event, including
every earlier focus/action slot in the certificate. -/
def nativePassProbability (x : X) : ℝ :=
  μ.real {ω | actualLabels (E x) H (D x).count ω a false (slot x)=Sum.inl port}

omit [MeasurableSpace X] [Finite J] in
theorem native_pass_bounds (x : X) : nativePassProbability E D a port slot x ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

omit [MeasurableSpace X] in
theorem native_pass_of_race (floor : ∀ x, FloorOnly (E x)) (x : X)
    (passLabel : ∀ ω (hω : ω ∈ (D x).enclosure),
      ((D x).races ω hω a false).label (slot x).val=port) :
    1-(D x).error ≤ nativePassProbability E D a port slot x := by
  obtain ⟨good, _, hs, hp, same, _⟩ := (D x).history (floor x)
  apply hp.trans
  apply measureReal_mono (μ := μ) (h₂ := measure_ne_top μ _)
  intro ω hω
  change actualLabels (E x) H (D x).count ω a false (slot x)=Sum.inl port
  rw [same ω hω, (D x).label_read ω (hs hω) a false (slot x),
    passLabel ω (hs hω)]

theorem native_passing (floor : ∀ x, FloorOnly (E x))
    (π : Measure X) [IsProbabilityMeasure π] (S : Set X) (hS : MeasurableSet S)
    (hq : Measurable (nativePassProbability E D a port slot))
    {ε : ℝ}
    (budget : ∀ x ∈ S, (D x).error ≤ ε)
    (passLabel : ∀ x ∈ S, ∀ ω (hω : ω ∈ (D x).enclosure),
      ((D x).races ω hω a false).label (slot x).val=port) :
    π.real S*(1-ε) ≤ ∫ x, nativePassProbability E D a port slot x ∂π := by
  have hi : Integrable (nativePassProbability E D a port slot) π :=
    A640Standards.KernelError.bounded_integrable π _ hq
      (fun x ↦ (native_pass_bounds E D a port slot x).1)
      (fun x ↦ (native_pass_bounds E D a port slot x).2)
  have hind : Integrable (S.indicator (fun _ ↦ (1-ε))) π := (integrable_const _).indicator hS
  have hlow : ∀ x, S.indicator (fun _ ↦ (1-ε)) x ≤ nativePassProbability E D a port slot x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [indicator_of_mem hx]
      exact (sub_le_sub_left (budget x hx) 1).trans
        (native_pass_of_race E D a port slot floor x (passLabel x hx))
    · simpa only [indicator_of_notMem hx] using (native_pass_bounds E D a port slot x).1
  have h := integral_mono hind hi hlow
  rw [integral_indicator_const _ hS, smul_eq_mul] at h
  exact h

/-- The invariant law is supplied AND approached. The same actual full
encounter laws determine node selection; no cooperative invariant law is
chosen independently of them. Each start uses its complete native race. -/
theorem stationary_passing (floor : ∀ x, FloorOnly (E x))
    (laws : ℕ → Measure X) [∀ j, IsProbabilityMeasure (laws j)]
    (π : Measure X) [IsProbabilityMeasure π]
    (K : Kernel X X) [IsMarkovKernel K] (invariant : K ∘ₘ π=π)
    (approach : Tendsto (fun j ↦ totalVariation (laws j) π) atTop (𝓝 0))
    (node S : Set X) (hn : MeasurableSet node) (hS : MeasurableSet S)
    (visit : 0 < π.real node) (hq : Measurable (nativePassProbability E D a port slot))
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (budget : ∀ x ∈ S, (D x).error ≤ ε)
    (passLabel : ∀ x ∈ S, ∀ ω (hω : ω ∈ (D x).enclosure),
      ((D x).races ω hω a false).label (slot x).val=port)
    (strict : 1/2 < (cond π node).real S*(1-ε)) :
    K ∘ₘ π=π ∧
    Tendsto (fun j ↦ totalVariation (cond (laws j) node) (cond π node)) atTop (𝓝 0) ∧
    (1/2 < ∫ x, nativePassProbability E D a port slot x ∂cond π node) ∧
    ∀ᶠ j in atTop, 0 < (laws j).real node ∧
      1/2 < ∫ x, nativePassProbability E D a port slot x ∂cond (laws j) node := by
  have hπ : π node ≠ 0 := by
    intro hz
    simp [measureReal_def,hz] at visit
  have := cond_isProbabilityMeasure hπ
  obtain ⟨mass, hcond⟩ := A630EncounterLaws.free_tendsto laws π node hn visit approach
  have hl := native_passing E D a port slot floor (cond π node) S hS hq budget passLabel
  refine ⟨invariant,hcond,strict.trans_le hl,?_⟩
  have hgap : 0 < ((cond π node).real S*(1-ε)-1/2)/2 := by linarith
  filter_upwards [mass,hcond.eventually (gt_mem_nhds hgap)] with j hv hj
  have hj0 : (laws j) node ≠ 0 := by
    intro hz
    simp [measureReal_def,hz] at hv
  have := cond_isProbabilityMeasure hj0
  have hb := (totalVariation_attained (cond (laws j) node) (cond π node)).2 S hS
  have hqj := native_passing E D a port slot floor (cond (laws j) node) S hS hq budget passLabel
  have hf : 0 ≤ 1-ε ∧ 1-ε ≤ 1 := ⟨by linarith,by linarith⟩
  have he := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 hf.1
  have hp : 0 ≤ totalVariation (cond (laws j) node) (cond π node) :=
    A617Market.totalVariation_nonnegative _ _
  have hc := mul_le_mul_of_nonneg_left hf.2 hp
  exact ⟨hv,by nlinarith⟩

end
end MindFormal.A695GamesRoles
