import MindFormal.Run.A617Transaction.SourceRelease
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Transaction
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld A595Trade
open scoped NNReal
attribute [local instance] Classical.decEq

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ}
  {M n : Fin N → ℕ} {V Λ : Fin N → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}

/-- A finite family of source tests uses the SAME initial ordinary bias
law and a separate complete native read allowance at each tested dose. -/
structure SourceTests {K : Type*}
    (r : K → ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : K → ℝ≥0) (a : Fin N) (index : K → ℕ) (seen imagined : Fin (M a))
    (entry deadline ell ν P Z δ d0 dT bx dR : K → ℝ) (θ : Ω → ℝ) where
  bad : K → Set Ω
  failure : K → ℝ
  bill : ∀ k,μ.real (bad k) ≤ failure k
  read : ∀ k,SourceReadControl (r k) (H k) a (index k) seen imagined
    (entry k) (deadline k) (ell k) (ν k) (P k) (Z k) (δ k) (d0 k) (dT k) (bx k) (dR k) θ (bad k)

def sourceReportChance {K : Type*}
    (r : K → ObservedContinuation μ ℱ (Fin N) M n V Λ J)
    (H : K → ℝ≥0) (a : Fin N) (index : K → ℕ) (seen : Fin (M a))
    (entry deadline : K → ℝ) (k : K) : ℝ :=
  μ.real {ω | FirstMark (nativeHistories (r k) (H k) ω) a (index k) seen (entry k) (deadline k)}

theorem SourceTests.bounds {K : Type*}
    {r : K → ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : K → ℝ≥0} {a : Fin N} {index : K → ℕ} {seen imagined : Fin (M a)}
    {entry deadline ell ν P Z δ d0 dT bx dR : K → ℝ} {θ : Ω → ℝ}
    (C : SourceTests r H a index seen imagined entry deadline ell ν P Z δ d0 dT bx dR θ)
    (law : Measure ℝ) [IsProbabilityMeasure law] [NullSingletonClass law]
    (hθ : HasLaw θ law μ) (k : K) :
    cdf law (Z k-δ k)-C.failure k ≤ sourceReportChance r H a index seen entry deadline k ∧
    sourceReportChance r H a index seen entry deadline k ≤ cdf law (Z k+δ k)+C.failure k := by
  have hk : 0 < (1-Real.exp (-ν k*ell k))/P k := by
    apply div_pos _ (C.read k).pool
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    nlinarith [(C.read k).elapsed,(C.read k).rate_pos]
  exact native_source_bounds (r k) (H k) a (index k) seen imagined (entry k) (deadline k)
    (Z k) (δ k) _ hk θ law hθ (C.bad k) (C.bill k) (fun _ hω ↦ (C.read k).coupling hω)

/-- A single finite counterdirection refutes a universal monotone sign.
Both implications require complete S7 separation, including both bills. -/
theorem SourceTests.counterdirections {K : Type*} [Preorder K]
    {r : K → ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : K → ℝ≥0} {a : Fin N} {index : K → ℕ} {seen imagined : Fin (M a)}
    {entry deadline ell ν P Z δ d0 dT bx dR : K → ℝ} {θ : Ω → ℝ}
    (C : SourceTests r H a index seen imagined entry deadline ell ν P Z δ d0 dT bx dR θ)
    (law : Measure ℝ) [IsProbabilityMeasure law] [NullSingletonClass law]
    (hθ : HasLaw θ law μ) {i j : K} (hij : i ≤ j) :
    (cdf law (Z i+δ i)+C.failure i+C.failure j < cdf law (Z j-δ j) →
      sourceReportChance r H a index seen entry deadline i <
        sourceReportChance r H a index seen entry deadline j ∧
      ¬Antitone (sourceReportChance r H a index seen entry deadline)) ∧
    (cdf law (Z j+δ j)+C.failure j+C.failure i < cdf law (Z i-δ i) →
      sourceReportChance r H a index seen entry deadline j <
        sourceReportChance r H a index seen entry deadline i ∧
      ¬Monotone (sourceReportChance r H a index seen entry deadline)) := by
  have hi := C.bounds law hθ i
  have hj := C.bounds law hθ j
  constructor
  · intro hm
    have hh := (source_probability_order hi hj).1 hm
    exact ⟨hh,fun ha ↦ (not_lt_of_ge (ha hij)) hh⟩
  · intro hm
    have hh := (source_probability_order hi hj).2 hm
    exact ⟨hh,fun ha ↦ (not_lt_of_ge (ha hij)) hh⟩

theorem SourceTests.rise_fall
    {r : Fin 3 → ObservedContinuation μ ℱ (Fin N) M n V Λ J}
    {H : Fin 3 → ℝ≥0} {a : Fin N} {index : Fin 3 → ℕ} {seen imagined : Fin (M a)}
    {entry deadline ell ν P Z δ d0 dT bx dR : Fin 3 → ℝ} {θ : Ω → ℝ}
    (C : SourceTests r H a index seen imagined entry deadline ell ν P Z δ d0 dT bx dR θ)
    (law : Measure ℝ) [IsProbabilityMeasure law] [NullSingletonClass law]
    (hθ : HasLaw θ law μ)
    (hup : cdf law (Z 0+δ 0)+C.failure 0+C.failure 1 < cdf law (Z 1-δ 1))
    (hdown : cdf law (Z 2+δ 2)+C.failure 2+C.failure 1 < cdf law (Z 1-δ 1)) :
    sourceReportChance r H a index seen entry deadline 0 <
      sourceReportChance r H a index seen entry deadline 1 ∧
    sourceReportChance r H a index seen entry deadline 2 <
      sourceReportChance r H a index seen entry deadline 1 ∧
    ¬Monotone (sourceReportChance r H a index seen entry deadline) ∧
    ¬Antitone (sourceReportChance r H a index seen entry deadline) := by
  have hu := (C.counterdirections law hθ (i:=0) (j:=1) (by decide)).1 hup
  have hd := (C.counterdirections law hθ (i:=1) (j:=2) (by decide)).2 hdown
  exact ⟨hu.1,hd.1,hd.2,hu.2⟩

end
end MindFormal.A617Transaction
