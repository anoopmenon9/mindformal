import MindFormal.Chapters.Ch07Concepts.A699Shared.NativeLabels
import MindFormal.Example.A699Shared.FourPortBaseline
import MindFormal.Tools.A699Shared.PairedLabels
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal ENNReal BigOperators
variable {Ω I : Type*} [MeasurableSpace Ω] [LinearOrder I] [Finite I]

omit [Finite I] in
theorem exclusive_eq_strict_ae (μ : Measure Ω) (τ : I → Ω → ℝ≥0∞) (H : ℝ≥0∞)
    (hnt : ∀ᵐ ω ∂μ, ∀ j k, τ j ω ≤ H → τ j ω = τ k ω → j = k) (i : I) :
    {ω | nativeFirstLabel (fun j ↦ τ j ω) H = some i} =ᵐ[μ] strictFirst τ i H := by
  filter_upwards [hnt] with ω hω
  apply propext
  rw [nativeFirstLabel_some]
  constructor
  · rintro ⟨hi,hj⟩
    refine ⟨hi,fun j hji ↦ ?_⟩
    rcases hj j hji with hlt | heq
    · exact hlt
    · exact (hji (hω i j hi heq.1).symm).elim
  · rintro ⟨hi,hj⟩
    exact ⟨hi,fun j hji ↦ Or.inl (hj j hji)⟩

namespace FourPort

def plainLabel (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (H : ℝ≥0) (α : ℝ) (j : Fin 4) (ω : Ω) :
    Option (Fin 2) := nativeFirstLabel (fun i ↦ plainRace P he G hG U hU τ H α j i ω) H

def plainMass (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (H : ℝ≥0) (α : ℝ) (j : Fin 4)
    (i : Option (Fin 2)) : ℝ :=
  G.μ.real {ω | plainLabel P he G hG U hU τ H α j ω = i}

/-- The actual native first-record vector, including its missing atom.
Finite ties are excluded by the law of the moving-target activities,
not by treating their interacting clocks as independent. -/
theorem plain_label_mass (P : Parameters) {e α : ℝ} (he : 0 < e) (hα : 0 < α)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (H : ℝ≥0) :
    ∃ r : ℝ, r ∈ Icc 0 1 ∧ ∀ j : Fin 4,
      G.μ.real (anyArrival (plainRace P he G hG U hU τ H α j) H) = r ∧
      ∀ i : Option (Fin 2), plainMass P he G hG U hU τ H α j i =
        match i with | none => 1-r | some _ => r/2 := by
  let := G.probability
  obtain ⟨r,hr,hall⟩ := plain_first_mass P he hα G hG U hU τ H
  refine ⟨r,hr,fun j ↦ ⟨(hall j).1,?_⟩⟩
  intro i
  cases i with
  | none =>
    have hset : {ω | plainLabel P he G hG U hU τ H α j ω = none} =
        (anyArrival (plainRace P he G hG U hU τ H α j) H)ᶜ := by
      ext ω
      simp only [plainLabel,nativeFirstLabel_none,mem_ofPred_eq,mem_compl_iff,anyArrival]
    unfold plainMass
    rw [hset,measureReal_compl]
    · simp [(hall j).1]
    · apply anyArrival_measurable
      intro l
      exact (measurable_pi_apply l).comp
        (quietClocks_measurable (probe U hU τ (j : ℝ)) P he G hG parents H α)
  | some i =>
    have hae := exclusive_eq_strict_ae G.μ (plainRace P he G hG U hU τ H α j) H
      (quietActivity_no_finite_ties (probe U hU τ (j : ℝ)) P he hα G hG H parents) i
    exact (congrArg ENNReal.toReal (measure_congr hae)).trans ((hall j).2 i)

theorem binary_missing_scores {r : ℝ} {p q : Option (Fin 2) → ℝ}
    (hp : ∀ i, p i = match i with | none => 1 - r | some _ => r / 2)
    (hq : ∀ i, q i = match i with | none => 1 - r | some _ => r / 2) :
    labelD p q = 2*r-3*r^2/2 ∧ labelX p q = 0 := by
  constructor
  · simp [labelD,Fintype.sum_option,hp,hq]
    ring
  · simp [labelX,hp,hq]

theorem binary_missing_bounds {r : ℝ} (hlo : 1 / 2 ≤ r) (hhi : r ≤ 1) :
    1/2 ≤ 2*r-3*r^2/2 ∧ 2*r-3*r^2/2 ≤ 2/3 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
  · nlinarith [sq_nonneg (r-2/3)]

/-- A common finite native deadline yields the exact untrained
disagreement interval and zero excess for every pair of the fixed
triangular physical views, while full learning continues. -/
theorem plain_baseline_scores (P : Parameters) {e α : ℝ} (he : 0 < e) (hα : 0 < α)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (K : ℝ≥0) :
    ∃ H : ℝ≥0, K ≤ H ∧ ∃ r : ℝ, r ∈ Icc (1/2 : ℝ) 1 ∧
      ∀ j l : Fin 4,
        let p := plainMass P he G hG U hU τ H α j
        let q := plainMass P he G hG U hU τ H α l
        labelD p q = 2*r-3*r^2/2 ∧ labelD p q ∈ Icc (1/2 : ℝ) (2/3) ∧ labelX p q = 0 := by
  obtain ⟨n,hn,harrival⟩ := plain_long_deadline P he G hG U hU τ α K
  obtain ⟨r,hr,hall⟩ := plain_label_mass P he hα G hG U hU τ n
  have hrlo : 1/2 ≤ r := by
    have hh := harrival 0
    have hr0 := (hall 0).1
    simp only [ENNReal.coe_natCast] at hr0 hh
    rwa [hr0] at hh
  refine ⟨n,hn,r,⟨hrlo,hr.2⟩,?_⟩
  intro j l p q
  obtain ⟨hd,hx⟩ := binary_missing_scores (hall j).2 (hall l).2
  exact ⟨hd,hd.symm ▸ binary_missing_bounds hrlo hr.2,hx⟩

end FourPort
end
end MindFormal.A699Shared
