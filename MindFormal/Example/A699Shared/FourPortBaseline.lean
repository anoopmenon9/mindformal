import MindFormal.Example.A699Shared.FourPortSymmetry
import MindFormal.Example.A699Shared.QuietWait
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open Set MeasureTheory ProbabilityTheory AstraCarried
open scoped NNReal ENNReal
variable {Ω : Type*} [MeasurableSpace Ω]

def plainRace (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (H : ℝ≥0) (α : ℝ) (j : Fin 4) :
    Fin 2 → Ω → ℝ≥0∞ :=
  fun i ω ↦ quietClocks (probe U hU τ (j : ℝ)) P he G hG parents H α ω i

def anyArrival {I : Type*} (τ : I → Ω → ℝ≥0∞) (H : ℝ≥0∞) : Set Ω :=
  {ω | ∃ i, τ i ω ≤ H}

theorem anyArrival_measurable {I : Type*} [Countable I] (τ : I → Ω → ℝ≥0∞)
    (hm : ∀ i, Measurable (τ i)) (H : ℝ≥0∞) : MeasurableSet (anyArrival τ H) := by
  simp only [anyArrival,ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_le (hm i) measurable_const

/-- The native plain-start L/R label vector is exactly
`(r/2,r/2,1-r)`, with the same r for all four physical integer views.
The total arrival mass includes the deadline and the missing mass is
retained. Both learning writers continue over the entire horizon. -/
theorem plain_first_mass (P : Parameters) {e α : ℝ} (he : 0 < e) (hα : 0 < α)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (H : ℝ≥0) :
    ∃ r : ℝ, r ∈ Icc 0 1 ∧ ∀ j : Fin 4,
      G.μ.real (anyArrival (plainRace P he G hG U hU τ H α j) H) = r ∧
      ∀ i : Fin 2, G.μ.real (strictFirst (plainRace P he G hG U hU τ H α j) i H) = r/2 := by
  let := G.probability
  let R := plainRace P he G hG U hU τ H α
  let r := G.μ.real (anyArrival (R 0) H)
  have hm (j : Fin 4) (i : Fin 2) : Measurable (R j i) :=
    (measurable_pi_apply i).comp
      (quietClocks_measurable (probe U hU τ (j : ℝ)) P he G hG parents H α)
  refine ⟨r,⟨measureReal_nonneg,measureReal_le_one⟩,?_⟩
  intro j
  have hr : G.μ.real (anyArrival (R j) H) = r := by
    apply congrArg ENNReal.toReal
    exact (plain_views_identDistrib P he G hG U hU τ H α j 0).measure_mem_eq
      (anyArrival_measurable (fun (i : Fin 2) (x : Fin 2 → ℝ≥0∞) ↦ x i)
        (fun i ↦ measurable_pi_apply i) H)
  refine ⟨hr,?_⟩
  intro i
  rw [← hr]
  have hnt := quietActivity_no_finite_ties (probe U hU τ (j : ℝ)) P he hα G hG H parents
  have hsym : ∀ k l, G.μ (strictFirst (R j) k H) = G.μ (strictFirst (R j) l H) := by
    have hs (k : Fin 2) : G.μ (strictFirst (R j) (Equiv.swap 0 1 k) H) =
        G.μ (strictFirst (R j) k H) := by
      have h := (plain_parent_exchange P he G hG U hU τ H α j).measure_mem_eq
        (strictFirst_measurable (fun (i : Fin 2) (x : Fin 2 → ℝ≥0∞) ↦ x i)
          (fun i ↦ measurable_pi_apply i) k H)
      change G.μ (strictFirst (fun i ↦ R j (Equiv.swap 0 1 i)) k H) = _ at h
      rwa [strictFirst_relabel] at h
    intro k l
    fin_cases k <;> fin_cases l
    · rfl
    · simpa using (hs 0).symm
    · simpa using hs 0
    · rfl
  simpa only [Nat.cast_one,one_add_one_eq_two,anyArrival] using
    first_mass_of_symmetry (R j) (hm j) H hnt hsym i

/-- A common finite deadline can put the native untrained arrival mass
above one half, without freezing the bank or selecting a target path. -/
theorem plain_long_deadline (P : Parameters) {e : ℝ} (he : 0 < e)
    (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G)
    (U : ℝ) (hU : 0 ≤ U) (τ : ℝ) (α : ℝ) (K : ℝ≥0) :
    ∃ n : ℕ, K ≤ (n : ℝ≥0) ∧ ∀ j : Fin 4,
      1/2 ≤ G.μ.real (anyArrival (plainRace P he G hG U hU τ n α j) n) := by
  let := G.probability
  obtain ⟨n,hn,hall⟩ := quiet_arrival_deadline P he G hG α K
  refine ⟨n,hn,fun j ↦ (hall (probe U hU τ (j : ℝ)) (parents 0)).trans ?_⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  rintro ω ⟨t,ht⟩
  refine ⟨0,(compactFirstHit_horizon_iff _ _ _).mpr ?_⟩
  exact ⟨t,ht⟩

end
end MindFormal.A699Shared.FourPort
