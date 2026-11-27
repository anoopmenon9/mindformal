import MindFormal.Tools.AwareSets
import MindFormal.Equations.AwarenessBudget
import MindFormal.Chapters.Ch11.ActivityBudget
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped BigOperators

/-- A prior beginning with the entire surviving certificate. -/
def surviving {Ω : Type*} (A : Set Ω) (events : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => A
  | n+1 => surviving A events n ∩ events n

def reliability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) : ℝ := μ.real (A∩B)/μ.real A

theorem intersection_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Set Ω) :
    μ.real (A∩B) = μ.real A*reliability μ A B := by
  unfold reliability
  by_cases hz : μ.real A = 0
  · have hh : μ.real (A∩B) = 0 :=
      le_antisymm ((measureReal_mono inter_subset_left).trans_eq hz) measureReal_nonneg
    simp [hz,hh]
  · field_simp

theorem surviving_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (events : ℕ → Set Ω) (n : ℕ) :
    μ.real (surviving A events n) = μ.real A*
      ∏ r ∈ Finset.range n, reliability μ (surviving A events r) (events r) := by
  induction n with
  | zero => simp [surviving]
  | succ n ih =>
    rw [surviving,intersection_probability,ih,Finset.prod_range_succ,mul_assoc]

/-- Initial acquisition is retained. Each use first binds and holds, then recalls its name, then
  routes, then
copies. Every factor is conditioned on the full preceding physical certificate. -/
def chain {Ω : Type*} (acquisition : Set Ω) (binding name : ℕ → Set Ω)
    (route copy : ℕ → ℕ → Set Ω) (d p : ℕ → ℕ) : ℕ → Set Ω
  | 0 => acquisition
  | j+1 => surviving (surviving ((chain acquisition binding name route copy d p j ∩ binding j) ∩
    name j)
      (route j) (d j)) (copy j) (p j)

def useFactor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (acquisition : Set Ω) (binding name : ℕ → Set Ω) (route copy : ℕ → ℕ → Set Ω) (d p : ℕ → ℕ)
    (j : ℕ) : ℝ :=
  let H := chain acquisition binding name route copy d p j
  let A := (H∩binding j)∩name j
  reliability μ H (binding j)*reliability μ (H∩binding j) (name j)*
    (∏ r ∈ Finset.range (d j), reliability μ (surviving A (route j) r) (route j r))*
    (∏ r ∈ Finset.range (p j), reliability μ
      (surviving (surviving A (route j) (d j)) (copy j) r) (copy j r))

/-- TR4 C1 with distinct binding/holding, name, route and copy bills. Zero
probability priores are included. Equality for a final answer requires that
its certificate be necessary as well as sufficient. -/
theorem chain_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (acquisition : Set Ω) (binding name : ℕ → Set Ω)
    (route copy : ℕ → ℕ → Set Ω) (d p : ℕ → ℕ) (k : ℕ) :
    μ.real (chain acquisition binding name route copy d p k) =
      μ.real acquisition*∏ j ∈ Finset.range k, useFactor μ acquisition binding name route copy d
        p j := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [chain,surviving_probability,surviving_probability,
      intersection_probability,intersection_probability,ih,Finset.prod_range_succ]
    dsimp [useFactor]
    ring

theorem chain_final {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (acquisition : Set Ω) (binding name : ℕ → Set Ω)
    (route copy : ℕ → ℕ → Set Ω) (d p : ℕ → ℕ) (k : ℕ)
    (correct : Set Ω) (sufficient : chain acquisition binding name route copy d p k ⊆ correct) :
    (μ.real acquisition*∏ j ∈ Finset.range k, useFactor μ acquisition binding name route copy d
      p j) ≤ μ.real correct ∧
    (correct ⊆ chain acquisition binding name route copy d p k →
      μ.real correct = μ.real acquisition*∏ j ∈ Finset.range k, useFactor μ acquisition binding
        name route copy d p j) := by
  rw [← chain_probability]
  exact ⟨measureReal_mono sufficient,fun necessary ↦
    congrArg μ.real (Set.Subset.antisymm necessary sufficient)⟩

/-- The source's uniform conditional bills, including optional copies,
give a product guarantee without an independence premise. -/
theorem uniform_chain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (acquisition : Set Ω) (binding name : ℕ → Set Ω)
    (route copy : ℕ → ℕ → Set Ω) (d p : ℕ → ℕ) (k : ℕ)
    (c ρ lam pc : ℝ) (hn : 0 ≤ c) (hr : 0 ≤ ρ) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hp : 0 ≤ pc) (hp1 : pc ≤ 1) (D P : ℕ)
    (degree : ∀ j < k, d j ≤ D ∧ p j ≤ P)
    (binding_bill : ∀ j < k, c ≤ reliability μ (chain acquisition binding name route copy d p j)
      (binding j))
    (name_bill : ∀ j < k, ρ ≤ reliability μ
      (chain acquisition binding name route copy d p j∩binding j) (name j))
    (route_bill : ∀ j < k, ∀ r < d j, lam ≤ reliability μ
      (surviving ((chain acquisition binding name route copy d p j∩binding j)∩name j) (route j)
        r) (route j r))
    (copy_bill : ∀ j < k, ∀ r < p j, pc ≤ reliability μ
      (surviving (surviving ((chain acquisition binding name route copy d p j∩binding j)∩name j)
        (route j) (d j)) (copy j) r) (copy j r)) :
    μ.real acquisition*(c*ρ*lam^D*pc^P)^k ≤ μ.real (chain acquisition binding name route copy d
      p k) := by
  have rr (A B : Set Ω) : 0 ≤ reliability μ A B := div_nonneg measureReal_nonneg
    measureReal_nonneg
  have powprod (q : ℝ) (n : ℕ) : q^n = ∏ _r ∈ Finset.range n, q := by simp
  rw [chain_probability,powprod]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro j hj
  have hjk : j < k := Finset.mem_range.mp hj
  have lr : lam^D ≤ ∏ r ∈ Finset.range (d j), reliability μ
      (surviving ((chain acquisition binding name route copy d p j∩binding j)∩name j) (route j)
        r) (route j r) := by
    apply (pow_le_pow_of_le_one hl hl1 (degree j hjk).1).trans
    rw [powprod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hl) (fun r hr ↦ route_bill j hjk r
      (Finset.mem_range.mp hr))
  have lc : pc^P ≤ ∏ r ∈ Finset.range (p j), reliability μ
      (surviving (surviving ((chain acquisition binding name route copy d p j∩binding j)∩name j)
        (route j) (d j)) (copy j) r) (copy j r) := by
    apply (pow_le_pow_of_le_one hp hp1 (degree j hjk).2).trans
    rw [powprod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hp) (fun r hr ↦ copy_bill j hjk r (Finset.mem_range.mp
      hr))
  exact mul_le_mul (mul_le_mul
      (mul_le_mul (binding_bill j hjk) (name_bill j hjk) hr (rr _ _)) lr
      (by positivity) (mul_nonneg (rr _ _) (rr _ _))) lc (by positivity)
      (mul_nonneg (mul_nonneg (rr _ _) (rr _ _))
        (Finset.prod_nonneg fun _ _ ↦ rr _ _))

/-- Null surviving priores contribute zero, with no division by a
positive-probability assumption hidden in the chain formula. -/
theorem reliability_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Set Ω) (hA : μ.real A=0) : reliability μ A B=0 := by
  simp [reliability,hA]

/-- A native finite certificate supplies a conditional bill on every full
surviving prior. No independence or marginal-accuracy product is assumed. -/
theorem certificate_reliability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good event prior : Set Ω)
    (hm : MeasurableSet good) {ε : ℝ} (mass : 1-ε ≤ μ.real good)
    (native : ∀ᵐ ω ∂μ, ω ∈ good → ω ∈ event) (hp : 0 < μ.real prior) :
    1-ε/μ.real prior ≤ reliability μ prior event := by
  have subset : prior ≤ᵐ[μ] (prior∩event)∪goodᶜ := by
    filter_upwards [native] with ω hω hpref
    by_cases hg : ω ∈ good
    · exact Or.inl ⟨hpref,hω hg⟩
    · exact Or.inr hg
  have hmone : μ.real prior ≤ μ.real ((prior∩event)∪goodᶜ) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae subset)
  have hsum := hmone.trans (measureReal_union_le (prior∩event) goodᶜ)
  have hc := probReal_add_probReal_compl (μ := μ) hm
  unfold reliability
  apply (le_div_iff₀ hp).mpr
  have he : (1-ε/μ.real prior)*μ.real prior=μ.real prior-ε := by field_simp
  rw [he]
  linarith

/-- C2's settled comparison budget. A finite tube is charged by reducing
the required target to α−error; transient noisy awareness is not counted. -/
theorem settled_capacity {C : Type*} [Fintype C] (σ g α error : ℝ)
    (J xstar x : C → ℝ) (hσ : 0 < σ) (hJ : ∀ i, 0 ≤ J i)
    (herror : error < α) (S : Finset C)
    (settled : ∀ i ∈ S, xstar i = normalizedTarget σ g J i)
    (aware : ∀ i ∈ S, α ≤ x i) (tube : ∀ i ∈ S, |x i-xstar i| ≤ error) :
    (S.card : ℝ)*(g+α-error) < 1 := by
  have hh := SupportRead.supported_target_budget σ g (α-error) J hσ hJ
    (sub_pos.mpr herror) S (fun i hi ↦ by
      rw [← settled i hi]
      have ht := (abs_le.mp (tube i hi)).2
      linarith [aware i hi])
  convert hh using 1 ; ring

theorem marginal_bounds {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (events : I → Set Ω)
    (hm : ∀ i, MeasurableSet (events i)) :
    max 0 (1-∑ i, (1-μ.real (events i))) ≤ μ.real (⋂ i, events i) ∧
      ∀ i, μ.real (⋂ j, events j) ≤ μ.real (events i) := by
  have hh := awareness_frechet μ events hm
  refine ⟨max_le measureReal_nonneg ?_,hh.2.1⟩
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one]
  linarith [hh.1]

end
end MindFormal.PageConsequences
