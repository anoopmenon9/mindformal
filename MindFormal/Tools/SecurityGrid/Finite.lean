import MindFormal.Tools.FiniteDecisionTests
set_option linter.style.header false

/-! Finite-game security algebra. These objects contain no native
controller, encounter law, or independence assumption. -/
namespace MindFormal.Security
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]

def column (pay : A → B → ℝ) (p : A → ℝ) (b : B) : ℝ := ∑ a, p a * pay a b
def worst (pay : A → B → ℝ) (p : A → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (column pay p)

theorem worst_le (pay : A → B → ℝ) (p : A → ℝ) (b : B) :
    worst pay p ≤ column pay p b := Finset.inf'_le _ (Finset.mem_univ b)

theorem le_worst_iff (pay : A → B → ℝ) (p : A → ℝ) (v : ℝ) :
    v ≤ worst pay p ↔ ∀ b, v ≤ column pay p b := by
  simp only [worst,Finset.le_inf'_iff,Finset.mem_univ,true_implies]

theorem worst_continuous (pay : A → B → ℝ) : Continuous (worst pay) := by
  apply Continuous.finset_inf'_apply
  intro b _
  exact continuous_finsetSum _ (fun a _ ↦ (continuous_apply a).mul continuous_const)

/-- The finite probability simplex is compact in its ordinary product
topology. Both nonnegativity and exact total mass are retained. -/
theorem probability_compact : IsCompact {p : A → ℝ | FiniteDecision.Probability p} := by
  have hc : IsClosed {p : A → ℝ | FiniteDecision.Probability p} := by
    have h1 : IsClosed (⋂ a : A, {p : A → ℝ | (0 : ℝ) ≤ p a}) :=
      isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed {p : A → ℝ | (∑ a, p a) = (1 : ℝ)} :=
      isClosed_eq (continuous_finsetSum _ (fun a _ ↦ continuous_apply a)) continuous_const
    simpa only [FiniteDecision.Probability,Set.ofPred_and,Set.ofPred_forall] using h1.inter h2
  apply (isCompact_Icc : IsCompact (Icc (0 : A → ℝ) 1)).of_isClosed_subset hc
  intro p hp
  exact ⟨hp.1,fun a ↦ by
    change p a ≤ (1 : ℝ)
    have := Finset.single_le_sum (fun b _ ↦ hp.1 b) (Finset.mem_univ a)
    simpa only [hp.2] using this⟩

/-- SD26: a maximizer exists, by compactness and continuity of the finite
minimum of column expectations. No fixed-point theorem is used. -/
theorem maximin_exists [Nonempty A] (pay : A → B → ℝ) :
    ∃ p : A → ℝ, FiniteDecision.Probability p ∧
      ∀ q, FiniteDecision.Probability q → worst pay q ≤ worst pay p := by
  have hn : ({p : A → ℝ | FiniteDecision.Probability p} : Set (A → ℝ)).Nonempty := by
    let a : A := Classical.choice inferInstance
    exact ⟨fun b ↦ if b = a then 1 else 0,
      ⟨fun b ↦ by dsimp; split_ifs <;> norm_num,by simp⟩⟩
  obtain ⟨p,hp,hm⟩ := probability_compact.exists_isMaxOn hn (worst_continuous pay).continuousOn
  exact ⟨p,hp,hm⟩

def optimizer [Nonempty A] (pay : A → B → ℝ) : A → ℝ := (maximin_exists pay).choose
def value [Nonempty A] (pay : A → B → ℝ) : ℝ := worst pay (optimizer pay)

theorem optimizer_probability [Nonempty A] (pay : A → B → ℝ) :
    FiniteDecision.Probability (optimizer pay) :=
  (maximin_exists pay).choose_spec.1

theorem worst_le_value [Nonempty A] (pay : A → B → ℝ) (p : A → ℝ)
    (hp : FiniteDecision.Probability p) : worst pay p ≤ value pay :=
  (maximin_exists pay).choose_spec.2 p hp

def payment (pay : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) : ℝ :=
  ∑ b, q b * column pay p b

/-- Security against every joint opponent mixture is exactly the pure
column test. Opponents may have arbitrary internal correlation. -/
theorem protects_iff (pay : A → B → ℝ) (p : A → ℝ) (v : ℝ) :
    (∀ q, FiniteDecision.Probability q → v ≤ payment pay p q) ↔ v ≤ worst pay p := by
  constructor
  · intro h
    apply (le_worst_iff _ _ _).mpr
    intro b
    simpa [payment] using h (fun c ↦ if c = b then 1 else 0)
      ⟨fun c ↦ by dsimp; split_ifs <;> norm_num,by simp⟩
  · intro h q hq
    calc
      v = ∑ b, q b * v := by rw [← Finset.sum_mul,hq.2,one_mul]
      _ ≤ payment pay p q := Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (h.trans (worst_le pay p b)) (hq.1 b)

/-- SD26's maximizers are exactly the mixtures whose every column
expectation is at least the security value. -/
theorem maximizer_iff [Nonempty A] (pay : A → B → ℝ) (p : A → ℝ)
    (hp : FiniteDecision.Probability p) :
    worst pay p = value pay ↔ ∀ b, value pay ≤ column pay p b := by
  rw [← le_worst_iff]
  exact ⟨fun h ↦ h.ge,fun h ↦ le_antisymm (worst_le_value pay p hp) h⟩

def tv {I : Type*} [Fintype I] (p q : I → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

/-- The exact bounded-payoff TV price, with the oscillation rather than
twice the supremum norm. Both distributions have mass one. -/
theorem mean_tv [Nonempty A] (p q f : A → ℝ) (hp : FiniteDecision.Probability p)
    (hq : FiniteDecision.Probability q) (R : ℝ)
    (oscillation : ∀ i j, |f i - f j| ≤ R) :
    |FiniteDecision.mean p f - FiniteDecision.mean q f| ≤ R * tv p q := by
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hR : f hi - f lo ≤ R := (le_abs_self _).trans (oscillation hi lo)
  let mid := (f hi + f lo) / 2
  have hb (a) : |f a - mid| ≤ R / 2 := by
    rw [abs_le]
    have hl := hlo a (Finset.mem_univ a)
    have hh := hhi a (Finset.mem_univ a)
    dsimp [mid]
    constructor <;> linarith
  have he : FiniteDecision.mean p f - FiniteDecision.mean q f =
      ∑ a, (p a-q a)*(f a-mid) := by
    simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      hp.2,hq.2,FiniteDecision.mean]
    ring
  rw [he]
  calc
    |∑ a, (p a-q a)*(f a-mid)| ≤ ∑ a, |(p a-q a)*(f a-mid)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |p a-q a| *(R/2) := Finset.sum_le_sum fun a _ ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb a) (abs_nonneg _)
    _ = R * tv p q := by rw [← Finset.sum_mul]; unfold tv; ring

omit [Fintype B] [Nonempty B] in
/-- A uniform entrywise table error bounds every mixed column error. -/
theorem column_table_error (pay estimate : A → B → ℝ) (p : A → ℝ)
    (hp : FiniteDecision.Probability p) (ε : ℝ)
    (err : ∀ a b, |estimate a b - pay a b| ≤ ε) (b : B) :
    |column estimate p b - column pay p b| ≤ ε := by
  calc
    _ = |∑ a, p a * (estimate a b - pay a b)| := by
      simp only [column,mul_sub,Finset.sum_sub_distrib]
    _ ≤ ∑ a, |p a * (estimate a b - pay a b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, p a * ε := Finset.sum_le_sum fun a _ ↦ by
      rw [abs_mul,abs_of_nonneg (hp.1 a)]
      exact mul_le_mul_of_nonneg_left (err a b) (hp.1 a)
    _ = ε := by rw [← Finset.sum_mul,hp.2,one_mul]

theorem worst_error (pay estimate : A → B → ℝ) (p : A → ℝ) (ε : ℝ)
    (err : ∀ b, |column estimate p b - column pay p b| ≤ ε) :
    |worst estimate p - worst pay p| ≤ ε := by
  rw [abs_le]
  constructor
  · have hl : worst pay p - ε ≤ worst estimate p := (le_worst_iff _ _ _).mpr fun b ↦ by
      have he := (abs_le.mp (err b)).1
      have hw := worst_le pay p b
      linarith
    linarith
  · have hl : worst estimate p - ε ≤ worst pay p := (le_worst_iff _ _ _).mpr fun b ↦ by
      have he := (abs_le.mp (err b)).2
      have hw := worst_le estimate p b
      linarith
    linarith

theorem value_table_error [Nonempty A] (pay estimate : A → B → ℝ) (ε : ℝ)
    (err : ∀ a b, |estimate a b - pay a b| ≤ ε) :
    |value estimate - value pay| ≤ ε := by
  have h1 := worst_error pay estimate (optimizer pay) ε
    (column_table_error pay estimate _ (optimizer_probability pay) ε err)
  have h2 := worst_error pay estimate (optimizer estimate) ε
    (column_table_error pay estimate _ (optimizer_probability estimate) ε err)
  have hm1 := worst_le_value estimate (optimizer pay) (optimizer_probability pay)
  have hm2 := worst_le_value pay (optimizer estimate) (optimizer_probability estimate)
  change |worst estimate (optimizer estimate) - worst pay (optimizer pay)| ≤ ε
  change worst estimate (optimizer pay) ≤ worst estimate (optimizer estimate) at hm1
  change worst pay (optimizer estimate) ≤ worst pay (optimizer pay) at hm2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- SD28's entire finite error bill: two payoff-table errors, algorithm
defect, actual conditional act TV error and processing cost. -/
theorem robustness [Nonempty A] (pay estimate : A → B → ℝ) (candidate actual : A → ℝ)
    (hc : FiniteDecision.Probability candidate) (ha : FiniteDecision.Probability actual)
    (εpay δalg R εact Cproc cost : ℝ)
    (tableError : ∀ a b, |estimate a b - pay a b| ≤ εpay)
    (algorithm : value estimate - δalg ≤ worst estimate candidate)
    (range : ∀ b a c, |pay a b - pay c b| ≤ R)
    (readError : tv actual candidate ≤ εact) (hR : 0 ≤ R) (processing : cost ≤ Cproc) :
    value pay - 2*εpay - δalg - R*εact - Cproc ≤ worst pay actual - cost := by
  have ht := worst_error pay estimate candidate εpay
    (column_table_error pay estimate candidate hc εpay tableError)
  have hv := value_table_error pay estimate εpay tableError
  have hread : worst pay candidate - R*εact ≤ worst pay actual :=
    (le_worst_iff _ _ _).mpr fun b ↦ by
      have hb := mean_tv actual candidate (fun a ↦ pay a b) ha hc R (range b)
      have hw := worst_le pay candidate b
      change |column pay actual b-column pay candidate b| ≤ R*tv actual candidate at hb
      have hh := (abs_le.mp hb).1
      have he := mul_le_mul_of_nonneg_left readError hR
      linarith
  have ht' := (abs_le.mp ht).2
  have hv' := (abs_le.mp hv).1
  linarith

end
end MindFormal.Security
