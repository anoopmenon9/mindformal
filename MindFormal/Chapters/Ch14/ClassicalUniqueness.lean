import MindFormal.Chapters.Ch14.ExpectedUtility
import MindFormal.Chapters.Ch14.Ranking
set_option linter.style.header false

/-! Classical uniqueness only on its stated domains: a complete weak
order, best/worst lottery indifferences, and finite-state mixture calibration.
These do not assert that an incomplete native battery supplies those domains. -/
namespace MindFormal.RevealedChoice
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Representations of one complete weak order are related by a strictly
increasing function on the attained range. In particular this proves the
finite-catalogue result; an extension to unattained values is not claimed. -/
theorem ordinal_uniqueness {C : Type*} (u v : C → ℝ)
    (order : ∀ i j, u i ≤ u j ↔ v i ≤ v j) :
    ∃ f : Set.range u → ℝ, StrictMono f ∧ ∀ i, f ⟨u i, i, rfl⟩ = v i := by
  let f : Set.range u → ℝ := fun x ↦ v x.property.choose
  have he (x : Set.range u) : u x.property.choose = x.val := x.property.choose_spec
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    change v x.property.choose < v y.property.choose
    by_contra hn
    have hr := (order y.property.choose x.property.choose).mpr (le_of_not_gt hn)
    rw [he, he] at hr
    exact (not_le_of_gt hxy) hr
  · intro i
    apply le_antisymm
    · exact (order _ i).mp (he ⟨u i, i, rfl⟩).le
    · exact (order i _).mp (he ⟨u i, i, rfl⟩).ge

/-- A pure consequence as an ordinary finite objective lottery. -/
def pureLottery {C : Type*} (c : C) : C → ℝ := fun d ↦ if d = c then 1 else 0

/-- The objective best/worst lottery with best probability p. -/
def anchorLottery {C : Type*} (best worst : C) (p : ℝ) : C → ℝ :=
  fun c ↦ p * pureLottery best c + (1-p) * pureLottery worst c

/-- A pure consequence has a normalized nonnegative lottery. -/
theorem pure_probability {C : Type*} [Fintype C] (c : C) :
    FiniteDecision.Probability (pureLottery c) := by
  constructor
  · intro d
    simp only [pureLottery]
    split_ifs <;> norm_num
  · simp [pureLottery]

/-- Every declared probability in [0,1] defines the anchor lottery. -/
theorem anchor_probability {C : Type*} [Fintype C] (best worst : C)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    FiniteDecision.Probability (anchorLottery best worst p) := by
  constructor
  · intro c
    exact add_nonneg (mul_nonneg hp.1 ((pure_probability best).1 c))
      (mul_nonneg (sub_nonneg.mpr hp.2) ((pure_probability worst).1 c))
  · simp only [anchorLottery, Finset.sum_add_distrib, ← Finset.mul_sum,
      (pure_probability best).2, (pure_probability worst).2]
    ring

/-- Expected utility evaluates a pure consequence to its utility. -/
@[simp] theorem mean_pure {C : Type*} [Fintype C] (u : C → ℝ) (c : C) :
    FiniteDecision.mean (pureLottery c) u = u c := by
  simp [FiniteDecision.mean, pureLottery]

/-- Expected utility evaluates an objective anchor lottery by its stated mixture. -/
@[simp] theorem mean_anchor {C : Type*} [Fintype C] (u : C → ℝ)
    (best worst : C) (p : ℝ) :
    FiniteDecision.mean (anchorLottery best worst p) u = p * u best + (1-p) * u worst := by
  simp [FiniteDecision.mean, anchorLottery, pureLottery, add_mul,
    Finset.sum_add_distrib, mul_ite, ite_mul]

/-- On the vNM lottery domain, two expected-utility representations with
nonconstant best/worst anchors and the entry's common lottery indifferences
are positively affinely related. The interpolation equalities are derived
by evaluating the two representations; no affine identity is assumed. -/
theorem vnm_uniqueness {C : Type*} [Fintype C] (u v : C → ℝ)
    (pref : (C → ℝ) → (C → ℝ) → Prop) (best worst : C)
    (reprU : ∀ p, FiniteDecision.Probability p → ∀ q, FiniteDecision.Probability q →
      (pref p q ↔ FiniteDecision.mean p u ≤ FiniteDecision.mean q u))
    (reprV : ∀ p, FiniteDecision.Probability p → ∀ q, FiniteDecision.Probability q →
      (pref p q ↔ FiniteDecision.mean p v ≤ FiniteDecision.mean q v))
    (nonconstant : ¬ pref (pureLottery best) (pureLottery worst))
    (p : C → ℝ) (hp : ∀ c, p c ∈ Icc (0 : ℝ) 1)
    (indifferent : ∀ c,
      pref (pureLottery c) (anchorLottery best worst (p c)) ∧
      pref (anchorLottery best worst (p c)) (pureLottery c)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ c, v c = a * u c + b := by
  have hU : u worst < u best := by
    apply lt_of_not_ge
    intro h
    apply nonconstant
    apply (reprU _ (pure_probability best) _ (pure_probability worst)).mpr
    simpa only [mean_pure] using h
  have hV : v worst < v best := by
    apply lt_of_not_ge
    intro h
    apply nonconstant
    apply (reprV _ (pure_probability best) _ (pure_probability worst)).mpr
    simpa only [mean_pure] using h
  have interpolation (w : C → ℝ)
      (rep : ∀ p, FiniteDecision.Probability p → ∀ q, FiniteDecision.Probability q →
        (pref p q ↔ FiniteDecision.mean p w ≤ FiniteDecision.mean q w)) (c : C) :
      w c = p c * w best + (1-p c) * w worst := by
    apply le_antisymm
    · simpa only [mean_pure, mean_anchor] using
        (rep _ (pure_probability c) _ (anchor_probability best worst (p c) (hp c))).mp
          (indifferent c).1
    · simpa only [mean_pure, mean_anchor] using
        (rep _ (anchor_probability best worst (p c) (hp c)) _ (pure_probability c)).mp
          (indifferent c).2
  let a := (v best - v worst) / (u best - u worst)
  refine ⟨a, v worst - a * u worst, div_pos (sub_pos.mpr hV) (sub_pos.mpr hU), ?_⟩
  intro c
  rw [interpolation v reprV c, interpolation u reprU c]
  dsimp [a]
  field_simp [(sub_pos.mpr hU).ne']
  ring

/-- The expectation of a best-on-one-state act, including every other
state at the worst consequence, is its binary mixture. -/
theorem state_bet_expectation {S : Type*} [Fintype S] (π : S → ℝ)
    (hπ : FiniteDecision.Probability π) (s : S) (best worst : ℝ) :
    (∑ t, π t * (if t = s then best else worst)) = π s * best + (1-π s) * worst := by
  have he (t : S) : (if t = s then best else worst) =
      worst + (if t = s then best - worst else 0) := by split_ifs <;> ring
  simp_rw [he, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ.2, one_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The entry's finite-state mixture indifference identifies each state
probability. Only the stated indifference is held; evaluating the entire
best-on-state act and solving for its probability are proved. -/
theorem mixture_probability {S : Type*} [Fintype S] (π elicited : S → ℝ)
    (hπ : FiniteDecision.Probability π) (best worst : ℝ) (gap : worst < best)
    (indifferent : ∀ s, (∑ t, π t * (if t = s then best else worst)) =
      elicited s * best + (1 - elicited s) * worst) : π = elicited := by
  funext s
  have h := indifferent s
  rw [state_bet_expectation π hπ s] at h
  nlinarith

/-- Two state-independent representations of the same mixture elicitation
have the same probabilities and hence the same probabilities of every
finite event, even before normalizing their distinct utility anchors. -/
theorem mixture_state_uniqueness {S : Type*} [Fintype S] (π ρ elicited : S → ℝ)
    (hπ : FiniteDecision.Probability π) (hρ : FiniteDecision.Probability ρ)
    (best worst best' worst' : ℝ) (gap : worst < best) (gap' : worst' < best')
    (indiff : ∀ s, (∑ t, π t * (if t = s then best else worst)) =
      elicited s * best + (1 - elicited s) * worst)
    (indiff' : ∀ s, (∑ t, ρ t * (if t = s then best' else worst')) =
      elicited s * best' + (1 - elicited s) * worst') :
    π = ρ ∧ ∀ event : Finset S, (∑ s ∈ event, π s) = ∑ s ∈ event, ρ s := by
  have he := (mixture_probability π elicited hπ best worst gap indiff).trans
    (mixture_probability ρ elicited hρ best' worst' gap' indiff').symm
  exact ⟨he, fun _ ↦ by rw [he]⟩

/-- An incomplete battery that tests all three options, but never compares
0 with 2: menus {0,1} and {1,2}, recording respectively 0 and 2. -/
def incompleteMenu : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]

/-- The two recorded winners in the explicit incomplete battery. -/
def incompleteWinner : Fin 2 → Fin 3 := ![0, 2]

/-- Both explicit winners belong to their tested menus. -/
theorem incomplete_valid (m : Fin 2) : incompleteWinner m ∈ incompleteMenu m := by
  fin_cases m <;> norm_num [incompleteWinner, incompleteMenu]

/-- Two different complete orders give exactly the same fixed-priority
winners on the explicit battery, although every option is tested. Thus
finite incomplete observations do not supply ordinal uniqueness. -/
theorem incomplete_battery :
    ∃ u v : Fin 3 → ℝ,
      (∀ m, letI : Nonempty {i // i ∈ incompleteMenu m} := ⟨⟨_, incomplete_valid m⟩⟩
        Quantal.winner (fun i : {i // i ∈ incompleteMenu m} ↦ u i.val) =
          ⟨incompleteWinner m, incomplete_valid m⟩) ∧
      (∀ m, letI : Nonempty {i // i ∈ incompleteMenu m} := ⟨⟨_, incomplete_valid m⟩⟩
        Quantal.winner (fun i : {i // i ∈ incompleteMenu m} ↦ v i.val) =
          ⟨incompleteWinner m, incomplete_valid m⟩) ∧ u 2 < u 0 ∧ v 0 < v 2 := by
  refine ⟨![2, 0, 1], ![1, 0, 2], ?_, ?_, by norm_num, by norm_num⟩
  all_goals
    intro m
    apply (FiniteOrder.winner_iff _ _ (incomplete_valid m) _).mpr
    fin_cases m <;> constructor
    all_goals intro j hj
    all_goals fin_cases j <;> norm_num [incompleteMenu, incompleteWinner] at *
end
end MindFormal.RevealedChoice
