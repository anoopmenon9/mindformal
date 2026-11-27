import Mathlib
set_option linter.style.header false

/-! Afriat's finite inequalities from scratch. Ranking observations by the
number of observations they reveal weakly worse replaces an explicit graph
condensation and topological sort. No rationalization axiom is imported. -/
namespace MindFormal.Afriat
noncomputable section
open Set
open scoped BigOperators
variable {I : Type*} [Fintype I]
attribute [local instance] Classical.propDecidable

def Reach (d : I → I → ℝ) := Relation.ReflTransGen (fun i j ↦ d i j ≤ 0)
def GARP (d : I → I → ℝ) : Prop := ∀ i j, Reach d i j → 0 ≤ d j i
def Feasible (d : I → I → ℝ) : Prop :=
  ∃ u m : I → ℝ, (∀ i, 0 < m i) ∧ ∀ i j, u j ≤ u i + m i * d i j
def lower (d : I → I → ℝ) (i : I) : Finset I := Finset.univ.filter (Reach d i)
def rank (d : I → I → ℝ) (i : I) : ℕ := (lower d i).card

/-- A revealed edge weakly lowers the rank. -/
theorem rank_le {d : I → I → ℝ} {i j : I} (h : d i j ≤ 0) : rank d j ≤ rank d i := by
  apply Finset.card_le_card
  intro k hk
  simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact (show Reach d i j from Relation.ReflTransGen.single h).trans hk

/-- Under GARP, strict affordability strictly lowers rank. -/
theorem rank_lt {d : I → I → ℝ} (hg : GARP d) {i j : I} (h : d i j < 0) :
    rank d j < rank d i := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (show Reach d i j from Relation.ReflTransGen.single h.le).trans hk
  · intro he
    have hi : i ∈ lower d i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    rw [← he] at hi
    have hh : Reach d j i := (Finset.mem_filter.mp hi).2
    exact (not_le_of_gt h) (hg j i hh)

omit [Fintype I] in
/-- Feasible multipliers propagate weak utility order along every
revealed path and exclude strict reverse affordability. -/
theorem feasible_garp {d : I → I → ℝ} (h : Feasible d) : GARP d := by
  obtain ⟨u, m, hm, hu⟩ := h
  intro i j hij
  have hpath : u j ≤ u i := by
    induction hij using Relation.ReflTransGen.head_induction_on with
    | refl => exact le_rfl
    | @head a c hed _ ih =>
      exact ih.trans ((hu a c).trans (by nlinarith [hm a]))
  have hj := hu j i
  by_contra hn
  have hd : m j * d j i < 0 := mul_neg_of_pos_of_neg (hm j) (lt_of_not_ge hn)
  linarith

omit [Fintype I] in
/-- Construct positive multipliers from GARP. The finite positive minimum
and finite negative maximum pay every inequality, including ties and the
degenerate matrix with no positive expenditure differences. -/
theorem garp_feasible [Finite I] {d : I → I → ℝ} (hg : GARP d) : Feasible d := by
  let : Fintype I := Fintype.ofFinite I
  classical
  by_cases hp : ∃ i j, 0 < d i j
  · let S : Finset (I × I) := Finset.univ.filter (fun p ↦ 0 < d p.1 p.2)
    have hS : S.Nonempty := by
      obtain ⟨i,j,hij⟩ := hp
      exact ⟨(i,j), by simp [S, hij]⟩
    let δ := S.inf' hS (fun p ↦ d p.1 p.2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hS).mpr (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    have hδle {i j} (h : 0 < d i j) : δ ≤ d i j :=
      Finset.inf'_le (fun p : I × I ↦ d p.1 p.2) (show (i,j) ∈ S from by simp [S,h])
    let M : ℝ := ∑ p : I × I, |d p.1 p.2|
    have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    have hneg (i j) : -M ≤ d i j := by
      have h := Finset.single_le_sum (fun p _ ↦ abs_nonneg (d p.1 p.2))
        (Finset.mem_univ (i,j))
      have hh := neg_abs_le (d i j)
      dsimp [M] at h ⊢
      linarith
    let R := 2 + M / δ
    have hR : 1 ≤ R := by
      have := div_nonneg hM hδ.le
      dsimp [R]
      linarith
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hRδ : M ≤ (R - 1) * δ := by
      dsimp [R]
      field_simp
      nlinarith
    let e (i : I) := Fintype.card I - rank d i
    let a (i : I) : ℝ := R ^ e i
    have ha (i) : 0 < a i := pow_pos hR0 _
    refine ⟨fun i ↦ -a i, fun i ↦ a i / δ, fun i ↦ div_pos (ha i) hδ, ?_⟩
    intro i j
    by_cases hd : 0 < d i j
    · have hm : a i ≤ a i / δ * d i j := by
        have := mul_le_mul_of_nonneg_left (hδle hd) (div_pos (ha i) hδ).le
        simpa [div_mul_cancel₀ _ hδ.ne'] using this
      linarith [ha j]
    · by_cases hz : d i j = 0
      · have he : e i ≤ e j := Nat.sub_le_sub_left (rank_le (le_of_not_gt hd)) _
        have hpw : a i ≤ a j := pow_le_pow_right₀ hR he
        simp only [hz, mul_zero, add_zero]
        linarith
      · have hlt : d i j < 0 := lt_of_le_of_ne (le_of_not_gt hd) hz
        have hr := rank_lt hg hlt
        have hcap : rank d i ≤ Fintype.card I := Finset.card_le_card (Finset.filter_subset _ _)
        have he : e i + 1 ≤ e j := by dsimp [e]; omega
        have hpw : a i * R ≤ a j := by
          simpa only [a, pow_succ] using pow_le_pow_right₀ hR he
        have hd' : a i / δ * (-M) ≤ a i / δ * d i j :=
          mul_le_mul_of_nonneg_left (hneg i j) (div_pos (ha i) hδ).le
        have hcost : a i / δ * M ≤ a i * (R - 1) := by
          have hm := (div_le_iff₀ hδ).mpr hRδ
          have hmul := mul_le_mul_of_nonneg_left hm (ha i).le
          convert hmul using 1
          ring
        nlinarith
  · refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ one_pos, fun i j ↦ ?_⟩
    have hji : d j i ≤ 0 := le_of_not_gt (fun h ↦ hp ⟨j,i,h⟩)
    have hij := hg j i (Relation.ReflTransGen.single hji)
    simpa using hij

omit [Fintype I] in
/-- RP1.8: GARP is equivalent to the complete finite Afriat inequalities. -/
theorem garp_iff_feasible [Finite I] (d : I → I → ℝ) : GARP d ↔ Feasible d :=
  ⟨garp_feasible, feasible_garp⟩

end
end MindFormal.Afriat
