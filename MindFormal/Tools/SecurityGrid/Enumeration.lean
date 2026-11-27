import MindFormal.Tools.SecurityGrid.Finite
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.Security
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Count vectors for `m+1` actions and denominator `Q`, including the
last remainder coordinate. Every coordinate is nonnegative by its type. -/
abbrev Grid (m Q : ℕ) := {c : Fin (m + 1) → ℕ // ∑ i, c i = Q}

instance gridFintype (m Q : ℕ) : Fintype (Grid m Q) :=
  Fintype.ofEquiv (Sym (Fin (m + 1)) Q) (Sym.equivNatSumOfFintype _ _)

/-- SD29's candidate count, including the one-action case. -/
theorem grid_card (m Q : ℕ) : Fintype.card (Grid m Q) = (Q+m).choose m := by
  rw [← Fintype.card_congr (Sym.equivNatSumOfFintype (Fin (m + 1)) Q),Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  have he : m+1+Q-1 = Q+m := by omega
  rw [he,← Nat.choose_symm (show Q ≤ Q+m by omega)]
  congr 1
  omega

def gridMixture {m Q : ℕ} (g : Grid m Q) : Fin (m + 1) → ℝ := fun i ↦ g.val i / (Q : ℝ)

theorem grid_probability {m Q : ℕ} (g : Grid m Q) (hQ : 1 ≤ Q) :
    FiniteDecision.Probability (gridMixture g) := by
  have hq : (Q : ℝ) ≠ 0 := by exact_mod_cast (show Q ≠ 0 by omega)
  exact ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),by
    simp only [gridMixture,← Finset.sum_div,← Nat.cast_sum,g.property,div_self hq]⟩

def roundedCounts {m : ℕ} (Q : ℕ) (p : Fin (m + 1) → ℝ) : Fin (m + 1) → ℕ :=
  Fin.lastCases (Q - ∑ i : Fin m, ⌊(Q : ℝ)*p i.castSucc⌋₊)
    (fun i ↦ ⌊(Q : ℝ)*p i.castSucc⌋₊)

theorem floor_sum_le {m Q : ℕ} (p : Fin (m + 1) → ℝ)
    (hp : FiniteDecision.Probability p) :
    (∑ i : Fin m, ⌊(Q : ℝ)*p i.castSucc⌋₊) ≤ Q := by
  have h : ((∑ i : Fin m, ⌊(Q : ℝ)*p i.castSucc⌋₊) : ℝ) ≤ (Q : ℝ) := by
    calc
      _ = ∑ i : Fin m, (⌊(Q : ℝ)*p i.castSucc⌋₊ : ℝ) := by rfl
      _ ≤ ∑ i : Fin m, (Q : ℝ)*p i.castSucc := Finset.sum_le_sum fun i _ ↦
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp.1 _))
      _ ≤ (Q : ℝ) := by
        rw [← Finset.mul_sum]
        have hs := hp.2
        rw [Fin.sum_univ_castSucc] at hs
        have hl := hp.1 (Fin.last m)
        calc
          _ ≤ (Q : ℝ)*1 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q)
          _ = _ := mul_one _
  exact_mod_cast h

def roundedGrid {m : ℕ} (Q : ℕ) (p : Fin (m + 1) → ℝ)
    (hp : FiniteDecision.Probability p) : Grid m Q :=
  ⟨roundedCounts Q p,by
    have hs := floor_sum_le (Q := Q) p hp
    simp only [Fin.sum_univ_castSucc,roundedCounts,Fin.lastCases_castSucc,Fin.lastCases_last]
    omega⟩

/-- SD29's prescribed rounding: round down the first `m` coordinates,
give all remaining mass to the last, and pay TV at most `m/Q`. -/
theorem rounding_tv {m Q : ℕ} (p : Fin (m + 1) → ℝ)
    (hp : FiniteDecision.Probability p) (hQ : 1 ≤ Q) :
    tv (gridMixture (roundedGrid Q p hp)) p ≤ (m : ℝ)/(Q : ℝ) := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  let g := roundedGrid Q p hp
  let r := gridMixture g
  have hr := grid_probability g hQ
  have first (i : Fin m) : 0 ≤ p i.castSucc-r i.castSucc ∧
      p i.castSucc-r i.castSucc ≤ 1/(Q : ℝ) := by
    simp only [r,gridMixture,g,roundedGrid,roundedCounts,Fin.lastCases_castSucc]
    have hf := Nat.floor_le (mul_nonneg hq.le (hp.1 i.castSucc))
    have hg := Nat.lt_floor_add_one ((Q : ℝ)*p i.castSucc)
    constructor
    · exact sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa [mul_comm] using hf))
    · apply (le_div_iff₀ hq).mpr
      have he : ((⌊(Q : ℝ)*p i.castSucc⌋₊ : ℝ)/(Q : ℝ))*(Q : ℝ) =
          (⌊(Q : ℝ)*p i.castSucc⌋₊ : ℝ) := div_mul_cancel₀ _ hq.ne'
      nlinarith
  have hs : r (Fin.last m)-p (Fin.last m) =
      ∑ i : Fin m, (p i.castSucc-r i.castSucc) := by
    have hps := hp.2
    have hrs := hr.2
    rw [Fin.sum_univ_castSucc] at hps hrs
    rw [Finset.sum_sub_distrib]
    linarith
  have hl : 0 ≤ r (Fin.last m)-p (Fin.last m) := by
    rw [hs]
    exact Finset.sum_nonneg fun i _ ↦ (first i).1
  change (∑ i, |r i-p i|)/2 ≤ (m : ℝ)/(Q : ℝ)
  rw [Fin.sum_univ_castSucc,abs_of_nonneg hl]
  have he : (∑ i : Fin m, |r i.castSucc-p i.castSucc|) =
      ∑ i : Fin m, (p i.castSucc-r i.castSucc) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_of_nonpos (by linarith [(first i).1])]
    ring
  rw [he,hs]
  have hb : (∑ i : Fin m, (p i.castSucc-r i.castSucc)) ≤
      (m : ℝ)/(Q : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin m, 1/(Q : ℝ) := Finset.sum_le_sum fun i _ ↦ (first i).2
      _ = _ := by simp; ring
  linarith

theorem grid_nonempty (m Q : ℕ) : Nonempty (Grid m Q) :=
  ⟨⟨Fin.lastCases Q (fun _ ↦ 0),by simp [Fin.sum_univ_castSucc]⟩⟩

theorem enumeration_exists {m Q : ℕ} {B : Type*} [Fintype B] [Nonempty B]
    (pay : Fin (m + 1) → B → ℝ) :
    ∃ g : Grid m Q, ∀ h : Grid m Q,
      worst pay (gridMixture h) ≤ worst pay (gridMixture g) := by
  let := grid_nonempty m Q
  obtain ⟨g,_,hg⟩ := Finset.exists_max_image Finset.univ
    (fun h : Grid m Q ↦ worst pay (gridMixture h)) Finset.univ_nonempty
  exact ⟨g,fun h ↦ hg h (Finset.mem_univ h)⟩

/-- The output of finite enumeration retaining the largest column
minimum, with any fixed resolution of ties. Not a native controller. -/
def enumerated {m Q : ℕ} {B : Type*} [Fintype B] [Nonempty B]
    (pay : Fin (m + 1) → B → ℝ) : Grid m Q := (enumeration_exists pay).choose

/-- SD29: the enumerated winner loses at most `R*m/Q` on the supplied
exact table. Real tables satisfy the same bound; rational tables permit
exact finite arithmetic in a separately constructed implementation. -/
theorem enumeration_security {m Q : ℕ} {B : Type*} [Fintype B] [Nonempty B]
    (pay : Fin (m + 1) → B → ℝ) (hQ : 1 ≤ Q) (R : ℝ) (hR : 0 ≤ R)
    (oscillation : ∀ b a c, |pay a b - pay c b| ≤ R) :
    value pay - R*((m : ℝ)/(Q : ℝ)) ≤ worst pay (gridMixture (enumerated (Q := Q) pay)) := by
  let p := optimizer pay
  let g := roundedGrid Q p (optimizer_probability pay)
  have hg := grid_probability g hQ
  have ht := rounding_tv p (optimizer_probability pay) hQ
  have he : value pay - R*((m : ℝ)/(Q : ℝ)) ≤ worst pay (gridMixture g) :=
    (le_worst_iff _ _ _).mpr fun b ↦ by
      have hb := mean_tv (gridMixture g) p (fun a ↦ pay a b) hg
        (optimizer_probability pay) R (oscillation b)
      have hw := worst_le pay p b
      have hr := mul_le_mul_of_nonneg_left ht hR
      change |column pay (gridMixture g) b-column pay p b| ≤ R*tv (gridMixture g) p at hb
      change value pay ≤ column pay p b at hw
      have hl := (abs_le.mp hb).1
      linarith
  exact he.trans ((enumeration_exists pay).choose_spec g)

/-- The entire SD29 finite mathematical test: exact candidate count,
the prescribed TV rounding for every distribution, a normalized grid
winner that dominates all candidates, and its security-defect bound. -/
theorem grid_security {m Q : ℕ} {B : Type*} [Fintype B] [Nonempty B]
    (pay : Fin (m + 1) → B → ℝ) (hQ : 1 ≤ Q) (R : ℝ) (hR : 0 ≤ R)
    (oscillation : ∀ b a c, |pay a b - pay c b| ≤ R) :
    Fintype.card (Grid m Q) = (Q+m).choose m ∧
      (∀ (p : Fin (m + 1) → ℝ) (hp : FiniteDecision.Probability p),
        FiniteDecision.Probability (gridMixture (roundedGrid Q p hp)) ∧
        tv (gridMixture (roundedGrid Q p hp)) p ≤ (m : ℝ)/(Q : ℝ)) ∧
      FiniteDecision.Probability (gridMixture (enumerated (Q := Q) pay)) ∧
      (∀ g : Grid m Q, worst pay (gridMixture g) ≤
        worst pay (gridMixture (enumerated (Q := Q) pay))) ∧
      value pay - R*((m : ℝ)/(Q : ℝ)) ≤
        worst pay (gridMixture (enumerated (Q := Q) pay)) :=
  ⟨grid_card m Q,fun p hp ↦ ⟨grid_probability _ hQ,rounding_tv p hp hQ⟩,
    grid_probability _ hQ,(enumeration_exists pay).choose_spec,
    enumeration_security pay hQ R hR oscillation⟩

end
end MindFormal.Security
