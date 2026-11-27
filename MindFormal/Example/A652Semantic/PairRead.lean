import MindFormal.Tools.A652Semantic.GroupedEpisodes
import MindFormal.Example.A617Judgment.EpisodeVectorQueryMap

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Uniform four-port read margins. Every term of the full pool is retained.
The bank approximation used here will be supplied by finite acquisition. -/
namespace MindFormal.A652Semantic
noncomputable section
open Set A617Judgment
open scoped BigOperators

def readSigma : ℝ := 1000000
def readOffset : ℝ := 1 / (1024 * readSigma)
def readBar (A : ℝ) : ℝ := A / (64 * readSigma)
def display (S : Finset (Fin 4)) (i : Fin 4) : ℝ := if i ∈ S then readSigma else 0
def represented (S : Finset (Fin 4)) (i : Fin 4) : Prop :=
  ∃ j ∈ S, i.val / 2 = j.val / 2

theorem pair_read_margins (S : Finset (Fin 4)) (hS : S.card ≤ 3)
    (A : ℝ) (hA : (3/8 : ℝ) ≤ A) (hA1 : A ≤ 1)
    (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, G i j ≤ 2)
    (hgap : ∀ i j, |G i j-A*pairProjection i j| ≤ 1/10000)
    (z : Fin 4 → ℝ)
    (hfix : VectorQuery.field readSigma readOffset G (display S) z = z)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1-readOffset) :
    (∀ i, represented S i → 5*readBar A/4 ≤ z i) ∧
    (∀ i, ¬represented S i → z i ≤ readBar A/4) := by
  classical
  have hg : 0 < readOffset := by norm_num [readOffset, readSigma]
  have hσ : 0 < readSigma := by norm_num [readSigma]
  have hA0 : 0 ≤ A := by linarith
  have hz1 (i : Fin 4) : z i ≤ 1 := by linarith [(hz i).2]
  let r : Fin 4 → ℝ := fun i ↦ ∑ j, G i j*z j
  have hr0 (i : Fin 4) : 0 ≤ r i := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hG i j) (hz j).1
  have hr2 (i : Fin 4) : r i ≤ 2 := by
    apply (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_of_le_one_right (hG i j) (hz1 j)).trans
    exact hrow i
  let raw := fun i ↦ display S i+r i
  have hraw (i : Fin 4) : 0 ≤ raw i := by
    dsimp [raw, display]; split_ifs <;> linarith [hr0 i]
  let D := readSigma+∑ i, raw i
  have hDσ : readSigma ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hraw i)
  have hD : 0 < D := hσ.trans_le hDσ
  have hsum : (∑ i : Fin 4, display S i) = S.card*readSigma := by
    simp [display, Finset.sum_ite_mem]
  have hDmax : D ≤ 4250000 := by
    have hSc : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
    have hrs : (∑ i : Fin 4, r i) ≤ 8 := by
      have hh := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hr2 i
      norm_num at hh
      exact hh
    dsimp [D, raw]
    rw [Finset.sum_add_distrib, hsum]
    norm_num only [readSigma] at *
    linarith
  have heq (i : Fin 4) : z i = max (raw i/D-readOffset) 0 := by
    have he := congrFun hfix i
    have hraw' : VectorQuery.raw G (display S) z = raw := by
      funext j
      exact max_eq_left (hraw j)
    simpa only [VectorQuery.field, hraw', normalizedTarget, pool, D] using he.symm
  have hsmall (i : Fin 4) (hi : i ∉ S) : z i ≤ 2/readSigma := by
    rw [heq]
    apply max_le _ (by positivity)
    have hri : raw i = r i := by simp [raw, display, hi]
    rw [hri]
    have hh : r i/D ≤ 2/readSigma :=
      div_le_div₀ (by norm_num : (0:ℝ) ≤ 2) (hr2 i) hσ hDσ
    linarith
  have hcue (j : Fin 4) (hj : j ∈ S) : (7/32 : ℝ) ≤ z j := by
    have hrawj : readSigma ≤ raw j := by simp [raw, display, hj, hr0 j]
    have hdose : (4/17 : ℝ) ≤ raw j/D := by
      apply (le_div_iff₀ hD).mpr
      norm_num only [readSigma] at hrawj
      linarith
    have hx := le_max_left (raw j/D-readOffset) 0
    rw [← heq] at hx
    norm_num only [readOffset, readSigma] at hx
    linarith
  constructor
  · intro i hi
    obtain ⟨j,hj,hpair⟩ := hi
    by_cases hiS : i ∈ S
    · have hc := hcue i hiS
      dsimp [readBar, readSigma]
      linarith
    · have hbank : 15*A/32 ≤ G i j := by
        have hh := (abs_le.mp (hgap i j)).1
        simp only [pairProjection, ite_eq_left hpair] at hh
        linarith
      have hterm : 105*A/1024 ≤ r i := by
        have hmul := mul_le_mul hbank (hcue j hj) (by norm_num : (0:ℝ) ≤ 7/32)
          (hG i j)
        have hsingle : G i j*z j ≤ r i :=
          Finset.single_le_sum (fun k _ ↦ mul_nonneg (hG i k) (hz k).1)
            (Finset.mem_univ j)
        nlinarith
      have hcoef : 0 ≤ 5*readBar A/4+readOffset := by
        dsimp [readBar, readOffset, readSigma]; positivity
      have hprod := mul_le_mul_of_nonneg_left hDmax hcoef
      have hlow : 5*readBar A/4 ≤ raw i/D-readOffset := by
        apply (le_sub_iff_add_le).mpr
        apply (le_div_iff₀ hD).mpr
        have hri : raw i = r i := by simp [raw, display, hiS]
        rw [hri]
        dsimp [readBar, readOffset, readSigma] at hprod ⊢
        nlinarith
      exact hlow.trans (by rw [heq]; exact le_max_left _ _)
  · intro i hi
    have hiS : i ∉ S := by
      intro hh
      exact hi ⟨i,hh,rfl⟩
    have ht (j : Fin 4) : G i j*z j ≤ 1/10000+G i j*(2/readSigma) := by
      by_cases hj : j ∈ S
      · have hpair : i.val/2 ≠ j.val/2 := fun he ↦ hi ⟨j,hj,he⟩
        have hgij := (abs_le.mp (hgap i j)).2
        simp only [pairProjection, ite_eq_right hpair, mul_zero, sub_zero] at hgij
        have hh := mul_le_of_le_one_right (hG i j) (hz1 j)
        have hp : 0 ≤ G i j*(2/readSigma) :=
          mul_nonneg (hG i j) (by positivity)
        linarith
      · exact (mul_le_mul_of_nonneg_left (hsmall j hj) (hG i j)).trans
          (le_add_of_nonneg_left (by norm_num))
    have hrsmall : r i ≤ 4/10000+4/readSigma := by
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ ht j
      have hp := mul_le_mul_of_nonneg_right (hrow i)
        (show 0 ≤ 2/readSigma by positivity)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at hs
      dsimp [r] at *
      norm_num only [readSigma] at hp hs ⊢
      nlinarith
    have hrbound : raw i/D ≤ (4/10000+4/readSigma)/readSigma := by
      have hri : raw i = r i := by simp [raw, display, hiS]
      rw [hri]
      exact div_le_div₀ (by positivity : 0 ≤ 4/10000+4/readSigma) hrsmall hσ hDσ
    rw [heq]
    apply max_le _ (by dsimp [readBar, readSigma]; positivity)
    dsimp [readBar, readOffset, readSigma] at hrbound ⊢
    linarith

theorem pair_read_robust (S : Finset (Fin 4)) (hS : S.card ≤ 3)
    (A : ℝ) (hA : (3/8 : ℝ) ≤ A) (hA1 : A ≤ 1)
    (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, G i j ≤ 2)
    (hgap : ∀ i j, |G i j-A*pairProjection i j| ≤ 1/10000)
    (z : Fin 4 → ℝ)
    (hfix : VectorQuery.field readSigma readOffset G (display S) z = z)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1-readOffset)
    (x : Fin 4 → ℝ) (hx : ∀ i, |x i-z i| < readBar A/4) :
    ∀ i, readBar A < x i ↔ represented S i := by
  obtain ⟨hon,hoff⟩ := pair_read_margins S hS A hA hA1 G hG hrow hgap z hfix hz
  have hα : 0 < readBar A := by dsimp [readBar, readSigma]; linarith
  intro i
  constructor
  · intro hi
    by_contra hn
    have h := hoff i hn
    have he := (abs_lt.mp (hx i)).2
    linarith
  · intro hi
    have h := hon i hi
    have he := (abs_lt.mp (hx i)).1
    linarith

theorem pair_read_robust_ge (S : Finset (Fin 4)) (hS : S.card ≤ 3)
    (A : ℝ) (hA : (3/8 : ℝ) ≤ A) (hA1 : A ≤ 1)
    (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (hrow : ∀ i, ∑ j, G i j ≤ 2)
    (hgap : ∀ i j, |G i j-A*pairProjection i j| ≤ 1/10000)
    (z : Fin 4 → ℝ)
    (hfix : VectorQuery.field readSigma readOffset G (display S) z = z)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1-readOffset)
    (x : Fin 4 → ℝ) (hx : ∀ i, |x i-z i| < readBar A/4) :
    ∀ i, readBar A ≤ x i ↔ represented S i := by
  obtain ⟨hon,hoff⟩ := pair_read_margins S hS A hA hA1 G hG hrow hgap z hfix hz
  have hα : 0 < readBar A := by dsimp [readBar,readSigma]; linarith
  intro i
  constructor
  · intro hi
    by_contra hn
    have he := (abs_lt.mp (hx i)).2
    linarith [hoff i hn]
  · intro hi
    have he := (abs_lt.mp (hx i)).1
    linarith [hon i hi]

end
end MindFormal.A652Semantic
