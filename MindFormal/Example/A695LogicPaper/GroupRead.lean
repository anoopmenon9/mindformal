import MindFormal.Tools.A695LogicPaper.GroupedEpisodes
import MindFormal.Example.A617Judgment.EpisodeVectorQueryMap

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open Set A617Judgment
open scoped BigOperators
variable {G J : ℕ} [NeZero G] [NeZero J]

def display (σ : ℝ) (S : Finset (Port G J)) (i : Port G J) : ℝ :=
  if i ∈ S then σ else 0

def represented (S : Finset (Port G J)) (i : Port G J) : Prop :=
  ∃ j ∈ S,groupIndex i=groupIndex j

def bar (A σ : ℝ) (m : ℕ) : ℝ := A/(2*(J:ℝ)*σ*(1+m:ℝ)^2)

omit [NeZero G] [NeZero J] in
theorem display_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (S : Finset (Port G J)) :
    ∀ i,0 ≤ display σ S i := by
  intro i
  unfold display
  split_ifs <;> simp_all

omit [NeZero G] [NeZero J] in
theorem display_le {σ : ℝ} (hσ : 0 ≤ σ) (S : Finset (Port G J)) :
    ∀ i,display σ S i ≤ σ := by
  intro i
  unfold display
  split_ifs <;> simp_all

omit [NeZero G] in
/-- A full-pool read for an arbitrary finite partition. The error budgets
are sufficient primitive inequalities, not an assumed answer table.
Both presented and unpresented ports are covered, including the empty set. -/
theorem read_margins (S : Finset (Port G J)) (m : ℕ) (hS : S.card ≤ m)
    {A σ g γ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (hg : 0 < g)
    (hγ : 0 ≤ γ) (hbank : γ ≤ A/(32*(J:ℝ)))
    (hpool : 2*(G*J:ℕ) ≤ σ*(1+m:ℝ)/16)
    (hoffset : g ≤ 1/(64*(1+m:ℝ)))
    (hsmall : (G*J:ℕ)*γ+4/σ ≤ bar (J := J) A σ m*σ/8)
    (hgbar : g ≤ bar (J := J) A σ m/32)
    (hbar : bar (J := J) A σ m*(1+m:ℝ) ≤ 1/4)
    (W : Port G J → Port G J → ℝ) (hW : ∀ i j,0 ≤ W i j)
    (hrow : ∀ i,∑ j,W i j ≤ 2)
    (hgap : ∀ i j,|W i j-A*within (G := G) (J := J) i j| ≤ γ)
    (z : Port G J → ℝ)
    (hfix : VectorQuery.field σ g W (display σ S) z=z)
    (hz : ∀ i,0 ≤ z i ∧ z i ≤ 1-g) :
    (∀ i,represented S i → 3*bar (J := J) A σ m/2 ≤ z i) ∧
    (∀ i,¬represented S i → z i ≤ bar (J := J) A σ m/8) := by
  classical
  let s : ℝ := 1+m
  let α : ℝ := bar (J := J) A σ m
  have hs : 0 < s := by dsimp [s]; positivity
  have hJ : 0 < (J:ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hα : 0 < α := by dsimp [α,bar]; positivity
  have hz1 (i : Port G J) : z i ≤ 1 := by linarith [(hz i).2]
  let r : Port G J → ℝ := fun i ↦ ∑ j,W i j*z j
  have hr0 (i : Port G J) : 0 ≤ r i :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW i j) (hz j).1
  have hr2 (i : Port G J) : r i ≤ 2 :=
    (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      mul_le_of_le_one_right (hW i j) (hz1 j)).trans (hrow i)
  let raw := fun i ↦ display σ S i+r i
  have hraw (i : Port G J) : 0 ≤ raw i := by
    dsimp [raw,display]; split_ifs <;> linarith [hr0 i]
  let D := σ+∑ i,raw i
  have hDσ : σ ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hraw i)
  have hD : 0 < D := hσ.trans_le hDσ
  have hDmax : D ≤ 17*σ*s/16 := by
    have hSc : (S.card:ℝ) ≤ m := by exact_mod_cast hS
    have hrs : (∑ i,r i) ≤ 2*(G*J:ℕ) := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
        using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hr2 i)
    have hsum : (∑ i,display σ S i)=S.card*σ := by
      simp [display,Finset.sum_ite_mem]
    have hcard := mul_le_mul_of_nonneg_right hSc hσ.le
    dsimp only [D,raw]
    rw [Finset.sum_add_distrib,hsum]
    dsimp only [s] at *
    nlinarith
  have heq (i : Port G J) : z i=max (raw i/D-g) 0 := by
    have he := congrFun hfix i
    have hraw' : VectorQuery.raw W (display σ S) z=raw := by
      funext j
      exact max_eq_left (hraw j)
    simpa only [VectorQuery.field,hraw',normalizedTarget,pool,D] using he.symm
  have hsmallz (i : Port G J) (hi : i ∉ S) : z i ≤ 2/σ := by
    rw [heq]
    apply max_le _ (by positivity)
    have hri : raw i=r i := by simp [raw,display,hi]
    rw [hri]
    have hh := div_le_div₀ (by norm_num : (0:ℝ) ≤ 2) (hr2 i) hσ hDσ
    linarith
  have hcue (i : Port G J) (hi : i ∈ S) : 7/(8*s) ≤ z i := by
    have hri : σ ≤ raw i := by simp [raw,display,hi,hr0 i]
    have hdose : 16/(17*s) ≤ raw i/D := by
      apply (le_div_iff₀ hD).mpr
      have hh := mul_le_mul_of_nonneg_left hDmax (show 0 ≤ 16/(17*s) by positivity)
      have hid : 16/(17*s)*(17*σ*s/16)=σ := by field_simp
      rw [hid] at hh
      exact hh.trans hri
    have hx := le_max_left (raw i/D-g) 0
    rw [← heq] at hx
    have hoff : 16/(17*s)-1/(64*s) ≥ 7/(8*s) := by
      field_simp
      linarith
    change g ≤ 1/(64*s) at hoffset
    linarith
  constructor
  · intro i hi
    obtain ⟨j,hj,hgroup⟩ := hi
    by_cases hiS : i ∈ S
    · have hc := hcue i hiS
      have hb : 3*α/2 ≤ 7/(8*s) := by
        apply (le_div_iff₀ (by positivity : 0 < 8*s)).mpr
        change α*s ≤ 1/4 at hbar
        nlinarith
      exact hb.trans hc
    · have hWij : 31*A/(32*(J:ℝ)) ≤ W i j := by
        have hh := (abs_le.mp (hgap i j)).1
        simp only [within,ite_eq_left hgroup] at hh
        have hid : A*(1/(J:ℝ))-A/(32*(J:ℝ))=31*A/(32*(J:ℝ)) := by ring
        rw [← hid]
        linarith
      have hterm : 217*A/(256*(J:ℝ)*s) ≤ r i := by
        have hh := mul_le_mul hWij (hcue j hj) (by positivity : 0 ≤ 7/(8*s))
          (hW i j)
        have hid : 31*A/(32*(J:ℝ))*(7/(8*s))=217*A/(256*(J:ℝ)*s) := by
          field_simp
          ring
        rw [hid] at hh
        exact hh.trans (Finset.single_le_sum
          (fun k _ ↦ mul_nonneg (hW i k) (hz k).1) (Finset.mem_univ j))
      have hprod : (3*α/2+g)*D ≤ 217*A/(256*(J:ℝ)*s) := by
        have h1 := mul_le_mul_of_nonneg_right
          (show 3*α/2+g ≤ 3*α/2+α/32 by linarith) hD.le
        have h2 := mul_le_mul_of_nonneg_left hDmax
          (show 0 ≤ 3*α/2+α/32 by positivity)
        have hid : (3*α/2+α/32)*(17*σ*s/16)=833*A/(1024*(J:ℝ)*s) := by
          dsimp [α,bar,s]
          field_simp
          ring
        rw [hid] at h2
        have h3 : 833*A/(1024*(J:ℝ)*s) ≤ 217*A/(256*(J:ℝ)*s) := by
          field_simp
          nlinarith
        exact h1.trans (h2.trans h3)
      have hlow : 3*α/2 ≤ raw i/D-g := by
        apply (le_sub_iff_add_le).mpr
        apply (le_div_iff₀ hD).mpr
        have hri : raw i=r i := by simp [raw,display,hiS]
        rw [hri]
        exact hprod.trans hterm
      exact hlow.trans (by rw [heq]; exact le_max_left _ _)
  · intro i hi
    have hiS : i ∉ S := fun hh ↦ hi ⟨i,hh,rfl⟩
    have ht (j : Port G J) : W i j*z j ≤ γ+W i j*(2/σ) := by
      by_cases hj : j ∈ S
      · have hgroup : groupIndex i ≠ groupIndex j := fun he ↦ hi ⟨j,hj,he⟩
        have hh := (abs_le.mp (hgap i j)).2
        simp only [within,ite_eq_right hgroup,mul_zero,sub_zero] at hh
        have hzj := mul_le_of_le_one_right (hW i j) (hz1 j)
        linarith [mul_nonneg (hW i j) (show 0 ≤ 2/σ by positivity)]
      · exact (mul_le_mul_of_nonneg_left (hsmallz j hj) (hW i j)).trans
          (le_add_of_nonneg_left hγ)
    have hrsmall : r i ≤ (G*J:ℕ)*γ+4/σ := by
      have hh := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ ht j
      have hp := mul_le_mul_of_nonneg_right (hrow i) (show 0 ≤ 2/σ by positivity)
      have hid : 2*(2/σ)=4/σ := by ring
      rw [hid] at hp
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul] at hh
      dsimp [r] at *
      linarith
    have hrbound : raw i/D ≤ α/8 := by
      have hri : raw i=r i := by simp [raw,display,hiS]
      rw [hri]
      have hh := div_le_div₀ (by positivity : 0 ≤ (G*J:ℕ)*γ+4/σ) hrsmall hσ hDσ
      have hbudget : ((G*J:ℕ)*γ+4/σ)/σ ≤ α/8 := by
        apply (div_le_iff₀ hσ).mpr
        convert hsmall using 1
        ring
      exact hh.trans hbudget
    rw [heq]
    exact max_le (by linarith) (by positivity)

end
end MindFormal.A695LogicPaper.Grouped
