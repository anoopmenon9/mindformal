import MindFormal.Chapters.Ch13.DescribedComposition
import Mathlib.Analysis.Convex.Jensen
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.DescribedChoice
noncomputable section
open Set
open scoped BigOperators

def splitCharge (x g W χ : ℝ) (m : ℕ) : ℝ :=
  W/χ*(max (x-g) 0-(m : ℝ)*max (x/(m : ℝ)-g) 0)

/-- PI5b.4 on every clipped branch, with strict loss exactly when the
single source is active and the split is nontrivial. The algebraic zero
floor control is displayed separately from the admitted positive floor. -/
theorem fragmentation (x g W χ : ℝ) (m : ℕ) (hm : 1 ≤ m)
    (hg : 0 < g) (hW : 0 < W) (hχ : 0 < χ) :
    (m : ℝ)*max (x/(m : ℝ)-g) 0=max (x-(m : ℝ)*g) 0 ∧
    0 ≤ splitCharge x g W χ m ∧
    (0 < splitCharge x g W χ m ↔ 1 < m ∧ g < x) ∧
    ((m : ℝ)*g < x → splitCharge x g W χ m=W/χ*((m : ℝ)-1)*g) ∧
    splitCharge x 0 W χ m=0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he (g : ℝ) : (m : ℝ)*max (x/(m : ℝ)-g) 0=max (x-(m : ℝ)*g) 0 := by
    rw [mul_max_of_nonneg _ _ hm0.le]
    congr 1
    · field_simp
    · ring
  have hfactor : 0 < W/χ := div_pos hW hχ
  have hmono : max (x-(m : ℝ)*g) 0 ≤ max (x-g) 0 :=
    max_le_max (by nlinarith) le_rfl
  have hnon : 0 ≤ splitCharge x g W χ m := by
    unfold splitCharge
    rw [he g]
    exact mul_nonneg hfactor.le (sub_nonneg.mpr hmono)
  refine ⟨he g,hnon,?_,?_,?_⟩
  · rw [splitCharge,he g,mul_pos_iff_of_pos_left hfactor,sub_pos]
    constructor
    · intro hh
      have hactive : g < x := by
        by_contra hn
        rw [max_eq_right (by linarith : x-g ≤ 0)] at hh
        exact (not_lt_of_ge (le_max_right _ _)) hh
      have hsplit : 1 < m := by
        by_contra hn
        have hm' : m=1 := by omega
        simp [hm'] at hh
      exact ⟨hsplit,hactive⟩
    · rintro ⟨hm',hx⟩
      rw [max_eq_left (by linarith : 0 ≤ x-g)]
      apply max_lt
      · have hm' : (1 : ℝ) < m := by exact_mod_cast hm'
        nlinarith
      · linarith
  · intro hx
    unfold splitCharge
    rw [he g,max_eq_left (by nlinarith : 0 ≤ x-g),max_eq_left (by linarith : 0 ≤ x-(m : ℝ)*g)]
    ring
  · unfold splitCharge
    rw [he 0]
    simp

/-- PI5b.6 keeps the actual composition weight, including its intersection
with the probability simplex. No equal-weight specialization is required. -/
theorem shortfall_interval (G L F1 F2 ρ : ℝ) (hGL : 0 < G+L) :
    (-F1+ρ*G-(1-ρ)*L < 0 ∧ -F2+(1-ρ)*G-ρ*L < 0) ↔
      (G-F2)/(G+L) < ρ ∧ ρ < (L+F1)/(G+L) := by
  rw [div_lt_iff₀ hGL,lt_div_iff₀ hGL]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> nlinarith

/-- Strict concavity gives positive flattening only for an actual
mean-preserving finite spread, with positive mass away from its mean. -/
theorem owned_spread {K : Type*} [Fintype K] (loss : ℝ → ℝ)
    (weight deduction : K → ℝ) (mean : ℝ)
    (hw : ∀ k, 0 ≤ weight k) (hsum : ∑ k,weight k=1)
    (hd : ∀ k, 0 ≤ deduction k) (hmean : ∑ k,weight k*deduction k=mean)
    (hspread : ∃ k, weight k ≠ 0 ∧ deduction k ≠ mean)
    (hconcave : StrictConcaveOn ℝ (Ici (0 : ℝ)) loss) :
    0 < loss mean-∑ k,weight k*loss (deduction k) := by
  have hj := hconcave.lt_map_sum_iff_of_nonneg' (t := Finset.univ) (w := weight) (p := deduction)
    (fun k _ ↦ hw k) (by simpa using hsum) (fun k _ ↦ hd k)
  simp only [smul_eq_mul,hmean,Finset.mem_univ,true_and] at hj
  exact sub_pos.mpr (hj.mpr hspread)

/-- The explicit positive loss-branch flattening in PI5b.10. Distinct
gain/loss curves are never merged, and every denominator is verified. -/
theorem owned_two_point (A P D l h : ℝ) (hA : 0 < A) (hP : 0 < P)
    (hD : 0 < D) (hh : 0 < h) (hl : h ≤ l) :
    let loss := fun x ↦ A*x/(P+D*x)
    let J := A*P*D*h^2/((P+D*l)*((P+D*l)^2-D^2*h^2))
    loss l-(loss (l-h)+loss (l+h))/2=J ∧ 0 < J := by
  intro loss J
  have hlpos : 0 < l := hh.trans_le hl
  have hl0 : 0 ≤ l-h := sub_nonneg.mpr hl
  have hlp : 0 < P+D*(l-h) := by positivity
  have hrp : 0 < P+D*(l+h) := by positivity
  have hmp : 0 < P+D*l := by nlinarith
  have hden : 0 < (P+D*l)^2-D^2*h^2 := by nlinarith [mul_pos hlp hrp]
  constructor
  · dsimp [loss,J]
    rw [show (P+D*l)^2-D^2*h^2=(P+D*(l-h))*(P+D*(l+h)) by ring]
    field_simp [ne_of_gt hlp,ne_of_gt hrp,ne_of_gt hmp]
    ring
  · dsimp [J]
    positivity

end
end MindFormal.DescribedChoice
