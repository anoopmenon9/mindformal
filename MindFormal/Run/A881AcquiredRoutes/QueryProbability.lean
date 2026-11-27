import MindFormal.Tools.A881AcquiredRoutes.QueryNoise
import MindFormal.Run.ReceiptTiming.SourceRestriction
import MindFormal.Run.AccessibleOutcome.PrimitiveData
set_option linter.style.header false

/-! The R5 bill selects original activity and relation sources. The live
value innovations are retained in the experiment and incur no query fee. -/
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A881AcquiredRoutes
noncomputable section
open Set MeasureTheory ProbabilityTheory AccessibleOutcome
open scoped NNReal BigOperators

abbrev QuerySource (N : ℕ) := (Fin N × Fin N) ⊕ Fin N

def querySource {N n : ℕ} {T : Type*} : QuerySource N → Noisy N n T
  | .inl ij => .inl ij
  | .inr i => .inr (.inl i)

theorem querySource_injective {N n : ℕ} {T : Type*} :
    Function.Injective (querySource (N := N) (n := n) (T := T)) := by
  intro a b hab
  cases a <;> cases b <;> simp_all [querySource]

def queryRadius {N : ℕ} (bx bW : ℝ) : QuerySource N → ℝ
  | .inl _ => bW
  | .inr _ => bx

def queryFailure (N : ℕ) (H sx sW bx bW ptr : ℝ) : ℝ :=
  min 1 (ptr + 2 * N * Real.exp (-bx ^ 2 / (2 * sx ^ 2 * H)) +
    2 * N ^ 2 * Real.exp (-bW ^ 2 / (2 * sW ^ 2 * H)))

theorem gaussian_tail_loading_mono {H s S b : ℝ} (hH : 0 < H)
    (hs : 0 < s) (hS : s ≤ S) :
    2 * Real.exp (-b ^ 2 / (2 * s ^ 2 * H)) ≤
      2 * Real.exp (-b ^ 2 / (2 * S ^ 2 * H)) := by
  have hSp : 0 < S := hs.trans_le hS
  have hden : 2 * s ^ 2 * H ≤ 2 * S ^ 2 * H :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hS 2) (by norm_num)) hH.le
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  simp only [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg b) (by positivity) hden)

set_option maxHeartbeats 800000 in
-- Elaborating the two differently indexed original-source sums needs a
-- larger local budget; no mathematical or checking assumption changes.
theorem queryNoiseBill_uniform {N n : ℕ} {T : Type*}
    {H : ℝ≥0} (hH : 0 < H) (s : Noisy N n T → ℝ)
    (hs : ∀ j, 0 < s j) {sx sW bx bW : ℝ}
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx)
    (hW : ∀ i j, s (.inl (i, j)) ≤ sW) :
    queryNoiseBill H (fun j : QuerySource N => s (querySource (n := n) (T := T) j))
      (queryRadius (N := N) bx bW) ≤
      2 * N * Real.exp (-bx ^ 2 / (2 * sx ^ 2 * (H : ℝ))) +
      2 * N ^ 2 * Real.exp (-bW ^ 2 / (2 * sW ^ 2 * (H : ℝ))) := by
  classical
  have hxsum : (∑ i : Fin N,
      2 * Real.exp (-bx ^ 2 / (2 * s (.inr (.inl i)) ^ 2 * (H : ℝ)))) ≤
      2 * N * Real.exp (-bx ^ 2 / (2 * sx ^ 2 * (H : ℝ))) := by
    calc
      _ ≤ ∑ _i : Fin N, 2 * Real.exp (-bx ^ 2 / (2 * sx ^ 2 * (H : ℝ))) := by
        apply Finset.sum_le_sum
        intro i _
        exact gaussian_tail_loading_mono (by exact_mod_cast hH) (hs _) (hx i)
      _ = _ := by simp; ring
  have hWsum : (∑ ij : Fin N × Fin N,
      2 * Real.exp (-bW ^ 2 / (2 * s (.inl ij) ^ 2 * (H : ℝ)))) ≤
      2 * N ^ 2 * Real.exp (-bW ^ 2 / (2 * sW ^ 2 * (H : ℝ))) := by
    calc
      _ ≤ ∑ _ij : Fin N × Fin N,
          2 * Real.exp (-bW ^ 2 / (2 * sW ^ 2 * (H : ℝ))) := by
        apply Finset.sum_le_sum
        intro ij _
        exact gaussian_tail_loading_mono (by exact_mod_cast hH) (hs _) (hW ij.1 ij.2)
      _ = _ := by simp; ring
  simpa only [queryNoiseBill, Fintype.sum_sum_type, querySource, queryRadius,
    add_comm] using add_le_add hWsum hxsum

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T : Type*}

/-- Conditional R5 with ptr=0 at a certified endpoint. A is past information,
not a post-selected winner event. Only the original future increments are
used. The printed largest-loading bound pays N activity and N² relation rows. -/
theorem native_future_query_price (G : EquationGround Ω (Noisy N n T))
    (S H : ℝ≥0) (hH : 0 < H) (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    {sx sW bx bW pform : ℝ} (hbx : 0 < bx) (hbW : 0 < bW)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (A : Set Ω) (hA : MeasurableSet[G.filtration S] A) (hp : pform ≤ G.μ.real A) :
    pform * (1 - queryFailure N H sx sW bx bW 0) ≤ G.μ.real
      (A ∩ {ω |
        (∀ i, ∀ t ≤ H, |s (.inr (.inl i)) *
          (G.brownian (.inr (.inl i)) (S + t) ω - G.brownian (.inr (.inl i)) S ω)| ≤ bx) ∧
        (∀ i j, ∀ t ≤ H, |s (.inl (i, j)) *
          (G.brownian (.inl (i, j)) (S + t) ω - G.brownian (.inl (i, j)) S ω)| ≤ bW)}) := by
  let := G.probability
  let QG := ReceiptTiming.sourceRestriction (J := QuerySource N) G
    (querySource (n := n) (T := T)) querySource_injective
  have hQ : BrownianFiltration G.μ G.filtration QG.brownian :=
    ⟨QG.isBrownian, QG.adapted, QG.joint_independent, QG.future_independent⟩
  have hprice := future_query_noise hQ S H hH
    (fun j : QuerySource N => s (querySource (n := n) (T := T) j))
    (queryRadius (N := N) bx bW) (fun j => hs _) (fun j => by cases j <;> assumption) A hA
  have hbill := queryNoiseBill_uniform hH s hs hx hW (bx := bx) (bW := bW)
  have hmin : min 1 (queryNoiseBill H
      (fun j : QuerySource N => s (querySource (n := n) (T := T) j))
      (queryRadius (N := N) bx bW)) ≤
      queryFailure N H sx sW bx bW 0 := by
    simpa only [queryFailure, zero_add] using min_le_min_left 1 hbill
  have hnonneg : 0 ≤ 1 - queryFailure N H sx sW bx bW 0 := by
    exact sub_nonneg.mpr (min_le_left _ _)
  calc
    _ ≤ G.μ.real A * (1 - queryFailure N H sx sW bx bW 0) :=
      mul_le_mul_of_nonneg_right hp hnonneg
    _ ≤ G.μ.real A * (1 - min 1
        (queryNoiseBill H (fun j : QuerySource N => s (querySource (n := n) (T := T) j))
          (queryRadius (N := N) bx bW))) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hmin 1) measureReal_nonneg
    _ ≤ _ := by
      convert hprice using 1
      congr 2
      ext ω
      simp only [mem_ofPred_eq, Sum.forall, Prod.forall, QG,
        ReceiptTiming.sourceRestriction, querySource, queryRadius]
      exact and_comm

end
end MindFormal.A881AcquiredRoutes
