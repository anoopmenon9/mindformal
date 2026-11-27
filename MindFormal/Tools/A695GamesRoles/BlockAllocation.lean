import MindFormal.Tools.A695GamesRoles.Allocation

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory ItoFiltration A617Transaction.HeldGaussian
open scoped NNReal BigOperators

variable {Block : Type*} [Fintype Block] {N : ℕ}

def blockRate (C : Block → Fin N → ℝ) (eta tau : Block → ℝ) (i : Block) : ℝ :=
  eta i * (∑ c, C i c ^ 2) / tau i

def blockEntering (C ell : Block → Fin N → ℝ) (eta tau : Block → ℝ)
    (H : ℝ≥0) (p : Block × Fin N) : ℝ :=
  ell p.1 p.2 - (1-Real.exp (-blockRate C eta tau p.1 * H)) *
    patternProjection (C p.1) (ell p.1) p.2

def blockDelivery (C ell : Block → Fin N → ℝ) (eta tau delivery : Block → ℝ)
    (H : ℝ≥0) : ℝ :=
  ∑ i, (∑ c, ell i c*C i c)/(∑ c, C i c ^ 2)*tau i*delivery i *
    (1-Real.exp (-blockRate C eta tau i * H))

def blockModeRate (gamma : Block → ℝ) (p : Block × Bool) : ℝ :=
  if p.2 then gamma p.1 else 0

def blockModeLoading {J : Type*} (C ell : Block → Fin N → ℝ)
    (sigma : Block → Fin N → J → ℝ) (p : Block × Bool) (j : J) : ℝ :=
  ∑ c, (if p.2 then patternProjection (C p.1) (ell p.1) c
    else ell p.1 c-patternProjection (C p.1) (ell p.1) c)*sigma p.1 c j

/-- The adjoint map on each block's entering bank, plus that block's
delivery translation. The pattern, rate and horizon may vary by block. -/
theorem block_held_affine (C ell v : Block → Fin N → ℝ)
    (eta tau delivery : Block → ℝ) (H : ℝ≥0) :
    (∑ i, ∑ c, ell i c * heldValueMap (C i) (eta i) (tau i) (delivery i) H (v i) c) =
      (∑ p : Block × Fin N, blockEntering C ell eta tau H p * v p.1 p.2) +
        blockDelivery C ell eta tau delivery H := by
  classical
  have hd (i : Block) : (∑ c, ell i c*C i c) = ∑ c, C i c*ell i c :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hp (i : Block) :
      (∑ c, patternProjection (C i) (ell i) c*v i c) =
        ((∑ c, ell i c*C i c)/(∑ c, C i c ^ 2)) * (∑ c, C i c*v i c) := by
    change (∑ c, (C i c/(∑ c, C i c ^ 2)*(∑ c, C i c*ell i c))*v i c) = _
    rw [hd]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hs (i : Block) :
      (∑ c, ell i c * heldValueMap (C i) (eta i) (tau i) (delivery i) H (v i) c) =
        (∑ c, blockEntering C ell eta tau H (i,c)*v i c) +
        (∑ c, ell i c*C i c)/(∑ c, C i c ^ 2)*tau i*delivery i *
          (1-Real.exp (-blockRate C eta tau i * H)) := by
    have hm :
        (∑ c, ell i c * heldValueMap (C i) (eta i) (tau i) (delivery i) H (v i) c) =
          (∑ c, ell i c*v i c) +
          ((∑ c, ell i c*C i c)/(∑ c, C i c ^ 2)) *
          (tau i*delivery i-∑ c, C i c*v i c) *
            (1-Real.exp (-blockRate C eta tau i * H)) := by
      unfold heldValueMap
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      unfold blockRate
      ring
    rw [hm]
    unfold blockEntering
    dsimp only [Prod.fst, Prod.snd]
    generalize (1-Real.exp (-blockRate C eta tau i * H)) = e
    have he : (∑ c, e*patternProjection (C i) (ell i) c*v i c) =
        e*(∑ c, patternProjection (C i) (ell i) c*v i c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (∑ c, (ell i c-e*patternProjection (C i) (ell i) c)*v i c) =
      (∑ c, ell i c*v i c)-(∑ c, e*patternProjection (C i) (ell i) c*v i c) by
        simp only [sub_mul, Finset.sum_sub_distrib], he, hp]
    ring
  rw [Fintype.sum_prod_type]
  simpa only [blockDelivery, Finset.sum_add_distrib] using
    (Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ ↦ hs i))

theorem entering_covariance {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (v : I → Ω → ℝ)
    (square : ∀ i, MemLp (v i) 2 μ) (L : I → ℝ) :
    Var[fun ω ↦ ∑ i, L i*v i ω; μ] =
      ∑ i, ∑ k, L i*cov[v i, v k; μ]*L k := by
  have hs : MemLp (fun ω ↦ ∑ i, L i*v i ω) 2 μ :=
    memLp_finsetSum _ (fun i _ ↦ (square i).const_mul _)
  rw [← covariance_self hs.aemeasurable]
  rw [covariance_fun_sum_left (fun i ↦ (square i).const_mul _) (memLp_finsetSum _ (fun i _ ↦ (square i).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [covariance_fun_sum_right (fun k ↦ (square k).const_mul _) ((square i).const_mul _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

theorem held_half_decay {gamma : ℝ} (hg : 0 < gamma) :
    0 < Real.log 2/gamma ∧ Real.exp (-gamma*(Real.log 2/gamma)) = 1/2 := by
  refine ⟨div_pos (Real.log_pos (by norm_num)) hg, ?_⟩
  rw [show -gamma*(Real.log 2/gamma) = -Real.log 2 by field_simp,
    Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_num

/-- The two source comparison exposures, with the same elapsed dose and
zero deliveries. These are evaluations of the linear held III maps. -/
def allocationA (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![v 0/2, v 1]
def allocationB (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![3*v 0/4-v 1/4, -v 0/4+3*v 1/4]

theorem allocation_order_reversal :
    (allocationB (allocationA ![1,0])) 0 + 2*(allocationB (allocationA ![1,0])) 1 = 1/8 ∧
    (allocationA (allocationB ![1,0])) 0 + 2*(allocationA (allocationB ![1,0])) 1 = -1/8 ∧
    ∀ (actualAB actualBA errorAB errorBA : ℝ), errorAB < 1/8 → errorBA < 1/8 →
      |actualAB-1/8| ≤ errorAB → |actualBA+1/8| ≤ errorBA →
        0 < actualAB ∧ actualBA < 0 := by
  refine ⟨by norm_num [allocationA,allocationB], by norm_num [allocationA,allocationB], ?_⟩
  intro actualAB actualBA errorAB errorBA hA hB eA eB
  have ha := (abs_le.mp eA).1
  have hb := (abs_le.mp eB).2
  constructor <;> linarith

end
end MindFormal.A695GamesRoles
