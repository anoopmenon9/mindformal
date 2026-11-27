import MindFormal.Example.A695GamesRoles.LearnerControls
import MindFormal.Example.A695GamesRoles.LearnerRows
import MindFormal.Run.A695GamesRoles.CausalWorld

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency true

namespace MindFormal.A695GamesRoles.Learner
noncomputable section
open Set MeasureTheory GroupsWorld
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

def delivered (epsilon t : ℝ) (h : RawHist) (a : Fin 2) (b : Fin 2) : ℝ :=
  if a=0 then receipts epsilon t h (if b=0 then 0 else 1)
  else if b=0 then receipts epsilon t h 2 else 0

theorem delivered_bounds (epsilon t : ℝ) (h : RawHist) (a b : Fin 2) :
    delivered epsilon t h a b ∈ Icc (0 : ℝ) 28 := by
  unfold delivered
  split_ifs <;> first | exact receipts_bounds _ _ _ _ | norm_num

theorem delivered_measurable (epsilon : ℝ) (a b : Fin 2) :
    Measurable (fun p : ℝ×RawHist ↦ delivered epsilon p.1 p.2 a b) := by
  unfold delivered
  split_ifs <;> first | exact receipts_measurable _ _ | exact measurable_const

def word (K : ℕ) (epsilon : ℝ) (t : ℝ≥0) (h : RawHist) (a : Fin 2) (i : Fin 7) : ℝ :=
  offers epsilon t a i+
    if i=5 then delivered epsilon t h a 0/K
    else if i=6 then delivered epsilon t h a 1/K else 0

theorem word_bounds (K : ℕ) (hK : 0 < K) (epsilon : ℝ) (t : ℝ≥0)
    (h : RawHist) (a : Fin 2) (i : Fin 7) : word K epsilon t h a i ∈ Icc (0 : ℝ) 128 := by
  have hkp : (0 : ℝ) < K := by exact_mod_cast hK
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hb (b : Fin 2) : delivered epsilon t h a b/(K:ℝ) ∈ Icc (0 : ℝ) 28 :=
    ⟨div_nonneg (delivered_bounds _ _ _ _ _).1 hkp.le,
      (div_le_iff₀ hkp).mpr (by nlinarith [(delivered_bounds epsilon t h a b).2])⟩
  have ho := offers_bounds epsilon t a i
  unfold word
  split_ifs <;> constructor <;> linarith [(hb 0).1,(hb 0).2,(hb 1).1,(hb 1).2,ho.1,ho.2]

theorem word_measurable (K : ℕ) (epsilon : ℝ) :
    Measurable (fun p : ℝ≥0×RawHist ↦ word K epsilon p.1 p.2) := by
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro i
  apply Measurable.add
  · exact ((measurable_pi_apply i).comp ((measurable_pi_apply a).comp
      (offers_measurable epsilon))).comp (measurable_coe_nnreal_real.comp measurable_fst)
  · split_ifs <;> first
    | exact ((delivered_measurable epsilon a _).comp
        ((measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd)).div_const K
    | exact measurable_const

/-- The primary carrier is small in the activity pool, while its declared
delivery coefficient preserves the complete actual primary receipt. -/
theorem word_reward (K : ℕ) (hK : 0 < K) (epsilon : ℝ) (t : ℝ≥0)
    (h : RawHist) (a b : Fin 2) :
    reward K (word K epsilon t h a) b=delivered epsilon t h a b := by
  have hk : (K:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hK)
  fin_cases b <;> simp [reward,word,(offers_primary epsilon t a).1,
    (offers_primary epsilon t a).2] <;> field_simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)

/-- Both arms share this world. Its only endogenous argument is the
strict past of actual commitments; neither arm nor acquired bank is read. -/
def world (K : ℕ) (hK : 0 < K) (epsilon : ℝ) :
    PrimitiveWorld (A := Fin 2) (N := fun _ ↦ 7) μ ℱ (fun _ ↦ Finset.univ) :=
  causalWorld μ ℱ (word K epsilon) (word_measurable K epsilon) 128 (by norm_num)
    (fun t h ↦ by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro a
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro i
      rw [Real.norm_eq_abs,abs_of_nonneg (word_bounds K hK epsilon t h a i).1]
      exact (word_bounds K hK epsilon t h a i).2)
    (fun t h a i ↦ (word_bounds K hK epsilon t h a i).1)

end
end MindFormal.A695GamesRoles.Learner
