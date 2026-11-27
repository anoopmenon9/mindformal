import MindFormal.Chapters.Ch15.MarketResponseCalculus.State
set_option linter.style.header false

/-! Direct drive/support comparisons keep the full common pool and clipping. -/
namespace MindFormal.MarketResponseCalculus
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.decEq

theorem transform_monotone (f : InputTransform) : Monotone f.ψ := by
  intro a b hab
  by_cases hb : b ≤ 0
  · rw [f.zero_of_nonpos b hb, f.zero_of_nonpos a (hab.trans hb)]
  by_cases ha : a ≤ 0
  · rw [f.zero_of_nonpos a ha]
    exact f.nonneg b
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (f.increasing (lt_of_not_ge ha) (lt_of_not_ge hb) hlt).le

theorem transform_strict (f : InputTransform) {a b : ℝ} (hab : a < b) (hb : 0 < b) :
    f.ψ a < f.ψ b := by
  by_cases ha : a ≤ 0
  · rw [f.zero_of_nonpos a ha]
    have hhalf := f.increasing (by change 0 < b / 2; linarith) hb (by linarith : b / 2 < b)
    exact (f.nonneg (b / 2)).trans_lt hhalf
  · exact f.increasing (lt_of_not_ge ha) hb hab

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem pool_update (σ : ℝ) (Z : C → ℝ) (i : C) (d : ℝ) :
    pool σ (Function.update Z i (Z i + d)) = pool σ Z + d := by
  have hbase : (∑ j, Z j) = Z i + ∑ j ∈ Finset.univ \ {i}, Z j := by
    simp
  simp only [pool, Finset.sum_update_of_mem (Finset.mem_univ i), hbase]
  ring

structure PoolComparison (σ g : ℝ) (Z Z' : C → ℝ) (i : C) : Prop where
  support : Z i ≤ Z' i
  outside : ∀ j, j ≠ i → Z' j = Z j
  total : pool σ Z' = pool σ Z + (Z' i - Z i)
  pool_positive : 0 < pool σ Z ∧ 0 < pool σ Z'
  pool_nondecreasing : pool σ Z ≤ pool σ Z'
  own_share : Z' i / pool σ Z' - Z i / pool σ Z =
    (pool σ Z - Z i) * (Z' i - Z i) / (pool σ Z * pool σ Z')
  other_share : ∀ j, j ≠ i → Z' j / pool σ Z' - Z j / pool σ Z =
    -Z j * (Z' i - Z i) / (pool σ Z * pool σ Z')
  own_target : normalizedTarget σ g Z i ≤ normalizedTarget σ g Z' i
  other_target : ∀ j, j ≠ i → normalizedTarget σ g Z' j ≤ normalizedTarget σ g Z j
  strict_pool : Z i < Z' i → pool σ Z < pool σ Z'
  strict_target : Z i < Z' i → g < Z' i / pool σ Z' →
    normalizedTarget σ g Z i < normalizedTarget σ g Z' i
  zero_branch : normalizedTarget σ g Z' i = 0 ↔ Z' i / pool σ Z' ≤ g

theorem pool_comparison (σ g : ℝ) (Z : C → ℝ) (i : C) (z : ℝ)
    (hσ : 0 < σ) (hZ : ∀ j, 0 ≤ Z j) (hz : Z i ≤ z) :
    PoolComparison σ g Z (Function.update Z i z) i := by
  let Z' := Function.update Z i z
  have hZn : ∀ j, 0 ≤ Z' j := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Z', Function.update_self] using (hZ i).trans hz
    · simpa [Z', hji] using hZ j
  have hP := pool_pos σ Z hσ hZ
  have hP' := pool_pos σ Z' hσ hZn
  have hup : pool σ Z' = pool σ Z + (z - Z i) := by
    simpa [Z'] using pool_update σ Z i (z - Z i)
  have hremain : 0 < pool σ Z - Z i := by
    have hs := Finset.single_le_sum (fun j _ ↦ hZ j) (Finset.mem_univ i)
    dsimp [pool]
    linarith
  have hown : Z' i / pool σ Z' - Z i / pool σ Z =
      (pool σ Z - Z i) * (z - Z i) / (pool σ Z * pool σ Z') := by
    rw [show Z' i = z by simp [Z']]
    field_simp [hP.ne', hP'.ne']
    rw [hup]
    ring
  have hshare : Z i / pool σ Z ≤ Z' i / pool σ Z' := by
    apply sub_nonneg.mp
    rw [hown]
    exact div_nonneg (mul_nonneg hremain.le (sub_nonneg.mpr hz)) (mul_nonneg hP.le hP'.le)
  have hother j (hji : j ≠ i) : Z' j / pool σ Z' - Z j / pool σ Z =
      -Z j * (z - Z i) / (pool σ Z * pool σ Z') := by
    rw [show Z' j = Z j from Function.update_of_ne hji z Z]
    field_simp [hP.ne', hP'.ne']
    rw [hup]
    ring
  refine ⟨?_, ?_, ?_, ⟨hP,hP'⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Z'] using hz
  · intro j hji
    exact Function.update_of_ne hji z Z
  · simpa [Z'] using hup
  · linarith
  · simpa [Z'] using hown
  · intro j hji
    simpa [Z'] using hother j hji
  · exact max_le_max (sub_le_sub_right hshare g) le_rfl
  · intro j hji
    have hs : Z' j / pool σ Z' ≤ Z j / pool σ Z := by
      apply sub_nonpos.mp
      rw [hother j hji]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hZ j)) (sub_nonneg.mpr hz))
        (mul_nonneg hP.le hP'.le)
    exact max_le_max (sub_le_sub_right hs g) le_rfl
  · intro hs
    simp only [Function.update_self] at hs
    linarith
  · intro hs hg
    have hstrict : Z i / pool σ Z < Z' i / pool σ Z' := by
      apply sub_pos.mp
      rw [hown]
      exact div_pos (mul_pos hremain (by simpa [Z'] using sub_pos.mpr hs)) (mul_pos hP hP')
    change max (Z i / pool σ Z - g) 0 < max (Z' i / pool σ Z' - g) 0
    rw [max_eq_left (sub_nonneg.mpr hg.le)]
    exact max_lt (sub_lt_sub_right hstrict g) (sub_pos.mpr hg)
  · change max (Z' i / pool σ Z' - g) 0 = 0 ↔ _
    exact max_eq_right_iff.trans sub_nonpos

variable {N n : ℕ} {T Λ J : Type*}

def supportFromDrive (I : EquationInstance N n T Λ J) (s : MindState (Fin N) n T Λ)
    (e : Fin N → ℝ) (i : Fin N) : ℝ :=
  I.transform.ψ (rawInput e (fun j ↦ I.residue (mindTrace s j))
    (mindRelation s) (mindActivity s) i)

theorem actual_support [Fintype Λ] (I : EquationInstance N n T Λ J)
    (s : MindState (Fin N) n T Λ) (u q : Fin N → ℝ) :
    assembledInputs I.drift u q s = supportFromDrive I s (driveVector I u q s) := rfl

theorem direct_drive_support (I : EquationInstance N n T Λ J)
    (s : MindState (Fin N) n T Λ) (e : Fin N → ℝ) (i : Fin N) (de : ℝ)
    (hde : 0 ≤ de) :
    PoolComparison I.activity.σ I.activity.g (supportFromDrive I s e)
      (supportFromDrive I s (Function.update e i (e i + de))) i := by
  let z := I.transform.ψ (rawInput e (fun j ↦ I.residue (mindTrace s j))
    (mindRelation s) (mindActivity s) i + de)
  have hu : supportFromDrive I s (Function.update e i (e i + de)) =
      Function.update (supportFromDrive I s e) i z := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [supportFromDrive, rawInput, Function.update_self, z]
      congr 1
      ring
    · simp [supportFromDrive, rawInput, Function.update_of_ne hji]
  rw [hu]
  exact pool_comparison _ _ _ i z I.activity.σ_pos (fun j ↦ I.transform.nonneg _)
    (transform_monotone I.transform (by linarith))

theorem bank_support (I : EquationInstance N n T Λ J)
    (s : MindState (Fin N) n T Λ) (e : Fin N → ℝ) (i : Fin N) (v : Fin n → T → ℝ) :
    supportFromDrive I (withBank s i v) e = supportFromDrive I s e := by
  funext j
  simp only [supportFromDrive, (bank_projections s i v).1,
    (bank_projections s i v).2.1, (bank_projections s i v).2.2.1]

end
end MindFormal.MarketResponseCalculus
