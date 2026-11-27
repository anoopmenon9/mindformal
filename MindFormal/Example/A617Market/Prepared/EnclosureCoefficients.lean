import MindFormal.Example.A617Market.Prepared.Actual
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.Prepared
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def referencePresence (i : Content) : ℝ := if i=a then 2/5 else 0

theorem referencePresence_bounds (i : Content) :
    0 ≤ referencePresence i ∧ referencePresence i ≤ 2/5 := by
  unfold referencePresence
  split_ifs <;> norm_num

theorem four_sum_abs (f : Content → ℝ) {R : ℝ} (h : ∀ i,|f i| ≤ R) :
    |∑ i,f i| ≤ 4*R := by
  calc
    _ ≤ ∑ i,|f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Content,R := Finset.sum_le_sum fun i _ ↦ h i
    _ = _ := by simp

theorem prediction_bound (s : MindState Content 2 Unit Unit) {w : ℝ}
    (hW : ∀ i j,|mindRelation s i j| ≤ w)
    (hx : ∀ j,|mindActivity s j| ≤ 1) (i : Content) :
    |∑ j,mindRelation s i j*mindActivity s j| ≤ 4*w := by
  apply four_sum_abs
  intro j
  rw [abs_mul]
  exact (mul_le_mul (hW i j) (hx j) (abs_nonneg _) (le_trans (abs_nonneg _) (hW i j))).trans
    (by simp)

theorem drive_discrepancy {ε u q : ℝ} (hε : 0 ≤ ε) (hu : 0 ≤ u ∧ u ≤ 1)
    (hq : 0 ≤ q ∧ q ≤ 1) (v : Values) : |drive ε u q v-u| ≤ 3*ε := by
  have hd := drive_bounds hε hu.1 hq v
  rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
  nlinarith [mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ 2*ε)]

/-- Both complete II writers, including the full prediction row and
nonconstant residual-dependent gain, on the printed artificial stop box. -/
theorem complete_relation_bound {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/100)
    (K : Fin 2 → ℝ) (u q : Content → ℝ) (s : MindState Content 2 Unit Unit)
    (hu : ∀ i,0 ≤ factoredInput ε K u i ∧ factoredInput ε K u i ≤ 1)
    (hq : ∀ i,0 ≤ q i ∧ q i ≤ 1)
    (hx : ∀ i,0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1)
    (hr : ∀ i,0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 1)
    (hW : ∀ i j,|mindRelation s i j| ≤ 1/100) (i j : Content) :
    |factoredDrift (ε,K,u,q,s) (.inl (i,j))| ≤ 3*ε := by
  let z := fun t d ↦ |assembledResidual (factoredData ε K) (factoredInput ε K u) s t d|
  have hm := gain_bounds hε z
  have hd := drive_bounds hε.le (hu i).1 (hq i) (mindValue s i)
  have he : |drive ε (factoredInput ε K u i) (q i) (mindValue s i)| ≤ 1+3*ε := by
    rw [abs_of_nonneg ((hu i).1.trans hd.1)]
    nlinarith [(hu i).2]
  have hp := prediction_bound s hW (fun l ↦ abs_le.mpr ⟨by linarith [(hx l).1],(hx l).2⟩) i
  norm_num only [show (4:ℝ)*(1/100)=4/100 by norm_num] at hp
  have hf : |drive ε (factoredInput ε K u i) (q i) (mindValue s i)-
      ∑ l,mindRelation s i l*mindActivity s l| ≤ 1+3*ε+4/100 := by
    have hh := (abs_sub (drive ε (factoredInput ε K u i) (q i) (mindValue s i))
      (∑ l,mindRelation s i l*mindActivity s l)).trans (add_le_add he hp)
    linarith
  have hs : |mindTrace s j ()-mindRelation s i j| ≤ 1+1/100 :=
    (abs_sub _ _).trans (add_le_add (abs_le.mpr ⟨by linarith [(hr j).1],(hr j).2⟩) (hW i j))
  have ht : |(1/2:ℝ)*mindTrace s j ()*
      (drive ε (factoredInput ε K u i) (q i) (mindValue s i)-
        ∑ l,mindRelation s i l*mindActivity s l)+
      (1/2:ℝ)*mindActivity s i*(mindTrace s j ()-mindRelation s i j)| ≤
      (1/2)*(1+3*ε+4/100)+(1/2)*(1+1/100) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      abs_of_nonneg (hr j).1,abs_of_nonneg (hx i).1]
    gcongr
    · linarith [(hr j).2]
    · linarith [(hx i).2]
  have hformula : factoredDrift (ε,K,u,q,s) (.inl (i,j))=
      ((1/2)*mindTrace s j ()*(drive ε (factoredInput ε K u i) (q i) (mindValue s i)-
        ∑ l,mindRelation s i l*mindActivity s l)+
      (1/2)*mindActivity s i*(mindTrace s j ()-mindRelation s i j))*gain ε z := by
    change ((1-(1/2:ℝ))*mindTrace s j ()*
      (drive ε (factoredInput ε K u i) (q i) (mindValue s i)-
        ∑ l,mindRelation s i l*mindActivity s l)+
      (1/2)*mindActivity s i*(mindTrace s j ()-mindRelation s i j))*gain ε z=_
    congr 1
    ring
  rw [hformula,abs_mul,abs_of_pos (hε.trans_le hm.1)]
  calc
    _ ≤ ((1/2)*(1+3*ε+4/100)+(1/2)*(1+1/100))*(2*ε) :=
      mul_le_mul ht hm.2.le (hε.trans_le hm.1).le (by positivity)
    _ ≤ 3*ε := by nlinarith

/-- The complete input/pool comparison retains all four contents, the
focus pulse, signed relations, residue, and the magnitude-dependent drive. -/
theorem complete_target_bound {ε w : ℝ} (hε : 0 ≤ ε)
    (K : Fin 2 → ℝ) (u q : Content → ℝ) (s : MindState Content 2 Unit Unit)
    (hu : ∀ i,0 ≤ factoredInput ε K u i ∧ factoredInput ε K u i ≤ 1)
    (hcue : ∀ i,|factoredInput ε K u i-singleCue a i| ≤ ε)
    (hq : ∀ i,0 ≤ q i ∧ q i ≤ 1)
    (hx : ∀ i,0 ≤ mindActivity s i ∧ mindActivity s i ≤ 1)
    (hr : ∀ i,0 ≤ mindTrace s i () ∧ mindTrace s i () ≤ 1)
    (hW : ∀ i j,|mindRelation s i j| ≤ w) (i : Content) :
    |normalizedTarget 1 (1/10) (assembledInputs (factoredData ε K)
      (factoredInput ε K u) q s) i-referencePresence i| ≤ 32*ε+16*w := by
  let J := assembledInputs (factoredData ε K) (factoredInput ε K u) q s
  have hj (j : Content) : |J j-singleCue a j| ≤ 8*ε+4*w := by
    let z := drive ε (factoredInput ε K u j) (q j) (mindValue s j)+
      ε*mindTrace s j ()+∑ l,mindRelation s j l*mindActivity s l
    have hze : J j=max z 0 := by
      rfl
    have hclip := abs_max_sub_max_le_abs z (singleCue a j) 0
    have hcue0 : 0 ≤ singleCue a j := by unfold singleCue; split_ifs <;> norm_num
    rw [max_eq_left hcue0] at hclip
    have hpred := prediction_bound s hW (fun l ↦ abs_le.mpr ⟨by linarith [(hx l).1],(hx l).2⟩) j
    have hdrive := drive_discrepancy hε (hu j) (hq j) (mindValue s j)
    have hres : |ε*mindTrace s j ()| ≤ ε := by
      rw [abs_mul,abs_of_nonneg hε,abs_of_nonneg (hr j).1]
      nlinarith [(hr j).2]
    rw [hze]
    apply hclip.trans
    calc
      |z-singleCue a j| = |(drive ε (factoredInput ε K u j) (q j) (mindValue s j)-
          factoredInput ε K u j)+(factoredInput ε K u j-singleCue a j)+
          ε*mindTrace s j ()+∑ l,mindRelation s j l*mindActivity s l| := by
        congr 1; dsimp [z]; ring
      _ ≤ |drive ε (factoredInput ε K u j) (q j) (mindValue s j)-factoredInput ε K u j|+
          |factoredInput ε K u j-singleCue a j|+|ε*mindTrace s j ()|+
          |∑ l,mindRelation s j l*mindActivity s l| := by
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ 8*ε+4*w := by linarith [hcue j]
  have hn : ∀ j,0 ≤ J j := fun j ↦ (factoredData ε K).transform.nonneg _
  have hn₀ : ∀ j,0 ≤ singleCue a j := by intro j; unfold singleCue; split_ifs <;> norm_num
  have ht := normalizedTarget_lipschitz (g := 1/10) (by norm_num : (0:ℝ) < 1) J (singleCue a) hn hn₀ i
  have href : normalizedTarget 1 (1/10) (singleCue a) i=referencePresence i := by
    fin_cases i <;> norm_num [normalizedTarget,pool,singleCue,referencePresence,a,Fin.sum_univ_succ]
  rw [href] at ht
  apply ht.trans
  have hs : (∑ j : Content,|J j-singleCue a j|) ≤ 4*(8*ε+4*w) := by
    calc
      _ ≤ ∑ _j : Content,(8*ε+4*w) := Finset.sum_le_sum fun j _ ↦ hj j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_ofNat]
  norm_num only [one_div,inv_one,one_mul] at *
  linarith

end
end MindFormal.A617Market.Prepared
