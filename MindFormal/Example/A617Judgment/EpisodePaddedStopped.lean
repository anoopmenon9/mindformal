import MindFormal.Example.A617Judgment.EpisodePaddedParameters
import MindFormal.Tools.A617Judgment.EpisodePaddedDynamics
import MindFormal.Example.A617Judgment.EpisodeCoefficients
import MindFormal.Example.A617Judgment.EpisodeRowData
import MindFormal.Tools.A617Judgment.EpisodeRowAcquisition
set_option linter.style.header false

/-! The N3 estimate on a temporary relation stop. All coefficient, centered
occupation and averaged-row bounds are instantiated on the original path. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (P : Parameters) (B : EquationGround Ω (Coord (N + 1))) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

theorem padded_stopped_acquisition
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    {T U Kw X bx bw : ℝ} (hT : 0 ≤ T) (hU : 0 < U) (hKw : 0 ≤ Kw)
    (hX0 : 0 ≤ X) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hA : 0 < amplitude P U) (hX : 1 - P.activity.g + 2 * bx ≤ X)
    (hquiet : X < 2) (hclear : ((N + 1 : ℕ) : ℝ) * Kw * X < U)
    (z : Forcing (Fin N) → ℝ)
    (world : ℝ → Fin N) (hm : ∀ i, MeasurableSet {t | world t=i})
    (hin : ∀ t ∈ Icc 0 T, (G).input t = Pi.single (world t).castSucc U)
    (hW : ∀ t ∈ Icc 0 T, ∀ i j : Fin (N+1), |mindRelation ((G).state t) i j| ≤ Kw)
    (hnx : ∀ t ∈ Icc 0 T, ∀ i, |(G).driver t.toNNReal (.inr (.inl i))| ≤ bx)
    (hnW : ∀ t ∈ Icc 0 T, ∀ i j, |(G).driver t.toNNReal (.inl (i, j))| ≤ bw)
    (h1 : ∀ t ∈ Icc 0 T, ∀ i,
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P U) world
        (.inl i) s| ≤ occupationX P Q d U z)
    (h2 : ∀ t ∈ Icc 0 T, ∀ j k,
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P U) world
        (.inr (.inl (j, k))) s| ≤ occupationRX P Q d U z)
    (h3 : ∀ t ∈ Icc 0 T, ∀ j i,
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P U) world
        (.inr (.inr (j, i))) s| ≤ occupationRS P Q d U z) :
    ∀ t ∈ Icc 0 T, ∀ i j,
      |mindRelation ((G).state t) i j -
        paddedLearning Q d P.activity.ν P.rate (amplitude P U) U P.β P.m t i j| ≤
        paddedAcquisitionError P Q d U T Kw X bx bw z := by
  let A := amplitude P U
  let dx := activityError P U Kw X bx (N+1)
  let dF := forceError P U X dx
  let dA := matrixError P U X dx (N+1)
  let LA := matrixBound P X (N+1)
  let Kbar := learnedCeiling P Q d U
  let JA := matrixOccupation P Q d U z
  let JF := forceOccupation P Q d U z
  let worldFull := fun t ↦ (world t).castSucc
  have hmFull (i : Fin (N+1)) : MeasurableSet {t | worldFull t=i} := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp [worldFull,Fin.castSucc_ne_last]
    · simpa [worldFull] using hm i
  let w (i : Fin (N+1)) (t : ℝ) := relationPath (G) t i
  let M := nativeMatrix P (G)
  let f := nativeForce P (G) U worldFull
  let Mb (i : Fin (N+1)) := paddedRowMatrix Q d P.activity.ν P.rate A P.β i
  let fb (i : Fin (N+1)) := paddedRowForce Q d P.activity.ν P.rate A U P.β i
  let v (i : Fin (N+1)) (t : ℝ) := paddedLearning Q d P.activity.ν P.rate A U P.β P.m t i
  let Mo (i : Fin N) := rowMatrix Q d P.activity.ν P.rate A P.β i
  let fo (i : Fin N) := rowForce Q d P.activity.ν P.rate A U P.β i
  let vo (i : Fin N) := matrixLearningCoordinates (Mo i) P.m (fo i)
  let Ab (i : Fin (N+1)) := baselineMatrix P.activity.ν P.rate A P.β worldFull i
  let F (i : Fin (N+1)) := baselineForce P.activity.ν P.rate A U P.β worldFull i
  let n (i : Fin (N+1)) (t : ℝ) (j : Fin (N+1)) := (G).driver t.toNNReal (.inl (i, j))
  obtain ⟨hdx,hdF,hdA,hLA,hKbar,hJA,hJF⟩ :=
    padded_acquisition_terms_nonneg P Q d z hU.le hA.le hKw hX0 hbx hclear
  have hJ1 : 0 ≤ occupationX P Q d U z := norm_nonneg _
  have hJ2 : 0 ≤ occupationRX P Q d U z := norm_nonneg _
  have hJ3 : 0 ≤ occupationRS P Q d U z := norm_nonneg _
  have hm0 : 0 ≤ P.m := P.m_pos.le
  have hc (i : Fin N) : 0 < P.β*A*d i := mul_pos (mul_pos P.β_pos hA) (hdpos i)
  have hco (i : Fin N) := rowMatrix_coercive Q hir d hd hds P.activity.ν_pos P.rate_pos
    hA.le P.β_lt_one.le q hq hcap i
  have hKi (i : Fin N) : ‖WithLp.toLp 2 (fo i)‖/(P.β*A*d i) ≤ Kbar :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,Kbar,learnedCeiling,fo,A] using
      (norm_le_pi_norm (fun k ↦ ‖WithLp.toLp 2 (fo k)‖/(P.β*A*d k)) i))
  have hvoc (i : Fin N) : Continuous (vo i) := matrixLearningCoordinates_continuous _ _ _
  have hvo (i : Fin N) (t : ℝ) (ht : 0 ≤ t) (j : Fin N) : |vo i t j| ≤ Kbar :=
    (matrixLearningCoordinates_bounds (Mo i) (hc i) P.m_pos.le (hco i) (fo i) ht j).1.trans
      (hKi i)
  have htvo (i : Fin N) (t : ℝ) (ht : 0 ≤ t) (j : Fin N) :
      (∫ s in 0..t, |deriv (fun s ↦ vo i s j) s|) ≤ Kbar :=
    (matrixLearningCoordinates_bounds (Mo i) (hc i) P.m_pos.le (hco i) (fo i) ht j).2.trans
      (hKi i)
  have hvc (i : Fin (N+1)) : Continuous (v i) :=
    paddedLearning_continuous Q d P.activity.ν P.rate A U P.β P.m i
  have hv (i : Fin (N+1)) (t : ℝ) (ht : 0 ≤ t) (j : Fin (N+1)) : |v i t j| ≤ Kbar := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simpa [v] using hKbar
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simpa [v,padVector] using hKbar
      · simpa [v,padVector,vo,Mo,fo] using hvo i t ht j
  have hM (i j k : Fin (N+1)) : ContinuousOn (fun s ↦ M i s j k) (uIcc 0 T) :=
    nativeMatrix_continuousOn P (G) 0 T i j k
  have hAb (i j k : Fin (N+1)) : ContinuousOn (fun s ↦ Ab i s j k) (uIcc 0 T) :=
    baselineMatrix_continuousOn hT worldFull hmFull i j k
  have hwc (i : Fin (N+1)) : Continuous (w i) :=
    (continuous_apply i).comp (relationPath_continuous (G))
  have hvi (i j : Fin (N+1)) : ContinuousOn (fun s ↦ v i s j) (uIcc 0 T) :=
    ((continuous_apply j).comp (hvc i)).continuousOn
  have hiw (i : Fin (N+1)) : IntervalIntegrable (fun s ↦ f i s-M i s *ᵥ w i s) volume 0 T :=
    native_row_drift_integrable P (G) U worldFull hmFull 0 T i
  have hiv (i : Fin (N+1)) : IntervalIntegrable (fun s ↦ fb i-Mb i *ᵥ v i s) volume 0 T :=
    intervalIntegrable_const.sub (matrix_product_integrable (fun _ ↦ Mb i) (v i)
      (fun _ _ ↦ continuousOn_const) (hvi i))
  have hiF (i : Fin (N+1)) : IntervalIntegrable (F i) volume 0 T :=
    baselineForce_integrable hT worldFull hmFull i
  have hid (i : Fin (N+1)) :
      IntervalIntegrable (fun s ↦ f i s-F i s-(M i s-Ab i s) *ᵥ v i s) volume 0 T :=
    ((nativeForce_integrable P (G) U worldFull hmFull 0 T i).sub (hiF i)).sub
      (matrix_product_integrable (fun s ↦ M i s-Ab i s) (v i)
        (fun j k ↦ (hM i j k).sub (hAb i j k)) (hvi i))
  have hic (i : Fin (N+1)) : IntervalIntegrable (fun s ↦ F i s-fb i) volume 0 T :=
    (hiF i).sub intervalIntegrable_const
  have hia (i : Fin (N+1)) :
      IntervalIntegrable (fun s ↦ (Ab i s-Mb i) *ᵥ v i s) volume 0 T :=
    matrix_product_integrable (fun s ↦ Ab i s-Mb i) (v i)
      (fun j k ↦ (hAb i j k).sub continuousOn_const) (hvi i)
  have hie (i : Fin (N+1)) :
      IntervalIntegrable (fun s ↦ M i s *ᵥ (w i s-v i s)) volume 0 T :=
    matrix_product_integrable (M i) (fun s ↦ w i s-v i s) (hM i)
      (fun k ↦ ((continuous_apply k).comp ((hwc i).sub (hvc i))).continuousOn)
  have hpre (t : ℝ) (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  have hp := quiet_pulse P B hB H W ω hbx hX hquiet hnx
  have hnative (i : Fin (N+1)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      w i t = P.m • (∫ s in 0..t, f i s-M i s *ᵥ w i s) + n i t := by
    exact native_row_integral P B hB H W ω ht.1 worldFull
      (fun s hs ↦ hin s ⟨hs.1,hs.2.trans ht.2⟩)
      (fun s hs ↦ hp s ⟨hs.1,hs.2.trans ht.2⟩)
      (by
        constructor
        · apply Integrable.of_eval
          intro k
          exact ((hiw k).mono_set (hpre t ht)).1
        · apply Integrable.of_eval
          intro k
          exact ((hiw k).mono_set (hpre t ht)).2) i
  have hcoeff := native_coefficients_stopped P B hB H W ω hU hKw hX0 hbx hX hquiet
    hclear hA worldFull hmFull hin hW hnx
  have hsignal (t : ℝ) (ht : t ∈ Icc 0 T) :
      (G).input t = fun k ↦ portSignal U worldFull k t := by
    rw [hin t ht]
    funext k
    change (Pi.single (worldFull t) U : Fin (N+1) → ℝ) k=portSignal U worldFull k t
    by_cases hk : worldFull t=k
    · subst k
      simp [portSignal]
    · simp [portSignal,hk]
  have he (t : ℝ) (ht : t ∈ Icc 0 T) (i j : Fin (N+1)) :
      |f i t j-F i t j| ≤ dF ∧
      (∑ k, |M i t j k-Ab i t j k|) ≤ dA ∧ (∑ k, |M i t j k|) ≤ LA := by
    have hh := hcoeff t ht i j
    rw [hsignal t ht] at hh
    exact hh
  have hlocal (i : Fin (N+1)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖∫ s in 0..t, f i s-F i s-(M i s-Ab i s) *ᵥ v i s‖ ≤ t*(dF+dA*Kbar) := by
    have hb (s : ℝ) (hs : s ∈ Icc 0 T) :
        ‖f i s-F i s-(M i s-Ab i s) *ᵥ v i s‖ ≤ dF+dA*Kbar := by
      have hf : ‖f i s-F i s‖ ≤ dF := by
        apply (pi_norm_le_iff_of_nonneg hdF).mpr
        intro j
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using (he s hs i j).1
      have hmop := A595Paper.row_operator_bound (M i s-Ab i s) (v i s) hdA
        (fun j ↦ (he s hs i j).2.1)
      have hvnorm : ‖v i s‖ ≤ Kbar :=
        (pi_norm_le_iff_of_nonneg hKbar).mpr fun j ↦ by
          simpa only [Real.norm_eq_abs] using hv i s hs.1 j
      exact (norm_sub_le _ _).trans
        ((add_le_add hf hmop).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hvnorm hdA)))
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := dF+dA*Kbar)
      (f := fun s ↦ f i s-F i s-(M i s-Ab i s) *ᵥ v i s)
      (fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        exact hb s ⟨hs.1.le,hs.2.trans ht.2⟩)
    simpa only [sub_zero,abs_of_nonneg ht.1,mul_comm] using hh
  have hforce (i : Fin (N+1)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖∫ s in 0..t, F i s-fb i‖ ≤ JF := by
    apply (pi_norm_le_iff_of_nonneg hJF).mpr
    intro j
    rw [intervalIntegral_eval ((hic i).mono_set (hpre t ht)),Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp? [F,fb,worldFull,pad_baselineForce_extra,paddedRowForce_extra]
      exact hJF
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simpa [F,fb,worldFull,pad_baselineForce_column,paddedRowForce_active,padVector] using hJF
      · simpa only [F,fb,worldFull,pad_baselineForce_active,paddedRowForce_active,
          padVector_active,Pi.sub_apply,JF,forceOccupation,A] using
          (baselineForce_prefix_bound Q d hd P.activity.ν_pos P.rate_pos
            P.β_pos.le P.β_lt_one.le hU.le ht.1 world hm (h2 t ht) (h3 t ht) i j)
  have hmatrix (i : Fin (N+1)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖∫ s in 0..t, (Ab i s-Mb i) *ᵥ v i s‖ ≤ 2*JA*Kbar := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*JA*Kbar)).mpr
    intro j
    rw [intervalIntegral_eval ((hia i).mono_set (hpre t ht)),Real.norm_eq_abs]
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp? [v]
      positivity
    · have he (s : ℝ) : (Ab i.castSucc s-Mb i.castSucc) *ᵥ v i.castSucc s=
          padVector ((baselineMatrix P.activity.ν P.rate A P.β world i s-Mo i) *ᵥ vo i s) := by
        change (_-_) *ᵥ paddedLearning Q d P.activity.ν P.rate A U P.β P.m s i.castSucc=_
        rw [paddedLearning_active]
        exact pad_baselineMatrix_difference Q d P.activity.ν P.rate A P.β world
          (fun k ↦ vo k s) s i
      simp_rw [he]
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simp? [padVector]
        positivity
      · simp only [padVector_active]
        simpa only [Fintype.card_fin,JA,matrixOccupation,Mo,A] using
          (baselineMatrix_weighted_bound Q d hd P.activity.ν_pos P.rate_pos
            P.β_pos.le P.β_lt_one.le ht.1 hJ1 hJ2 world hm
            (fun s hs ↦ h1 s ⟨hs.1,hs.2.trans ht.2⟩)
            (fun s hs ↦ h2 s ⟨hs.1,hs.2.trans ht.2⟩)
            (vo i) (fun k ↦ matrixLearningCoordinates_ac (Mo i) P.m (fo i) t k)
            (hvo i t ht.1) (htvo i t ht.1) i j)
  have hnoise (i : Fin (N+1)) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖n i t‖ ≤ bw :=
    (pi_norm_le_iff_of_nonneg hbw).mpr fun j ↦ by
      simpa only [Real.norm_eq_abs] using hnW t ht i j
  have hresult (i : Fin (N+1)) := row_acquisition_comparison hT P.m_pos.le hLA
    (add_nonneg hdF (mul_nonneg hdA hKbar)) hJF (by positivity : 0 ≤ 2*JA*Kbar) hbw
    (w i) (v i) (n i) (f i) (F i) (fb i) (M i) (Ab i) (Mb i) (hwc i) (hvc i)
    (hnative i) (fun t _ ↦ paddedLearning_integral Q d P.activity.ν P.rate A U P.β P.m t i)
    (hiw i) (hiv i) (hid i) (hic i) (hia i) (hie i)
    (fun s hs j ↦ (he s hs i j).2.2) (hlocal i) (hforce i) (hmatrix i) (hnoise i)
  intro t ht i j
  have hentry := norm_le_pi_norm (w i t-v i t) j
  rw [Real.norm_eq_abs,Pi.sub_apply] at hentry
  have hbudget : 0 ≤ P.m*T*(dF+dA*Kbar)+P.m*(JF+2*JA*Kbar)+bw := by positivity
  calc
    _ ≤ (P.m*T*(dF+dA*Kbar)+P.m*(JF+2*JA*Kbar)+bw)*Real.exp ((P.m*LA)*t) :=
      hentry.trans (hresult i t ht)
    _ ≤ (P.m*T*(dF+dA*Kbar)+P.m*(JF+2*JA*Kbar)+bw)*Real.exp ((P.m*LA)*T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg P.m_pos.le hLA))) hbudget
    _ = _ := mul_comm _ _

end
end MindFormal.A617Judgment.EpisodeFamily
