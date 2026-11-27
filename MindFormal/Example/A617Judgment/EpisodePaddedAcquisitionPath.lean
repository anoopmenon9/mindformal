import MindFormal.Example.A617Judgment.EpisodePaddedStopped
import MindFormal.Tools.A617Judgment.EpisodeCapClosure
set_option linter.style.header false

/-! The strict finite N3 certificate removes the temporary relation stop on
the original solver path. The state is never reset or physically capped. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Matrix Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    (P : Parameters) (B : EquationGround Ω (Coord (N + 1))) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (experimentWorld P B hB H W) ω

theorem padded_acquisition_path
    (Q : Generator (Fin N)) (hir : Q.Irreducible) (d : Fin N → ℝ)
    (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1) (hdpos : ∀ i, 0 < d i)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    {T : ℝ} (hT : 0 ≤ T) (C : PaddedAcquisitionCertificate P Q d T)
    (world : ℝ → Fin N) (hm : ∀ i, MeasurableSet {t | world t=i})
    (hin : ∀ t ∈ Icc 0 T, (G).input t = Pi.single (world t).castSucc C.U)
    (hnx : ∀ t ∈ Icc 0 T, ∀ i, |(G).driver t.toNNReal (.inr (.inl i))| ≤ C.bx)
    (hnW : ∀ t ∈ Icc 0 T, ∀ i j, |(G).driver t.toNNReal (.inl (i, j))| ≤ C.bw)
    (h1 : ∀ t ∈ Icc 0 T, ∀ i,
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P C.U) world
        (.inl i) s| ≤ occupationX P Q d C.U C.z)
    (h2 : ∀ t ∈ Icc 0 T, ∀ j k,
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P C.U) world
        (.inr (.inl (j, k))) s| ≤ occupationRX P Q d C.U C.z)
    (h3 : ∀ t ∈ Icc 0 T, ∀ j i,
      |∫ s in 0..t, centeredForcing Q d P.activity.ν P.rate (amplitude P C.U) world
        (.inr (.inr (j, i))) s| ≤ occupationRS P Q d C.U C.z) :
    (∀ t ∈ Icc 0 T, ∀ i j, |mindRelation ((G).state t) i j| < C.Kw) ∧
    (∀ t ∈ Icc 0 T, ∀ i j,
      |mindRelation ((G).state t) i j -
        paddedLearning Q d P.activity.ν P.rate (amplitude P C.U) C.U P.β P.m t i j| ≤
        paddedAcquisitionError P Q d C.U T C.Kw C.X C.bx C.bw C.z) := by
  let v (t : ℝ) := paddedLearning Q d P.activity.ν P.rate (amplitude P C.U) C.U P.β P.m t
  have hX : 0 ≤ C.X := by linarith [P.activity.g_lt_one,C.activity_cap,C.bx_pos]
  have hδ := paddedAcquisitionError_nonneg P Q d C.z C.U_pos.le C.amplitude_pos.le
    C.Kw_pos.le hX C.bx_pos.le C.bw_pos.le C.input_clearance hT
  have hvo (t : ℝ) (ht : t ∈ Icc 0 T) (i j : Fin N) :
      |matrixLearningCoordinates
      (rowMatrix Q d P.activity.ν P.rate (amplitude P C.U) P.β i) P.m
      (rowForce Q d P.activity.ν P.rate (amplitude P C.U) C.U P.β i) t j| ≤ learnedCeiling P Q d
          C.U := by
    have hc : 0 < P.β*amplitude P C.U*d i :=
      mul_pos (mul_pos P.β_pos C.amplitude_pos) (hdpos i)
    have hco := rowMatrix_coercive Q hir d hd hds P.activity.ν_pos P.rate_pos
      C.amplitude_pos.le P.β_lt_one.le q hq hcap i
    have hh := (matrixLearningCoordinates_bounds _ hc P.m_pos.le hco
      (rowForce Q d P.activity.ν P.rate (amplitude P C.U) C.U P.β i) ht.1 j).1
    apply hh.trans
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,learnedCeiling] using
      (norm_le_pi_norm (fun k ↦
        ‖WithLp.toLp 2 (rowForce Q d P.activity.ν P.rate (amplitude P C.U) C.U P.β k)‖ /
          (P.β*amplitude P C.U*d k)) i))
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) (i j : Fin (N+1)) :
      |v t i j| ≤ learnedCeiling P Q d C.U := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp only [v,paddedLearning_extra,Pi.zero_apply,abs_zero]
      exact norm_nonneg _
    · refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simpa [v,padVector] using (show 0 ≤ learnedCeiling P Q d C.U from norm_nonneg _)
      · simpa [v,padVector] using hvo t ht i j
  have hzero : relationPath (G) 0 = 0 := by
    have hs : (G).state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
    unfold relationPath
    rw [hs]
    rfl
  exact relation_cap_close hT C.Kw_pos (norm_nonneg _) hδ C.relation_cap
    (relationPath (G)) v (relationPath_continuous (G)) hzero hv (by
      intro t ht hstop
      have hp {s : ℝ} (hs : s ∈ Icc 0 t) : s ∈ Icc 0 T :=
        ⟨hs.1,hs.2.trans ht.2⟩
      have hh := padded_stopped_acquisition P B hB H W ω Q hir d hd hds hdpos q hq hcap
        ht.1 C.U_pos C.Kw_pos.le hX C.bx_pos.le C.bw_pos.le C.amplitude_pos
        C.activity_cap.le C.quiet_cap C.input_clearance C.z world hm
        (fun s hs ↦ hin s (hp hs)) hstop
        (fun s hs ↦ hnx s (hp hs)) (fun s hs ↦ hnW s (hp hs))
        (fun s hs ↦ h1 s (hp hs)) (fun s hs ↦ h2 s (hp hs)) (fun s hs ↦ h3 s (hp hs))
      have hmono := paddedAcquisitionError_mono P Q d C.z C.U_pos.le C.amplitude_pos.le
        C.Kw_pos.le hX C.bx_pos.le C.bw_pos.le C.input_clearance ht.1 ht.2
      exact fun i j ↦ (hh t ⟨ht.1,le_rfl⟩ i j).trans hmono)

end
end MindFormal.A617Judgment.EpisodeFamily
