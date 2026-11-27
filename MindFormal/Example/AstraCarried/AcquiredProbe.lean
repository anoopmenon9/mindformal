import MindFormal.Example.AstraCarried.BlockAcquisition
import MindFormal.Example.AstraCarried.ProbeCalendar
import MindFormal.Example.AstraCarried.ConditionalComparison
import MindFormal.Example.AstraCarried.ReferenceBound
import MindFormal.Tools.AstraCarried.ProbeBudget
import MindFormal.Tools.AstraCarried.GaussianScale

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Complete preparation-to-probe bridge. Takes only primitive finite
blocks and a bounded nonnegative physical probe calendar, with a finite
horizon and requested positive precision/confidence budgets. It derives
the bank from zero, chooses a strictly positive rational gain and strictly
positive original innovation amplitude, pays the acquisition, carries
the entering trace, and encloses the entire subsequent native window
with conditional probability at least `1-ε`. Consumers prove their read
margins for the constructed reference and apply the arrival/retention
maps; no acquired bank, success event, or probability is an input here. -/
theorem acquired_probe (P : Parameters) (hrate : P.rate = 1) (M : ℕ)
    (a : ℕ → Fin N → ℝ) (d : ℕ → ℝ)
    (ha : ∀ k i, 0 ≤ a k i) (hd : ∀ k, 0 ≤ d k)
    (ha2 : ∀ k < M, 0 < ∑ i, a k i ^ 2) {X : ℝ} (hX : 0 ≤ X) (hX3 : X < 3)
    (hlevels : ∀ i, (∑ k : Fin M, a k i) ≤ X)
    (D : Calendar N) (h : ℝ≥0) (hh : 0 < h) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
      ∀ (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G),
      ∃ (r : Fin N → ℝ) (hr : ∀ i, r i ∈ Icc 0 X),
      let c : ℝ≥0 := ⟨(blockTime d M+1)/(m : ℝ), div_nonneg
        (by linarith [blockTime_nonneg d hd M]) (by exact_mod_cast hm.le)⟩
      let E := (D.delayed c).experiment (by omega) (P.withGain m hm) e he G hG (c+h)
      let z : PhysicalState N 1 Unit Unit :=
        ⟨blankState (blockBank (P.withGain 1 (by norm_num)) a d 0 M) r,
          blankState_physical _ r (fun i ↦ (hr i).1)⟩
      let A := entrance E c z.val δ
      0 < G.μ.real A ∧ 1-ε ≤
        G.μ.real (A ∩ within E c h (referencePath D P z h) R) / G.μ.real A := by
  obtain ⟨A, hA, hacq⟩ := finite_block_acquisition (Ω := Ω) P hrate M a d ha hd ha2 hX hlevels
  let W := blockBank (P.withGain 1 (by norm_num)) a d 0 M
  let B := ‖W‖ + X + (h : ℝ) + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let F := fullBoxDriftBound (gainComparison (coefficients N P 1) 1)
    (gainComparison_regular _ (coefficientRegular N P) 1) D.bound B
  let K := fullBoxLipschitz (gainComparison (coefficients N P 1) 1)
    (gainComparison_regular _ (coefficientRegular N P) 1) D.bound (B+R)
  have hF : 0 ≤ F := fullBoxDriftBound_nonneg _ _ D.bound.coe_nonneg hB
  obtain ⟨δ,b,m,hδ,hb,hm,hm1,hguard,hprep,hclose⟩ :=
    finite_probe_budget hA hX3 hF h.coe_nonneg (Real.exp_pos (2*K*h)) hR
  let Q : ℝ := 2 * (Fintype.card (CoordinateIndex (Fin N) 1 Unit Unit)+1)
  have hεQ : ε < Q := by
    dsimp [Q]
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card (CoordinateIndex (Fin N) 1 Unit Unit))
    linarith
  have hhR : (0 : ℝ) < h := hh
  let e := gaussianScale b h Q ε
  have he : 0 < e := gaussianScale_positive hb hhR hε hεQ
  have hnoise : (2 * Fintype.card (CoordinateIndex (Fin N) 1 Unit Unit)) *
      Real.exp (-(b^2/(2*e^2*h))) ≤ ε := by
    calc
      _ ≤ Q * Real.exp (-(b^2/(2*e^2*h))) := mul_le_mul_of_nonneg_right
        (by dsimp [Q]; linarith) (Real.exp_pos _).le
      _ = ε := gaussianScale_calibration hb hhR hε hεQ
  refine ⟨m,hm,hm1,e,he,δ,hδ,?_⟩
  intro G hG
  let c : ℝ≥0 := ⟨(blockTime d M+1)/(m : ℝ), div_nonneg
    (by linarith [blockTime_nonneg d hd M]) (by exact_mod_cast hm.le)⟩
  let C := D.delayed c
  obtain ⟨r,hr,_htrace,hpos⟩ := hacq m hm δ hδ hguard hprep C e he G hG (c+h)
    (by change (c : ℝ) ≤ (c : ℝ)+h; exact le_add_of_nonneg_right h.coe_nonneg)
    (fun t ht ↦ D.delayed_before c ht.2)
  refine ⟨r,hr,?_⟩
  let z : PhysicalState N 1 Unit Unit :=
    ⟨blankState W r, blankState_physical _ r (fun i ↦ (hr i).1)⟩
  let E := C.experiment (by omega) (P.withGain m hm) e he G hG (c+h)
  let cut : HorizonTime ((c+h : ℝ≥0) : ℝ) := ⟨c,c.coe_nonneg,by simp⟩
  have hcut : (cut : ℝ) < (c+h : ℝ≥0) := by change (c : ℝ) < c+h; linarith
  have hwin : ((c+h : ℝ≥0) : ℝ)-(cut : ℝ) = h := by
    change (c : ℝ)+h-c = h
    ring
  have htime : (⟨((c+h : ℝ≥0) : ℝ)-(cut : ℝ), sub_nonneg.mpr cut.2.2⟩ : ℝ≥0) = h :=
    NNReal.eq hwin
  have hyB : ∀ t, ‖referencePath (C.shift cut) P z
      ⟨((c+h : ℝ≥0) : ℝ)-(cut : ℝ), sub_nonneg.mpr cut.2.2⟩ t‖ ≤ B := by
    rw [htime]
    apply reference_bound (K := ‖W‖) (X := X)
    · dsimp [B]; linarith
    · dsimp [B]; linarith [norm_nonneg W, h.coe_nonneg]
    · rw [hrate]; norm_num; dsimp [B]; linarith [norm_nonneg W]
    · intro i j
      exact norm_le_pi_norm W (i,j)
    · intro i; change (0 : ℝ) ≤ 1; norm_num
    · intro i b a; rfl
    · intro i l; exact (hr i).2
  have hclosed : 2 * (δ+b+(m : ℝ)*
      fullBoxDriftBound (gainComparison (coefficients N P 1) 1)
        (gainComparison_regular _ (coefficientRegular N P) 1) C.bound B *
          (((c+h : ℝ≥0) : ℝ)-(cut : ℝ))) *
      Real.exp (2*(fullBoxLipschitz (gainComparison (coefficients N P 1) 1)
        (gainComparison_regular _ (coefficientRegular N P) 1) C.bound (B+R) : ℝ) *
          (((c+h : ℝ≥0) : ℝ)-(cut : ℝ))) < R := by
    rw [hwin]
    exact hclose
  have hp := conditional_comparison C P m hm hm1 he G hG (c+h) cut hcut z
    hB hR.le hδ.le hb hyB hclosed hpos
  let h' : ℝ≥0 := ⟨((c+h : ℝ≥0) : ℝ)-(cut : ℝ), sub_nonneg.mpr cut.2.2⟩
  change 1 - (2 * Fintype.card (CoordinateIndex (Fin N) 1 Unit Unit)) *
      Real.exp (-(b^2/(2*e^2*h'))) ≤
    G.μ.real (entrance E c z.val δ ∩
      within E c h' (referencePath (C.shift c) P z h') R) /
        G.μ.real (entrance E c z.val δ) at hp
  rw [show h' = h from htime] at hp
  change 1 - _ ≤ G.μ.real (entrance E c z.val δ ∩
    within E c h (referencePath ((D.delayed c).shift c) P z h) R) /
      G.μ.real (entrance E c z.val δ) at hp
  rw [referencePath_delayed] at hp
  exact ⟨hpos, (by linarith : 1-ε ≤ 1-(2 *
    Fintype.card (CoordinateIndex (Fin N) 1 Unit Unit))*Real.exp (-(b^2/(2*e^2*h))))
      |>.trans hp⟩

end
end MindFormal.AstraCarried
