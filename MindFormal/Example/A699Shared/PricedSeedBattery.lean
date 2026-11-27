import MindFormal.Example.AstraCarried.FiniteBattery
import MindFormal.Example.A699Shared.PricedBlockState
import MindFormal.Example.A699Shared.KnownComparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory AstraCarried CoholdingCertificate
open scoped BigOperators NNReal
variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def _root_.MindFormal.AstraCarried.BlockProgram.lastActivity (p : BlockProgram N) : Fin N → ℝ :=
  (blockDisplay p.length p.level p.duration p.nonnegative p.durations_nonnegative).signal
    (blockTime p.duration p.length)

theorem _root_.MindFormal.AstraCarried.BlockProgram.lastActivity_bounds (p : BlockProgram N) (i
    : Fin N) :
    p.lastActivity i ∈ Icc (0 : ℝ) 1 :=
  Display.signal_bounds _ p.budget _ i

def _root_.MindFormal.AstraCarried.BlockProgram.endpointTrace (p : BlockProgram N) (P :
    Parameters) (m : ℚ) (hm : 0 < m) :
    Fin N → ℝ :=
  (blockDisplay p.length p.level p.duration p.nonnegative p.durations_nonnegative).preparedTrace
    P m hm (blockTime p.duration p.length)

/-- One positive rational learning gain and one positive original-noise
scale serve the entire finite battery. Every history starts plain and
is acquired by its own finite priced program, ending at its last
activity plateau with the carried trace. This provides nonzero native
entrances without installing a state or resetting a coordinate. -/
theorem acquired_priced_seed_battery {I : Type*} [Finite I] (P : Parameters) (hrate : P.rate = 1)
    (program : I → BlockProgram N)
    (htotal : ∀ ι, 0 < blockTime (program ι).duration (program ι).length)
    (D : I → Calendar N) (h : ℝ≥0) (hh : 0 < h)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
      ∀ (G : EquationGround Ω (Sources N 1)) (hG : CompletedEquationGround G) (ι : I),
      ∃ (r : Fin N → ℝ) (hr : ∀ i, r i ∈ Icc 0 1),
      let p := program ι
      let c : ℝ≥0 := ⟨(blockTime p.duration p.length)/(m : ℝ), div_nonneg
        (by exact (htotal ι).le)
        (by exact_mod_cast hm.le)⟩
      let E := ((D ι).delayed c).experiment (by omega) (P.withGain m hm) e he G hG (c+h)
      let z : PhysicalState N 1 Unit Unit :=
        ⟨seedState (blockBank (P.withGain 1 (by norm_num)) p.level p.duration 0 p.length)
          p.lastActivity r,
          seedState_physical _ p.lastActivity r (fun i ↦ (p.lastActivity_bounds i).1) (fun i ↦
            (hr i).1)⟩
      let A := entrance E c z.val δ
      r = p.endpointTrace P m hm ∧
        PricedEntrance ((D ι).delayed c) (by omega) (P.withGain m hm) he G hG c (c+h) z.val δ ∧
        0 < G.μ.real A ∧ ∀ F : Set Ω, MeasurableSet[G.filtration c] F →
        F ≤ᵐ[G.μ] A → 0 < G.μ.real F → 1-ε ≤
        G.μ.real (F ∩ within E c h (referencePath (D ι) P z h) R) / G.μ.real F := by
  classical
  let := Fintype.ofFinite I
  have hp (ι : I) := finite_block_state_acquisition (Ω := Ω) P hrate
    (program ι).length (program ι).level (program ι).duration (program ι).nonnegative
    (program ι).durations_nonnegative (program ι).nonempty (by norm_num : (0 : ℝ) ≤ 1)
    (program ι).budget (htotal ι)
  choose A hA hacq using hp
  let bank := fun ι ↦ blockBank (P.withGain 1 (by norm_num)) (program ι).level
    (program ι).duration 0 (program ι).length
  let B := (∑ ι, ‖bank ι‖) + (h : ℝ) + 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let F := fun ι ↦ fullBoxDriftBound (gainComparison (coefficients N P 1) 1)
    (gainComparison_regular _ (coefficientRegular N P) 1) (D ι).bound B
  let K := fun ι ↦ fullBoxLipschitz (gainComparison (coefficients N P 1) 1)
    (gainComparison_regular _ (coefficientRegular N P) 1) (D ι).bound (B+R)
  let E₀ := fun ι ↦ Real.exp (2*(K ι : ℝ)*h)
  have hF (ι : I) : 0 ≤ F ι := fullBoxDriftBound_nonneg _ _ (D ι).bound.coe_nonneg hB
  have hE₀ (ι : I) : 0 < E₀ ι := Real.exp_pos _
  let AT := (∑ ι, A ι)+1
  let FT := ∑ ι, F ι
  let ET := (∑ ι, E₀ ι)+1
  have hAT : 0 < AT := by
    dsimp [AT]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) ↦ (hA j).le)]
  have hFT : 0 ≤ FT := Finset.sum_nonneg fun ι _ ↦ hF ι
  have hET : 0 < ET := by dsimp [ET]; positivity
  obtain ⟨δ,b,m,hδ,hb,hm,hm1,hguard,hprepAll,hcloseAll⟩ :=
    finite_probe_budget hAT (by norm_num : (1 : ℝ) < 3) hFT h.coe_nonneg hET hR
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
  intro G hG ι
  let M := (program ι).length
  let a := (program ι).level
  let d := (program ι).duration
  have hd := (program ι).durations_nonnegative
  let W := bank ι
  have hmR : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
  have hAi : A ι ≤ AT := by
    have hh := Finset.single_le_sum (fun j _ ↦ (hA j).le) (Finset.mem_univ ι)
    dsimp [AT]
    linarith
  have hprep : (m : ℝ)*A ι ≤ δ/2 :=
    (mul_le_mul_of_nonneg_left hAi hmR).trans hprepAll
  have hFi : F ι ≤ FT := Finset.single_le_sum (fun j _ ↦ hF j) (Finset.mem_univ ι)
  have hEi : E₀ ι ≤ ET := by
    have hh := Finset.single_le_sum (fun j _ ↦ (hE₀ j).le) (Finset.mem_univ ι)
    dsimp [ET]
    linarith
  have hclose : 2*(δ+b+(m : ℝ)*F ι*h)*E₀ ι < R := by
    apply lt_of_le_of_lt _ hcloseAll
    apply mul_le_mul
    · nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFi hmR)
        h.coe_nonneg]
    · exact hEi
    · exact (hE₀ ι).le
    · positivity
  let Di := D ι
  let c : ℝ≥0 := ⟨(blockTime d M)/(m : ℝ), div_nonneg
    (by exact (htotal ι).le) (by exact_mod_cast hm.le)⟩
  let C := Di.delayed c
  obtain ⟨r,hr,htrace,hpaid⟩ := hacq ι m hm δ hδ hguard hprep C e he G hG (c+h)
    (by change (c : ℝ) ≤ (c : ℝ)+h; exact le_add_of_nonneg_right h.coe_nonneg)
    (fun t ht ↦ Di.delayed_before c ht.2)
  have hpos := hpaid.positive
  refine ⟨r,hr,htrace,hpaid,?_⟩
  let z : PhysicalState N 1 Unit Unit :=
    ⟨seedState W (program ι).lastActivity r, seedState_physical _ (program ι).lastActivity r
      (fun i ↦ ((program ι).lastActivity_bounds i).1) (fun i ↦ (hr i).1)⟩
  let E := C.experiment (by omega) (P.withGain m hm) e he G hG (c+h)
  let cut : HorizonTime ((c+h : ℝ≥0) : ℝ) := ⟨c,c.coe_nonneg,by simp⟩
  have hcut : (cut : ℝ) < (c+h : ℝ≥0) := by change (c : ℝ) < c+h; linarith
  have hwin : ((c+h : ℝ≥0) : ℝ)-(cut : ℝ) = h := by
    change (c : ℝ)+h-c = h
    ring
  have htime : (⟨((c+h : ℝ≥0) : ℝ)-(cut : ℝ), sub_nonneg.mpr cut.2.2⟩ : ℝ≥0) = h :=
    NNReal.eq hwin
  have hWsum : ‖W‖ ≤ ∑ j, ‖bank j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (bank j)) (Finset.mem_univ ι)
  have hyB : ∀ t, ‖referencePath (C.shift cut) P z
      ⟨((c+h : ℝ≥0) : ℝ)-(cut : ℝ), sub_nonneg.mpr cut.2.2⟩ t‖ ≤ B := by
    rw [htime]
    apply reference_bound (K := ‖W‖) (X := (1 : ℝ))
    · dsimp [B]; linarith
    · dsimp [B]
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ norm_nonneg (bank j)),
        h.coe_nonneg]
    · rw [hrate]
      norm_num
      dsimp [B]
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ norm_nonneg (bank j))]
    · intro i j
      exact norm_le_pi_norm W (i,j)
    · intro i; exact ((program ι).lastActivity_bounds i).2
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
  refine ⟨hpos,?_⟩
  intro F hF hFA hFpos
  have hp := known_conditional_comparison C P m hm hm1 he G hG (c+h) cut hcut z
    hB hR.le hδ.le hb hyB hclosed F hF hFA hFpos
  let h' : ℝ≥0 := ⟨((c+h : ℝ≥0) : ℝ)-(cut : ℝ), sub_nonneg.mpr cut.2.2⟩
  change 1 - (2 * Fintype.card (CoordinateIndex (Fin N) 1 Unit Unit)) *
      Real.exp (-(b^2/(2*e^2*h'))) ≤
    G.μ.real (F ∩ within E c h' (referencePath (C.shift c) P z h') R) /
        G.μ.real F at hp
  rw [show h' = h from htime] at hp
  change 1 - _ ≤ G.μ.real (F ∩
    within E c h (referencePath ((Di.delayed c).shift c) P z h) R) /
      G.μ.real F at hp
  rw [referencePath_delayed] at hp
  exact (by linarith : 1-ε ≤ 1-(2 *
    Fintype.card (CoordinateIndex (Fin N) 1 Unit Unit))*Real.exp (-(b^2/(2*e^2*h))))
      |>.trans hp

end
end MindFormal.A699Shared
