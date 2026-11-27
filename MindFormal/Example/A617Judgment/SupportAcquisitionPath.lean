import MindFormal.Example.A617Judgment.SupportTrainingComparison
import MindFormal.Tools.A617Judgment.SupportBlockPaths
import MindFormal.Tools.A617Judgment.SupportCapClosure
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory Episodes Matrix SlowParameters
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d) (D : Curriculum P)

omit [NeZero d]

def acquisitionError (Q : Generator (Fin d)) (π : Fin d → ℝ)
    (J : Atom d → ℝ) (T K V X bx bw bv : ℝ) : ℝ :=
  (T*P.acquisitionDriftError D K V X bx+forcePrefix J+
    rowBound (coefficientPrefix J)*weightedCeiling
      ((P.slowParameters D).averagedCoefficient Q π P.activity.ν (1-P.activity.g))
      ((P.slowParameters D).averagedForce D.reward Q π P.activity.ν (1-P.activity.g)) T+
    max bw bv)*Real.exp (P.acquisitionLip D X*T)

theorem acquisition_constants_nonneg {K V X bx : ℝ}
    (hK : 0 ≤ K) (hV : 0 ≤ V) (hX : 0 ≤ X) (hb : 0 ≤ bx)
    (hsat : (d + 3) * K * X < D.U * P.ε) :
    0 ≤ P.acquisitionLip D X ∧ 0 ≤ P.acquisitionDriftError D K V X bx := by
  have hβ := P.β_pos
  have hζ : 0 ≤ 1-P.β := sub_nonneg.mpr P.β_lt_one.le
  have hm := P.m_pos
  have hη := P.η_pos
  have hrate := P.rate_pos
  have hτ := P.τ_pos
  have hε := P.ε_pos
  have hLs := P.Ls_pos
  have hdp := P.dp_pos
  have hY := D.Y0_pos
  have hU := D.U_pos
  have hσ := P.activity.σ_pos
  have hA : 0 ≤ 1-P.activity.g := sub_nonneg.mpr P.activity.g_lt_one.le
  have hdx : 0 ≤ P.acquisitionDx D K X bx := by
    have hden := sub_pos.mpr hsat
    unfold acquisitionDx
    positivity
  constructor
  · unfold acquisitionLip SlowParameters.lip slowParameters
    exact (by positivity : 0 ≤ P.m*((d+3)*(1-P.β)*X^2+P.β*X+
      (1-P.β)*X*(D.U+2*P.dp*D.Y0))).trans (le_max_left _ _)
  · unfold acquisitionDriftError SlowParameters.discrepancy slowParameters
    exact (by positivity : 0 ≤ P.η*(D.Y0+(d+3)*(2*P.rate+1/P.τ)*
      (X+(1-P.activity.g))*V)*P.acquisitionDx D K X bx).trans (le_max_right _ _)

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld P.mind B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (P.experimentWorld B hB H W) ω

/-- S17 with both slow caps closed on the unmodified native run.
The reference and every occupation coefficient are computed from S12's
primitive reward curriculum. No terminal learned bank is assumed. -/
theorem acquisition_path (Q : Generator (Fin d)) (π : Fin d → ℝ)
    {T K V X bx bw bv Kbar Vbar : ℝ} (hT : 0 ≤ T)
    (hK : 0 < K) (hV : 0 < V) (hX0 : 0 ≤ X)
    (hbx : 0 ≤ bx) (hbw : 0 ≤ bw) (_hbv : 0 ≤ bv)
    (hX : 1 - P.activity.g + 2 * bx ≤ X) (hbar : X < P.attention)
    (hsat : (d + 3) * K * X < D.U * P.ε)
    (J : Atom d → ℝ) (hJ : ∀ h, 0 ≤ J h)
    (hKbar : 0 ≤ Kbar) (hVbar : 0 ≤ Vbar)
    (hWref : ∀ t ∈ Icc 0 T, ∀ i j,
      |(P.slowParameters D).reference D.reward Q π P.activity.ν (1 - P.activity.g) t (.inl (i,
          j))| ≤ Kbar)
    (hvref : ∀ t ∈ Icc 0 T, ∀ i b,
      |(P.slowParameters D).reference D.reward Q π P.activity.ν (1 - P.activity.g) t (.inr (i,
          b))| ≤ Vbar)
    (hbranch : ∀ t ∈ Icc 0 T, ∀ i,
      0 ≤ (P.slowParameters D).reference D.reward Q π P.activity.ν (1 - P.activity.g) t (.inr (i,
          0)) ∧
      (P.slowParameters D).reference D.reward Q π P.activity.ν (1 - P.activity.g) t (.inr (i, 0))
          ≤ P.Ls)
    (hstrictW : Kbar + P.acquisitionError D Q π J T K V X bx bw bv < K)
    (hstrictv : Vbar + P.acquisitionError D Q π J T K V X bx bw bv < V)
    (world : ℝ → Fin d) (hm : ∀ i, MeasurableSet {t | world t=i})
    (hin : ∀ t ∈ Icc 0 T, (G).input t = D.level (world t))
    (hnx : ∀ t ∈ Icc 0 T, ∀ i, |(G).driver t.toNNReal (.inr (.inl i))| ≤ bx)
    (hnw : ∀ t ∈ Icc 0 T, ∀ i j, |(G).driver t.toNNReal (.inl (i, j))| ≤ bw)
    (hnv : ∀ t ∈ Icc 0 T, ∀ i b,
      |(G).driver t.toNNReal (.inr (.inr (.inl (i, b, ()))))| ≤ bv)
    (hp : ∀ h t, t ∈ Icc 0 T →
      |∫ s in 0..t, (P.slowParameters D).centeredPolynomial D.reward Q π P.activity.ν
        (1 - P.activity.g) world h s| ≤ J h) :
    (∀ t ∈ Icc 0 T,∀ i j,|mindRelation ((G).state t) i j| < K) ∧
    (∀ t ∈ Icc 0 T,∀ i b,|mindValue ((G).state t) i b ()| < V) ∧
    ∀ t ∈ Icc 0 T,∀ c,
      |slowState ((G).state t) c-
        (P.slowParameters D).reference D.reward Q π P.activity.ν (1-P.activity.g) t c| ≤
          P.acquisitionError D Q π J T K V X bx bw bv := by
  let S := P.slowParameters D
  let v := S.reference D.reward Q π P.activity.ν (1-P.activity.g)
  let A := S.averagedCoefficient Q π P.activity.ν (1-P.activity.g)
  let f := S.averagedForce D.reward Q π P.activity.ν (1-P.activity.g)
  let δ := P.acquisitionError D Q π J T K V X bx bw bv
  let cap : Slow d → ℝ := fun c ↦ match c with | .inl _ => K | .inr _ => V
  let bound : Slow d → ℝ := fun c ↦ match c with | .inl _ => Kbar | .inr _ => Vbar
  have hc := P.acquisition_constants_nonneg D hK.le hV.le hX0 hbx hsat
  have hδ : 0 ≤ δ := by
    unfold δ acquisitionError
    exact mul_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hT hc.2)
      (norm_nonneg _)) (mul_nonneg (rowBound_nonneg _) (weightedCeiling_nonneg _ _ hT)))
      (hbw.trans (le_max_left _ _))) (Real.exp_pos _).le
  have hWb (t : ℝ) (ht : t ∈ Icc 0 T) (i j : Port d) : |v t (.inl (i,j))| ≤ K :=
    (hWref t ht i j).trans (by linarith [hstrictW])
  have hvb (t : ℝ) (ht : t ∈ Icc 0 T) (i : Port d) (b : Fin 2) : |v t (.inr (i,b))| ≤ V :=
    (hvref t ht i b).trans (by linarith [hstrictv])
  have hzero : slowState ((G).state 0)=0 := by
    have hstart : (G).state 0=0 := by rw [physicalGlobal_state_zero]; rfl
    funext c
    rw [slowState_apply,hstart]
    rfl
  have hnoise (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖fun c : Slow d ↦ (G).driver t.toNNReal (slowCoordinate c)‖ ≤ max bw bv := by
    apply (pi_norm_le_iff_of_nonneg (hbw.trans (le_max_left _ _))).mpr
    intro c
    rw [Real.norm_eq_abs]
    rcases c with ⟨i,j⟩|⟨i,b⟩
    · exact (hnw t ht i j).trans (le_max_left _ _)
    · exact (hnv t ht i b).trans (le_max_right _ _)
  have hclosed := coordinate_cap_close hT hδ cap bound
    (fun c ↦ by cases c <;> assumption) (fun c ↦ by cases c <;> assumption)
    (fun c ↦ by cases c <;> assumption) (fun t ↦ slowState ((G).state t)) v
    (slowPath_continuous (G)) hzero
    (by
      intro t ht c
      rcases c with ⟨i,j⟩|⟨i,b⟩
      · exact hWref t ht i j
      · exact hvref t ht i b)
    (by
      intro t ht hstop
      let Fb := S.forcePath D.reward P.activity.ν (1-P.activity.g) world
      let M := S.coefficientPath P.activity.ν (1-P.activity.g) world
      have hlocal (s : ℝ) (hs : s ∈ Icc 0 t) :
          ‖slowDrift (G) s-(Fb s-M s *ᵥ v s)‖ ≤
            P.acquisitionLip D X*‖slowState ((G).state s)-v s‖+
              P.acquisitionDriftError D K V X bx :=
        P.training_drift_distance D B hB H W ω hK.le hV.le hX0 hbx hX hbar hsat world hm
          (fun r hr ↦ hin r ⟨hr.1,hr.2.trans ht.2⟩)
          (fun r hr i j ↦ hstop r hr (.inl (i,j)))
          (fun r hr i ↦ hnx r ⟨hr.1,hr.2.trans ht.2⟩ i)
          s hs (v s) (hWb s ⟨hs.1,hs.2.trans ht.2⟩)
          (hvb s ⟨hs.1,hs.2.trans ht.2⟩) (hbranch s ⟨hs.1,hs.2.trans ht.2⟩)
      have he := full_block_comparison A f hT ht hc.1 hc.2 (norm_nonneg _)
        (hbw.trans (le_max_left _ _)) (fun t ↦ slowState ((G).state t)) (slowDrift (G)) Fb
        (fun t c ↦ (G).driver t.toNNReal (slowCoordinate c)) M (coefficientPrefix J)
        (fun i j ↦ hJ (.inr (i,j))) (slowPath_continuous (G))
        (slowDrift_integrable (G) hT)
        (S.forcePath_integrable D.reward P.activity.ν (1-P.activity.g) world hm hT)
        (S.coefficientPath_reference_integrable D.reward Q π P.activity.ν (1-P.activity.g) world
            hm hT)
        (fun i j ↦ (S.coefficientPath_integrable P.activity.ν (1-P.activity.g) world hm hT i j).sub
          intervalIntegrable_const)
        (fun r hr ↦ P.native_slow_integral B hB H W ω hr.1) hlocal
        (S.force_centered_prefix D.reward Q π P.activity.ν (1-P.activity.g) world hm hT J hp)
        (fun r hr i j ↦ hp (.inr (i,j)) r hr) hnoise t ⟨ht.1,le_rfl⟩
      intro c
      have hcoord : |slowState ((G).state t) c-v t c| ≤ ‖slowState ((G).state t)-v t‖ := by
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using
          norm_le_pi_norm (slowState ((G).state t)-v t) c
      exact hcoord.trans he)
  exact ⟨fun t ht i j ↦ hclosed.1 t ht (.inl (i,j)),
    fun t ht i b ↦ hclosed.1 t ht (.inr (i,b)),hclosed.2⟩

end
end MindFormal.A617Judgment.SupportLearning.Parameters
