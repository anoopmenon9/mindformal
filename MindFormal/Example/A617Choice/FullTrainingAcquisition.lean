import MindFormal.Example.A617Choice.FullTrainingMarkedDrift
import MindFormal.Tools.A617Judgment.SupportBlockComparison
import MindFormal.Tools.A617Judgment.SupportCapClosure

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.FullTraining.Parameters
noncomputable section
open TrainingFamily
open Set MeasureTheory Matrix A617Judgment A617Judgment.Episodes A617Judgment.SupportLearning
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d k : ℕ} (P : Parameters d)

def acquisitionError (cue : Fin k → Fin d) (reward : Fin 2 → Fin k → ℝ) (Q : Generator (Fin k))
    (π : Fin k → ℝ) (J : Training.Marked.Model.Atom d → ℝ)
    (T U D εA εκ X K V bx bw bv : ℝ) : ℝ :=
  (T * trainingGap P U D εA εκ X K V (trainingDx P U D εA X K bx) +
    Training.Marked.Model.forcePrefix J +
    rowBound (Training.Marked.Model.coefficientPrefix J) * weightedCeiling
      ((P.model U cue reward).averagedCoefficient Q π P.base.activity.ν (1 - P.base.activity.g))
      ((P.model U cue reward).averagedForce Q π P.base.activity.ν (1 - P.base.activity.g)) T +
    max bw bv) * Real.exp (trainingLip P U X * T)

variable (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
  (hdata : G.data = P.data) (hzero : G.state 0 = 0)
include hdata hzero

/-- RT1.13 on the constructed continuing run, with simultaneous closure
of every signed relation/value cap. Stopping is only an analysis device.
The reference is the computed full affine ODE, starting at zero. -/
theorem acquisition_path (cue : Fin k → Fin d) (reward : Fin 2 → Fin k → ℝ) (Q : Generator (Fin k))
    (π : Fin k → ℝ)
    {T U D εA εκ X K V bx bw bv Kbar Vbar : ℝ}
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hD : 0 ≤ D) (hA : 0 ≤ εA)
    (hX0 : 0 ≤ X) (hK : 0 < K) (hV : 0 < V) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hX : 1 - P.base.activity.g + 2 * bx ≤ X) (hsat : (d + 3 : ℝ) * K * X < U * P.ε₀)
    (hdose : ∀ b a, |reward b a| ≤ D)
    (J : Training.Marked.Model.Atom d → ℝ) (hJ : ∀ h, 0 ≤ J h)
    (hKbar : 0 ≤ Kbar) (hVbar : 0 ≤ Vbar)
    (hWref : ∀ t ∈ Icc 0 T, ∀ i j,
      |(P.model U cue reward).reference Q π P.base.activity.ν (1 - P.base.activity.g) t (.inl
        (i, j))| ≤ Kbar)
    (hvref : ∀ t ∈ Icc 0 T, ∀ i b,
      |(P.model U cue reward).reference Q π P.base.activity.ν (1 - P.base.activity.g) t (.inr
        (i, b))| ≤ Vbar)
    (hbranch : ∀ t ∈ Icc 0 T, ∀ i,
      0 ≤ (P.model U cue reward).reference Q π P.base.activity.ν (1 - P.base.activity.g) t (.inr
        (i, 0)) ∧
      (P.model U cue reward).reference Q π P.base.activity.ν (1 - P.base.activity.g) t (.inr
        (i, 0)) ≤ P.L)
    (hstrictW : Kbar + acquisitionError P cue reward Q π J T U D εA εκ X K V bx bw bv < K)
    (hstrictv : Vbar + acquisitionError P cue reward Q π J T U D εA εκ X K V bx bw bv < V)
    (world : ℝ → Fin k) (hm : Measurable world)
    (hin : ∀ t ∈ Icc 0 T, G.input t ((cue (world t)).castAdd 3) = U ∧
      (∀ i, i ≠ (cue (world t)).castAdd 3 →
        G.input t i ≤ εA + (if i ∈ primarySet d then P.dp * D else 0)) ∧
      ∀ b, |G.input t (primaryPort d b) / P.dp - reward b (world t)| ≤ εκ)
    (hnx : ∀ t ∈ Icc 0 T, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ bx)
    (hnw : ∀ t ∈ Icc 0 T, ∀ i j, |G.driver t.toNNReal (.inl (i, j))| ≤ bw)
    (hnv : ∀ t ∈ Icc 0 T, ∀ i b, |G.driver t.toNNReal (.inr (.inr (.inl (i, b, ()))))| ≤ bv)
    (hp : ∀ h t, t ∈ Icc 0 T →
      |∫ s in 0..t, (P.model U cue reward).centeredPolynomial Q π P.base.activity.ν
        (1 - P.base.activity.g) world h s| ≤ J h) :
    (∀ t ∈ Icc 0 T, ∀ i j, |mindRelation (G.state t) i j| < K) ∧
    (∀ t ∈ Icc 0 T, ∀ i b, |mindValue (G.state t) i b ()| < V) ∧
    ∀ t ∈ Icc 0 T, ∀ c,
      |slowState (G.state t) c -
        (P.model U cue reward).reference Q π P.base.activity.ν (1 - P.base.activity.g) t c| ≤
          acquisitionError P cue reward Q π J T U D εA εκ X K V bx bw bv := by
  let S := P.model U cue reward
  let v := S.reference Q π P.base.activity.ν (1 - P.base.activity.g)
  let A := S.averagedCoefficient Q π P.base.activity.ν (1 - P.base.activity.g)
  let f := S.averagedForce Q π P.base.activity.ν (1 - P.base.activity.g)
  let δ := acquisitionError P cue reward Q π J T U D εA εκ X K V bx bw bv
  let cap : Slow d → ℝ := fun c ↦ match c with | .inl _ => K | .inr _ => V
  let bound : Slow d → ℝ := fun c ↦ match c with | .inl _ => Kbar | .inr _ => Vbar
  have hc := training_constants_nonneg P (εκ := εκ) (V := V) hU hD hA hX0 hK.le hbx hsat
  have hδ : 0 ≤ δ := by
    unfold δ acquisitionError
    exact mul_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hT hc.2.2)
      (norm_nonneg _)) (mul_nonneg (rowBound_nonneg _) (weightedCeiling_nonneg _ _ hT)))
      (hbw.trans (le_max_left _ _))) (Real.exp_pos _).le
  have hWb (t : ℝ) (ht : t ∈ Icc 0 T) (i j : Fin (d + 3)) : |v t (.inl (i, j))| ≤ K :=
    (hWref t ht i j).trans (by linarith [hstrictW])
  have hvb (t : ℝ) (ht : t ∈ Icc 0 T) (i : Fin (d + 3)) (b : Fin 2) : |v t (.inr (i, b))| ≤ V :=
    (hvref t ht i b).trans (by linarith [hstrictv])
  have hslowzero : slowState (G.state 0) = 0 := by
    rw [hzero]
    funext c
    cases c <;> rfl
  have hm' (i : Fin k) : MeasurableSet {t | world t = i} :=
    (measurableSet_singleton i).preimage hm
  have hnoise (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖fun c : Slow d ↦ G.driver t.toNNReal (slowCoordinate c)‖ ≤ max bw bv := by
    apply (pi_norm_le_iff_of_nonneg (hbw.trans (le_max_left _ _))).mpr
    intro c
    rw [Real.norm_eq_abs]
    rcases c with ⟨i, j⟩|⟨i, b⟩
    · exact (hnw t ht i j).trans (le_max_left _ _)
    · exact (hnv t ht i b).trans (le_max_right _ _)
  have hclosed := coordinate_cap_close hT hδ cap bound
    (fun c ↦ by cases c <;> assumption) (fun c ↦ by cases c <;> assumption)
    (fun c ↦ by cases c <;> assumption) (fun t ↦ slowState (G.state t)) v
    (native_slow_continuous G) hslowzero
    (by intro t ht c; rcases c with ⟨i, j⟩|⟨i, b⟩
        · exact hWref t ht i j
        · exact hvref t ht i b)
    (by
      intro t ht hstop
      let Fb := S.forcePath P.base.activity.ν (1 - P.base.activity.g) world
      let M := S.coefficientPath P.base.activity.ν (1 - P.base.activity.g) world
      have hlocal (s : ℝ) (hs : s ∈ Icc 0 t) :
          ‖slowDrift P (G.state s) (G.input s) (G.pulse s) - (Fb s - M s *ᵥ v s)‖ ≤
            trainingLip P U X * ‖slowState (G.state s) - v s‖ +
              trainingGap P U D εA εκ X K V (trainingDx P U D εA X K bx) :=
        training_drift_distance P G hdata hzero hU hD hA hX0 hK.le hV.le hbx hX hsat
          cue world hm reward hdose (fun r hr ↦ hin r ⟨hr.1, hr.2.trans ht.2⟩)
          (fun r hr i j ↦ hstop r hr (.inl (i, j)))
          (fun r hr i ↦ hnx r ⟨hr.1, hr.2.trans ht.2⟩ i) s hs (v s)
          (hWb s ⟨hs.1, hs.2.trans ht.2⟩) (hvb s ⟨hs.1, hs.2.trans ht.2⟩)
          (hbranch s ⟨hs.1, hs.2.trans ht.2⟩)
      have he := full_block_comparison A f hT ht hc.2.1 hc.2.2 (norm_nonneg _)
        (hbw.trans (le_max_left _ _)) (fun t ↦ slowState (G.state t))
        (fun t ↦ slowDrift P (G.state t) (G.input t) (G.pulse t)) Fb
        (fun t c ↦ G.driver t.toNNReal (slowCoordinate c)) M
        (Training.Marked.Model.coefficientPrefix J) (fun i j ↦ hJ (.inr (i, j)))
        (native_slow_continuous G) (native_slow_drift_integrable P G hdata hT)
        (S.forcePath_integrable P.base.activity.ν (1 - P.base.activity.g) world hm' hT)
        (S.coefficient_reference_integrable Q π P.base.activity.ν
          (1 - P.base.activity.g) world hm' hT)
        (fun i j ↦ (S.coefficientPath_integrable P.base.activity.ν
          (1 - P.base.activity.g) world hm' hT i j).sub intervalIntegrable_const)
        (fun r hr ↦ native_slow_integral P G hdata hzero hr.1) hlocal
        (S.force_centered_prefix Q π P.base.activity.ν (1 - P.base.activity.g) world hm' J hp)
        (fun r hr i j ↦ hp (.inr (i, j)) r hr) hnoise t ⟨ht.1, le_rfl⟩
      intro c
      have hcoord : |slowState (G.state t) c - v t c| ≤ ‖slowState (G.state t) - v t‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using
          norm_le_pi_norm (slowState (G.state t) - v t) c
      exact hcoord.trans he)
  exact ⟨fun t ht i j ↦ hclosed.1 t ht (.inl (i, j)),
    fun t ht i b ↦ hclosed.1 t ht (.inr (i, b)), hclosed.2⟩

end
end MindFormal.A617Choice.FullTraining.Parameters
