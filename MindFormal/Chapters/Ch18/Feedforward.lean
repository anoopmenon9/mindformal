import MindFormal.Chapters.Ch18.Chain
set_option linter.style.header false

namespace MindFormal.LoadRegions
noncomputable section
open Set
open scoped BigOperators

/-- Forward substitution on a held ReLU graph in topological order.
Only earlier vertices can feed a row; the first N rows form any declared
finite graph. These are comparison activities, not a second native run. -/
def forward (g P : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ) (i : ℕ) : ℝ :=
  max (max (input i + ∑ j : Fin i, W i j * forward g P input W j) 0 / P - g) 0
termination_by i
decreasing_by exact j.isLt

/-- The full transformed support of a forward-substituted row. -/
def forwardSupport (g P : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ) (i : ℕ) : ℝ :=
  max (input i + ∑ j : Fin i, W i j * forward g P input W j) 0

/-- Each row obeys the ordinary clipped target at the same proposed pool. -/
theorem forward_target (g P : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ) (i : ℕ) :
    forward g P input W i = max (forwardSupport g P input W i / P - g) 0 := by
  rw [forward, forwardSupport]

/-- Comparison support is nonnegative even for a signed external raw drive. -/
theorem forwardSupport_nonnegative (g P : ℝ) (input : ℕ → ℝ)
    (W : (i : ℕ) → Fin i → ℝ) (i : ℕ) : 0 ≤ forwardSupport g P input W i :=
  le_max_right _ _

/-- RM1.17: every forward activity is nonincreasing in the common pool,
proved successively from all nonnegative incoming links. -/
theorem forward_antitone (g : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (i : ℕ) :
    AntitoneOn (fun P ↦ forward g P input W i) (Ioi 0) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro P hP P' hP' hPP
    have hs : forwardSupport g P' input W i ≤ forwardSupport g P input W i := by
      apply max_le_max _ le_rfl
      apply add_le_add_right
      exact Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
        (ih j j.isLt hP hP' hPP) (hW i j))
    change forward g P' input W i ≤ forward g P input W i
    rw [forward_target, forward_target]
    apply max_le_max _ le_rfl
    apply sub_le_sub_right
    exact (div_le_div_of_nonneg_right hs hP'.le).trans
      (div_le_div_of_nonneg_left (forwardSupport_nonnegative g P input W i) hP hPP)

/-- Every complete raw/transformed support inherits that ordering. -/
theorem forwardSupport_antitone (g : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (i : ℕ) :
    AntitoneOn (fun P ↦ forwardSupport g P input W i) (Ioi 0) := by
  intro P hP P' hP' hPP
  apply max_le_max _ le_rfl
  apply add_le_add_right
  exact Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
    (forward_antitone g input W hW j hP hP' hPP) (hW i j))

/-- Finite forward substitution is continuous at every positive pool,
including points where ReLU or activity changes branch. -/
theorem forward_continuous (g : ℝ) (input : ℕ → ℝ)
    (W : (i : ℕ) → Fin i → ℝ) (i : ℕ) :
    ContinuousOn (fun P ↦ forward g P input W i) (Ioi 0) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hsum : ContinuousOn
        (fun P ↦ ∑ j : Fin i, W i j * forward g P input W j) (Ioi 0) :=
      continuousOn_finsetSum Finset.univ (fun (j : Fin i) _ ↦
        continuousOn_const.mul (ih j j.isLt))
    have hs : ContinuousOn
        (fun P ↦ max (input i + ∑ j : Fin i, W i j * forward g P input W j) 0) (Ioi 0) :=
      fun P hP ↦ (continuousWithinAt_const.add (hsum P hP)).max continuousWithinAt_const
    have he : (fun P ↦ forward g P input W i) =
        (fun P ↦ max (max (input i + ∑ j : Fin i, W i j * forward g P input W j) 0 / P - g) 0) := by
      funext P
      rw [forward]
    rw [he]
    intro P hP
    exact (((hs P hP).div continuousWithinAt_id (ne_of_gt hP)).sub
      continuousWithinAt_const).max continuousWithinAt_const

/-- The full supports remain continuous through every clipping boundary. -/
theorem forwardSupport_continuous (g : ℝ) (input : ℕ → ℝ)
    (W : (i : ℕ) → Fin i → ℝ) (i : ℕ) :
    ContinuousOn (fun P ↦ forwardSupport g P input W i) (Ioi 0) := by
  have hs : ContinuousOn (fun P ↦ ∑ j : Fin i, W i j * forward g P input W j) (Ioi 0) :=
    continuousOn_finsetSum Finset.univ (fun (j : Fin i) _ ↦
      continuousOn_const.mul (forward_continuous g input W j))
  exact fun P hP ↦ (continuousWithinAt_const.add (hs P hP)).max continuousWithinAt_const

/-- Self-consistency uses every support in the finite graph once. -/
def poolResidual (N : ℕ) (σ g P : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ) : ℝ :=
  P - σ - ∑ i : Fin N, forwardSupport g P input W i

/-- The complete-pool residual is strictly increasing, although the
individual activities can have flat zero branches. -/
theorem poolResidual_strict (N : ℕ) (σ g : ℝ) (input : ℕ → ℝ)
    (W : (i : ℕ) → Fin i → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    StrictMonoOn (fun P ↦ poolResidual N σ g P input W) (Ioi 0) := by
  intro P hP P' hP' hPP
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦
    forwardSupport_antitone g input W hW (i : Fin N) hP hP' hPP.le)
  unfold poolResidual
  linarith

/-- The residual is nonpositive at the floor, with no assumption that
any external drive or any balanced activity is positive. -/
theorem poolResidual_floor (N : ℕ) (σ g : ℝ) (input : ℕ → ℝ)
    (W : (i : ℕ) → Fin i → ℝ) : poolResidual N σ g σ input W ≤ 0 := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦
    forwardSupport_nonnegative g σ input W (i : Fin N))
  unfold poolResidual
  linarith

/-- The residual eventually exceeds every real level, uniformly for
all larger proposed pools. This derives unboundedness from the finite graph. -/
theorem poolResidual_unbounded (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ)
    (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ) (hW : ∀ i j, 0 ≤ W i j) (M : ℝ) :
    ∃ P, σ ≤ P ∧ ∀ Q, P ≤ Q → M < poolResidual N σ g Q input W := by
  let P := max σ (M + σ + (∑ i : Fin N, forwardSupport g σ input W i) + 1)
  refine ⟨P,le_max_left _ _,fun Q hQ ↦ ?_⟩
  have hσQ := (le_max_left _ _).trans hQ
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦
    forwardSupport_antitone g input W hW (i : Fin N) hσ (hσ.trans_le hσQ) hσQ)
  have hbound := (le_max_right _ _).trans hQ
  unfold poolResidual
  linarith

/-- RM1.17's self-consistent pool exists uniquely. Continuity and the
opposite endpoint signs are proved from the same forward-substituted graph. -/
theorem fullPool_exists_unique (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ)
    (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    ∃! P, σ ≤ P ∧ poolResidual N σ g P input W = 0 := by
  obtain ⟨R,hR,hpos⟩ := poolResidual_unbounded N hσ g input W hW 0
  have hc : ContinuousOn (fun P ↦ poolResidual N σ g P input W) (Icc σ R) :=
    ((continuousOn_id.sub continuousOn_const).sub
      (continuousOn_finsetSum _ (fun i _ ↦
        forwardSupport_continuous g input W (i : Fin N)))).mono
          (fun _ h ↦ hσ.trans_le h.1)
  obtain ⟨P,hP,hzero⟩ := intermediate_value_Icc hR hc
    ⟨poolResidual_floor N σ g input W, (hpos R le_rfl).le⟩
  refine ⟨P,⟨hP.1,hzero⟩,fun Q hQ ↦ ?_⟩
  exact (poolResidual_strict N σ g input W hW).injOn
    (hσ.trans_le hQ.1) (hσ.trans_le hP.1) (hQ.2.trans hzero.symm)

/-- The unique pool computed by the preceding existence theorem. -/
def fullPool (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ)
    (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ) (hW : ∀ i j, 0 ≤ W i j) : ℝ :=
  (fullPool_exists_unique N hσ g input W hW).choose

/-- The computed pool satisfies the complete finite support equation. -/
theorem fullPool_spec (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ)
    (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    σ ≤ fullPool N hσ g input W hW ∧
      fullPool N hσ g input W hW = σ +
        ∑ i : Fin N, forwardSupport g (fullPool N hσ g input W hW) input W i := by
  have hp := (fullPool_exists_unique N hσ g input W hW).choose_spec.1
  change σ ≤ fullPool N hσ g input W hW ∧
    poolResidual N σ g (fullPool N hσ g input W hW) input W = 0 at hp
  refine ⟨hp.1,?_⟩
  have he := hp.2
  unfold poolResidual at he
  linarith

/-- Every vertex of the declared finite graph is balanced at the
computed pool, with precisely that graph's complete transformed supports. -/
theorem fullPool_balanced (N : ℕ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ)
    (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ) (hW : ∀ i j, 0 ≤ W i j) (i : Fin N) :
    forward g (fullPool N hσ g input W hW) input W i =
      normalizedTarget σ g
        (fun j : Fin N ↦ forwardSupport g (fullPool N hσ g input W hW) input W j) i := by
  rw [forward_target]
  change max (_ / fullPool N hσ g input W hW - g) 0 =
    max (_ / (σ + ∑ j : Fin N, forwardSupport g (fullPool N hσ g input W hW) input W j) - g) 0
  rw [← (fullPool_spec N hσ g input W hW).2]

/-- Increasing the primitive floor strictly increases the unique
self-consistent common pool, without holding its supports independent. -/
theorem fullPool_strict (N : ℕ) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (increase : σ < σ') (g : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) :
    fullPool N hσ g input W hW < fullPool N hσ' g input W hW := by
  have hp := fullPool_spec N hσ g input W hW
  have hq := fullPool_spec N hσ' g input W hW
  by_contra hh
  have hle := le_of_not_gt hh
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) ↦
    forwardSupport_antitone g input W hW (i : Fin N)
      (hσ'.trans_le hq.1) (hσ.trans_le hp.1) hle)
  linarith [hp.2,hq.2]

/-- Every balanced activity is nonincreasing as the floor rises.
Together with the exact count and depth tests this proves the claimed loss
ordering on the finite feedforward comparison. -/
theorem balanced_forward_antitone (N : ℕ) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (increase : σ ≤ σ') (g : ℝ) (input : ℕ → ℝ) (W : (i : ℕ) → Fin i → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (i : Fin N) :
    forward g (fullPool N hσ' g input W hW) input W i ≤
      forward g (fullPool N hσ g input W hW) input W i := by
  rcases increase.eq_or_lt with he | hl
  · subst σ'
    rfl
  · exact forward_antitone g input W hW i
      (hσ.trans_le (fullPool_spec N hσ g input W hW).1)
      (hσ'.trans_le (fullPool_spec N hσ' g input W hW).1)
      (fullPool_strict N hσ hσ' hl g input W hW).le

end
end MindFormal.LoadRegions
