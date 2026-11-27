import MindFormal.Run.A695LogicPaper.CorePaths

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.NativeCore
noncomputable section
variable {N : ℕ}
open Set
open scoped BigOperators NNReal

structure CoreShape where
  activity : ActivityParameters
  β : ℝ
  μ : ℝ
  traceRate : ℝ

def coreInput (e : Fin N → ℝ) (z : (Core N) → ℝ) (i : Fin N) : ℝ :=
  max (e i+∑ j,z (.inl (i,j))*z (.inr (.inl j))) 0

def coreField (S : CoreShape) (e : Fin N → ℝ) (m : ℝ) (z : (Core N) → ℝ) : (Core N) → ℝ
  | .inl (i,j) => ((1-S.β)*z (.inr (.inr j))*
      (e i-∑ k,z (.inl (i,k))*z (.inr (.inl k)))+
      S.β*z (.inr (.inl i))*(z (.inr (.inr j))-z (.inl (i,j))))*m
  | .inr (.inl i) => S.activity.ν*(normalizedTarget S.activity.σ S.activity.g
      (coreInput e z) i-z (.inr (.inl i)))
  | .inr (.inr i) => S.traceRate*(z (.inr (.inl i))-z (.inr (.inr i)))

/-- Only the core geometry is fixed. Values, residuals, their writers and
native modes are still those of the complete instance. -/
structure CoreGeometry {n : ℕ} (d : MindDriftData (Fin N) n Unit Unit)
    (S : CoreShape) : Prop where
  activity : d.activity = S.activity
  beta : d.β = S.β
  transform : ∀ a,d.transform.ψ a=max a 0
  residue : ∀ r,d.residue r=0
  presence : ∀ r,d.presence r=r ()
  rate : ∀ l,d.rate l=S.traceRate

theorem assembled_core {n : ℕ} (d : MindDriftData (Fin N) n Unit Unit)
    (S : CoreShape) (h : CoreGeometry d S) (u q : Fin N → ℝ)
    (z : MindState (Fin N) n Unit Unit) :
    coreState (assembledDrift d u q z) = coreField S
      (fun i ↦ d.drive (u i) (q i) (mindValue z i))
      (d.gain (fun a b ↦ |assembledResidual d u z a b|)) (coreState z) := by
  have hi : assembledInputs d u q z =
      coreInput (fun i ↦ d.drive (u i) (q i) (mindValue z i)) (coreState z) := by
    funext i
    simp [assembledInputs,rawInput,h.transform,h.residue,coreInput,
      coreState,coreIndex,mindActivity,mindRelation]
  funext k
  rcases k with ⟨i,j⟩ | (i | i)
  all_goals simp [coreState,coreIndex,coreField,assembledDrift,hi,
    mindActivity,mindRelation,mindTrace,
    h.activity,h.beta,h.presence,h.rate]

/-- The neutral complete field at zero focus has the prescribed flat core. -/
theorem neutral_core (d : MindDriftData (Fin N) 1 Unit Unit) (S : CoreShape)
    (h : CoreGeometry d S)
    (hd : ∀ u v,d.drive u 0 v=u) (hm : ∀ z,d.gain z=S.μ)
    (u : Fin N → ℝ) (z : (Core N) → ℝ) :
    coreState (assembledDrift d u 0 (fillCore z)) = coreField S u S.μ z := by
  rw [assembled_core d S h,core_fill,hm]
  simp only [Pi.zero_apply,hd]

theorem coreField_gain (S : CoreShape) (e : Fin N → ℝ) (z : (Core N) → ℝ)
    (k : ℝ) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hk : |k-1| ≤ ε) (hb : ‖coreField S e S.μ z‖ ≤ B) :
    ‖coreField S e (S.μ*k) z-coreField S e S.μ z‖ ≤ ε*B := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε hB)).mpr
  rintro (⟨i,j⟩ | (i | i))
  · have he : (coreField S e (S.μ*k) z-coreField S e S.μ z) (.inl (i,j)) =
        (k-1)*coreField S e S.μ z (.inl (i,j)) := by
      dsimp [coreField]
      ring
    rw [he,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul hk ((norm_le_pi_norm _ _).trans hb) (norm_nonneg _) hε
  · simpa [coreField] using mul_nonneg hε hB
  · simpa [coreField] using mul_nonneg hε hB

/-- The finite constants come from the installed full physical coefficient
bound on zero-filled core states; no value bound or path enclosure is input. -/
theorem coreField_local (d : MindDriftData (Fin N) 1 Unit Unit)
    (S : CoreShape) (h : CoreGeometry d S)
    (hd : ∀ u v,d.drive u 0 v=u) (hm : ∀ z,d.gain z=S.μ)
    (hr : PhysicalCoefficientRegularity d)
    {U R ε : ℝ} (hU : 0 ≤ U) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (u e : Fin N → ℝ) (x y : (Core N) → ℝ) (k : ℝ)
    (hu : ‖u‖ ≤ U) (he : ‖e‖ ≤ U) (hun : 0 ≤ u) (hen : 0 ≤ e)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hxr : ∀ i,0 ≤ x (.inr (.inr i))) (hyr : ∀ i,0 ≤ y (.inr (.inr i)))
    (hinput : ‖e-u‖ ≤ 3*ε) (hgain : |k-1| ≤ ε) :
    ‖coreField S e (S.μ*k) x-coreField S u S.μ y‖ ≤
      (fullBoxLipschitz d hr U R:ℝ)*‖x-y‖+
        ε*(3*(fullBoxLipschitz d hr U R:ℝ)+fullBoxDriftBound d hr U R) := by
  let K : ℝ := fullBoxLipschitz d hr U R
  let B : ℝ := fullBoxDriftBound d hr U R
  have hKn : 0 ≤ K := (fullBoxLipschitz d hr U R).coe_nonneg
  have hBn : 0 ≤ B := fullBoxDriftBound_nonneg d hr hU hR
  have hbound : ‖coreField S e S.μ x‖ ≤ B := by
    rw [← neutral_core d S h hd hm]
    exact (core_norm _).trans (physicalDrift_box_bound d hr hU hR e 0 (fillCore x)
      he (by simp) ((fill_norm x).trans hx) hen (by simp) (by
        intro i l
        cases l
        exact hxr i))
  have hdiff : ‖coreField S e S.μ x-coreField S u S.μ y‖ ≤
      K*(3*ε+‖x-y‖) := by
    rw [← neutral_core d S h hd hm,← neutral_core d S h hd hm]
    have hh := physicalDrift_box_difference d hr hU hR e 0 u 0 (fillCore x) (fillCore y)
      he (by simp) ((fill_norm x).trans hx) hu (by simp) ((fill_norm y).trans hy)
      hen hun (by simp) (by simp) (fun i _ ↦ hxr i) (fun i _ ↦ hyr i)
    have hp := core_norm (assembledDrift d e 0 (fillCore x)-assembledDrift d u 0 (fillCore y))
    change ‖coreState (assembledDrift d e 0 (fillCore x))-
      coreState (assembledDrift d u 0 (fillCore y))‖ ≤ _ at hp
    exact (hp.trans hh).trans (by
      simp only [sub_self,norm_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (add_le_add hinput (fill_difference x y)) hKn)
  have hg := coreField_gain S e x k hε hBn hgain hbound
  have ht := norm_sub_le_norm_sub_add_norm_sub (coreField S e (S.μ*k) x) (coreField S e S.μ x)
    (coreField S u S.μ y)
  dsimp only [K,B] at *
  nlinarith

end
end MindFormal.A695LogicPaper.NativeCore
