import MindFormal.Run.RedundantPrice.Convolution

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Exact conditional comparisons for 18.20.2--.3. A complete verified
learning reference is used at its literal equation; the moving MK16.4 path
is not identified with a constant-support rational curve. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The held curve follows from the complete verified reference equation. -/
theorem verified_held {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (i : Fin N) (t0 t c : ℝ)
    (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ H)
    (hc : ∀ s ∈ Ioc t0 t,R.target i s=c) :
    mindActivity (R.path.IccExtend H.coe_nonneg t) i=
      held d.activity.ν (t-t0) (mindActivity (R.path.IccExtend H.coe_nonneg t0) i) c := by
  rw [show mindActivity (R.path.IccExtend H.coe_nonneg t) i=
    R.path.IccExtend H.coe_nonneg t (.inr (.inl i)) from rfl,
    learningReference_activity_const R i h0 ht hH hc]
  unfold referenceActivity held mindActivity
  ring

/-- Clipping and unequal entering activities remain explicit even before (3.1). -/
theorem verified_display {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (a r : Fin N) (t0 t zA zR P g va vr : ℝ)
    (h0 : 0 ≤ t0) (ht : t0 ≤ t) (hH : t ≤ H)
    (ha : ∀ s ∈ Ioc t0 t,R.target a s=max (zA/P-g) 0)
    (hr : ∀ s ∈ Ioc t0 t,R.target r s=max (zR/P-g) 0) :
    (mindActivity (R.path.IccExtend H.coe_nonneg t) a+va)-
      (mindActivity (R.path.IccExtend H.coe_nonneg t) r+vr)=
    displayContrast d.activity.ν (t-t0)
      (mindActivity (R.path.IccExtend H.coe_nonneg t0) a)
      (mindActivity (R.path.IccExtend H.coe_nonneg t0) r) zA zR P g (va-vr) := by
  rw [verified_held R a t0 t _ h0 ht hH ha,verified_held R r t0 t _ h0 ht hH hr]
  unfold displayContrast
  ring

/-- All branch qualifications, the exact threshold, both directions and degenerate
exposure are present. Positive ν,d,V and nonnegative H,L are the source domain;
the algebraic identities remain valid on the larger displayed binders. -/
def ExactLoad : Prop :=
  (∀ ν H x zA zR P0 L g V : ℝ,g ≤ zA/(P0+L) → g ≤ zR/(P0+L) →
    displayContrast ν H x x zA zR (P0+L) g V=
      V-(1-Real.exp (-ν*H))*(zR-zA)/(P0+L)) ∧
  (∀ ν H d P0 L V : ℝ,0 < P0+L → 0 < V →
    (0 < V-(1-Real.exp (-ν*H))*d/(P0+L) ↔
      (1-Real.exp (-ν*H))*d/V-P0 < L)) ∧
  (∀ ν H d P0 L V : ℝ,P0+L ≠ 0 →
    HasDerivAt (fun l ↦ V-(1-Real.exp (-ν*H))*d/(P0+l))
      ((1-Real.exp (-ν*H))*d/(P0+L)^2) L) ∧
  (∀ ν H d P0 L : ℝ,0 < ν → 0 < H → 0 < d → 0 < P0+L →
    0 < (1-Real.exp (-ν*H))*d/(P0+L)^2) ∧
  (∀ ν d P0 L : ℝ,(1-Real.exp (-ν*0))*d/(P0+L)^2=0) ∧
  (∀ ν H xA xR zA zR P g V : ℝ,
    displayContrast ν H xR xA zR zA P g (-V)=-displayContrast ν H xA xR zA zR P g V) ∧
  (∀ ν H xA xR zA zR P g V : ℝ,g ≤ zA/P → g ≤ zR/P →
    displayContrast ν H xA xR zA zR P g V=
      Real.exp (-ν*H)*(xA-xR)+V-(1-Real.exp (-ν*H))*(zR-zA)/P)

theorem exact_load : ExactLoad :=
  ⟨matched_formula,strict_load_iff,load_derivative,
    fun _ _ _ _ _ hν hH hd hp ↦ load_derivative_positive hν hH hd hp,
    by intro ν d P0 L; simp,opposed_roles,positive_branch⟩

/-- Formula (3.2), the equality at the awareness boundary, and a separate
cue-error allowance. Its entering term is never discarded. -/
def ExactAwareness : Prop :=
  (∀ ν H x z P0 L g : ℝ,0 < ν →
    expConv ν x (fun _ ↦ max (z/(P0+L)-g) 0) H=
      Real.exp (-ν*H)*x+(1-Real.exp (-ν*H))*max (z/(P0+L)-g) 0) ∧
  (∀ ν H x z P0 L g α : ℝ,0 < ν →
    (α ≤ expConv ν x (fun _ ↦ max (z/(P0+L)-g) 0) H ↔
      α ≤ Real.exp (-ν*H)*x+(1-Real.exp (-ν*H))*max (z/(P0+L)-g) 0)) ∧
  (∀ x xb E α : ℝ,|x-xb| ≤ E →
    (α+E ≤ xb → α ≤ x) ∧ (xb+E < α → x < α))

theorem exact_awareness : ExactAwareness := by
  refine ⟨cue_formula,?_,fun _ _ _ _ h ↦ awareness_transfer h⟩
  intro ν H x z P0 L g α hν
  rw [cue_formula ν H x z P0 L g hν]

end
end MindFormal.RedundantPrice
