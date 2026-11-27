import MindFormal.Tools.A699Shared.LocalExact
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology Metric AffineMap
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite piecewise C¹ paths in an open domain, represented by smooth
pieces, concatenation and reversal. Integrals below are Mathlib's actual
curve integrals, including the changes of parameter at joins. -/
inductive PiecewiseSmooth (U : Set E) : {a b : E} → Path a b → Prop
  | smooth {a b} (γ : Path a b) (hγ : ContDiffOn ℝ 1 γ.extend I)
      (hU : ∀ t, γ t ∈ U) : PiecewiseSmooth U γ
  | join {a b c} {γ : Path a b} {η : Path b c}
      (hγ : PiecewiseSmooth U γ) (hη : PiecewiseSmooth U η) :
      PiecewiseSmooth U (γ.trans η)
  | reverse {a b} {γ : Path a b} (hγ : PiecewiseSmooth U γ) :
      PiecewiseSmooth U γ.symm

namespace PiecewiseSmooth
variable {U : Set E} {a b : E} {γ : Path a b}

theorem range_subset (hγ : PiecewiseSmooth U γ) : ∀ t, γ t ∈ U := by
  induction hγ with
  | smooth γ _ hU => exact hU
  | join hγ hη ihγ ihη =>
    intro t
    simp only [Path.trans_apply]
    split_ifs <;> first | apply ihγ | apply ihη
  | reverse hγ ih => intro t; exact ih _

theorem source_mem (hγ : PiecewiseSmooth U γ) : a ∈ U := by
  simpa using hγ.range_subset 0

theorem target_mem (hγ : PiecewiseSmooth U γ) : b ∈ U := by
  simpa using hγ.range_subset 1

theorem segment (h : segment ℝ a b ⊆ U) :
    PiecewiseSmooth U (Path.segment a b) := by
  refine .smooth _ ((contDiff_lineMap a b).contDiffOn.congr
    (Path.eqOn_extend_segment a b)) ?_
  intro t
  exact h (lineMap_mem_segment ℝ a b t.property)

theorem refl (ha : a ∈ U) : PiecewiseSmooth U (Path.refl a) := by
  simpa using segment (U := U) (a := a) (b := a) (by simpa)

theorem integrable {ω : E → E →L[ℝ] ℝ} (hγ : PiecewiseSmooth U γ)
    (hω : ContinuousOn ω U) : CurveIntegrable ω γ := by
  induction hγ with
  | smooth γ hγ hU => exact hω.curveIntegrable_of_contDiffOn hγ hU
  | join _ _ ihγ ihη => exact ihγ.trans ihη
  | reverse _ ih => exact ih.symm

/-- The fundamental theorem on every finite piecewise smooth path,
with no restrictions on how its smooth pieces meet. -/
theorem integral_primitive {ω : E → E →L[ℝ] ℝ} {F : E → ℝ}
    (hγ : PiecewiseSmooth U γ) (hω : ContinuousOn ω U)
    (hF : ∀ x ∈ U, HasFDerivAt F (ω x) x) :
    curveIntegral ω γ = F b - F a := by
  induction hγ with
  | smooth γ hγ hU =>
    have hFin : ContinuousOn F U := fun x hx ↦
      (hF x hx).continuousAt.continuousWithinAt
    have heU (t : ℝ) (ht : t ∈ I) : γ.extend t ∈ U := by
      rw [Path.extend_apply γ ht]
      exact hU _
    have hc : ContinuousOn (F ∘ γ.extend) I :=
      hFin.comp hγ.continuousOn heU
    have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        HasDerivAt (F ∘ γ.extend) (curveIntegralFun ω γ t) t := by
      rw [curveIntegralFun_def]
      apply (hF _ (heU _ ⟨ht.1.le, ht.2.le⟩)).comp_hasDerivAt
      exact (hγ.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
        |>.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    simpa [curveIntegral_def] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd
        (hω.curveIntegrable_of_contDiffOn hγ hU)
  | join hγ hη ihγ ihη =>
    rw [curveIntegral_trans (hγ.integrable hω) (hη.integrable hω), ihγ, ihη]
    ring
  | reverse _ ih => rw [curveIntegral_symm, ih]; ring

end PiecewiseSmooth

/-- Every two points of a connected open set can be joined by a finite
piecewise smooth path. The proof builds its reachable component using
short line segments, then uses connectedness. -/
theorem exists_piecewiseSmooth {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) {a b : E} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ γ : Path a b, PiecewiseSmooth U γ := by
  classical
  let R : Set E := {y | ∃ γ : Path a y, PiecewiseSmooth U γ}
  have hop : IsOpen R := by
    rw [Metric.isOpen_iff]
    rintro y ⟨γ, hγ⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU y hγ.target_mem
    refine ⟨r, hr, ?_⟩
    intro z hz
    exact ⟨γ.trans (Path.segment y z), hγ.join (.segment
      ((convex_ball y r).segment_subset (mem_ball_self hr) hz |>.trans hrU))⟩
  have hnot : IsOpen (U \ R) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hy, hny⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU y hy
    refine ⟨r, hr, ?_⟩
    intro z hz
    refine ⟨hrU hz, ?_⟩
    rintro ⟨γ, hγ⟩
    exact hny ⟨γ.trans (Path.segment z y), hγ.join (.segment
      ((convex_ball y r).segment_subset hz (mem_ball_self hr) |>.trans hrU))⟩
  have hall : U ⊆ R := hconn.subset_left_of_subset_union hop hnot
    (Set.disjoint_left.mpr fun _ hx hx' ↦ hx'.2 hx)
    (by intro x hx; by_cases h : x ∈ R <;> simp [h, hx])
    ⟨a, ha, Path.refl a, PiecewiseSmooth.refl ha⟩
  exact hall hb

/-- Zero circulation on all closed finite piecewise smooth curves. -/
def ZeroPeriods (U : Set E) (ω : E → E →L[ℝ] ℝ) : Prop :=
  ∀ (x : E) (γ : Path x x), PiecewiseSmooth U γ → curveIntegral ω γ = 0

theorem primitive_zeroPeriods {U : Set E} {ω : E → E →L[ℝ] ℝ}
    (hω : ContinuousOn ω U) {F : E → ℝ}
    (hF : ∀ x ∈ U, HasFDerivAt F (ω x) x) : ZeroPeriods U ω := by
  intro x γ hγ
  simpa using hγ.integral_primitive hω hF

/-- On a connected open domain, a continuous one-form with zero closed
curve integrals has a potential. The construction chooses paths from one
base point; short segment append identities prove its derivative. This
includes domains with holes and continuous nonsmooth branch averages. -/
theorem primitive_of_zeroPeriods {U : Set E} {ω : E → E →L[ℝ] ℝ}
    (hU : IsOpen U) (hconn : IsConnected U) (hω : ContinuousOn ω U)
    (hp : ZeroPeriods U ω) :
    ∃ F : E → ℝ, ∀ x ∈ U, HasFDerivAt F (ω x) x := by
  classical
  obtain ⟨a, ha⟩ := hconn.nonempty
  choose path hpath using fun x : U ↦
    exists_piecewiseSmooth hU hconn.isPreconnected ha x.property
  let f : U → ℝ := fun x ↦ curveIntegral ω (path x)
  let F : E → ℝ := Function.extend Subtype.val f (fun _ ↦ 0)
  have hF (x : U) : F x = curveIntegral ω (path x) :=
    Subtype.val_injective.extend_apply f (fun _ ↦ 0) x
  have hind {x y : U} (γ : Path (x : E) (y : E)) (hγ : PiecewiseSmooth U γ) :
      F y = F x + curveIntegral ω γ := by
    have hzero := hp a (((path x).trans γ).trans (path y).symm)
      (((hpath x).join hγ).join (hpath y).reverse)
    rw [curveIntegral_trans ((hpath x).integrable hω |>.trans (hγ.integrable hω))
      ((hpath y).integrable hω).symm,
      curveIntegral_trans ((hpath x).integrable hω) (hγ.integrable hω),
      curveIntegral_symm] at hzero
    rw [hF x, hF y]
    linarith
  refine ⟨F, ?_⟩
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  have hωn : ∀ᶠ z in 𝓝 x, ContinuousAt ω z := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact (hω z hz).continuousAt (hU.mem_nhds hz)
  apply HasFDerivAt.congr_of_eventuallyEq
    ((HasFDerivAt.curveIntegral_segment_source' hωn).const_add (F x))
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact hind (x := ⟨x, hx⟩) (y := ⟨y, hrU hy⟩) (Path.segment x y)
    (.segment ((convex_ball x r).segment_subset (mem_ball_self hr) hy |>.trans hrU))

theorem exact_iff_zeroPeriods {U : Set E} {ω : E → E →L[ℝ] ℝ}
    (hU : IsOpen U) (hconn : IsConnected U) (hω : ContinuousOn ω U) :
    (∃ F : E → ℝ, ∀ x ∈ U, HasFDerivAt F (ω x) x) ↔ ZeroPeriods U ω :=
  ⟨fun ⟨_, hF⟩ ↦ primitive_zeroPeriods hω hF,
    primitive_of_zeroPeriods hU hconn hω⟩

/-- The potential of a continuous one-form is continuously differentiable. -/
theorem primitive_contDiff {U : Set E} {ω : E → E →L[ℝ] ℝ} {F : E → ℝ}
    (hU : IsOpen U) (hω : ContinuousOn ω U)
    (hF : ∀ x ∈ U, HasFDerivAt F (ω x) x) : ContDiffOn ℝ 1 F U := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (hF x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hω.congr (fun x hx ↦ (hF x hx).fderiv)

end
end MindFormal.A699Shared
