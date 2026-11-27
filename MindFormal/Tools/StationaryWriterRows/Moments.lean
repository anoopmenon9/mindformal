import MindFormal.Tools.StationaryWriterRows.Linear
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.StationaryWriterRows
noncomputable section
open MeasureTheory
open scoped BigOperators
variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- Random coefficients of the complete writer, with no independence or
factorization assumptions. In the chapter application these are the actual
gain, presences, activities, teaching drive and complete incoming row. -/
structure RowData (Ω I : Type*) where
  M : Ω → ℝ
  C : Ω → I → ℝ
  x : Ω → I → ℝ
  W : Ω → I → ℝ
  e : Ω → ℝ

namespace RowData
variable (R : RowData Ω I) (μ : Measure Ω)
def mean : I → ℝ := fun j ↦ ∫ ω, R.W ω j ∂μ
abbrev G : Matrix I I ℝ := fun j k ↦ ∫ ω, R.M ω * R.C ω j * R.x ω k ∂μ
def f : I → ℝ := fun j ↦ ∫ ω, R.M ω * R.C ω j * R.e ω ∂μ
def d (i : I) : ℝ := ∫ ω, R.M ω * R.x ω i ∂μ
def h (i : I) : I → ℝ := fun j ↦ ∫ ω, R.M ω * R.x ω i * R.C ω j ∂μ
def Kcor : I → ℝ := fun j ↦ ∫ ω,
  R.M ω * R.C ω j * (∑ k, R.x ω k * (R.W ω k - R.mean μ k)) ∂μ
def Kbind (i : I) : I → ℝ := fun j ↦ ∫ ω,
  R.M ω * R.x ω i * (R.W ω j - R.mean μ j) ∂μ
def drift (β : ℝ) (i j : I) (ω : Ω) : ℝ :=
  R.M ω * (R.C ω j * ((1 - β) * R.e ω + β * R.x ω i) -
    ((1 - β) * R.C ω j * (∑ k, R.x ω k * R.W ω k) +
      β * R.x ω i * R.W ω j))

/-- Exactly the finite product moments used below; the gain stays inside
every product, including each centered relation correlation. -/
structure Moments (i : I) : Prop where
  W : ∀ j, Integrable (fun ω ↦ R.W ω j) μ
  G : ∀ j k, Integrable (fun ω ↦ R.M ω * R.C ω j * R.x ω k) μ
  f : ∀ j, Integrable (fun ω ↦ R.M ω * R.C ω j * R.e ω) μ
  d : Integrable (fun ω ↦ R.M ω * R.x ω i) μ
  h : ∀ j, Integrable (fun ω ↦ R.M ω * R.x ω i * R.C ω j) μ
  cor : ∀ j k, Integrable (fun ω ↦ R.M ω * R.C ω j * R.x ω k * R.W ω k) μ
  bind : ∀ j, Integrable (fun ω ↦ R.M ω * R.x ω i * R.W ω j) μ

variable {R μ} {i : I} (H : R.Moments μ i)
include H

theorem correction_decomposition (j : I) :
    (∫ ω, R.M ω * R.C ω j * (∑ k, R.x ω k * R.W ω k) ∂μ) =
      (∑ k, R.G μ j k * R.mean μ k) + R.Kcor μ j := by
  have hc : ∀ k, Integrable
      (fun ω ↦ R.M ω * R.C ω j * R.x ω k * (R.W ω k - R.mean μ k)) μ := by
    intro k
    convert (H.cor j k).sub ((H.G j k).mul_const (R.mean μ k)) using 1
    ext ω
    simp only [Pi.sub_apply]
    ring
  have expand (ω : Ω) : R.M ω * R.C ω j * (∑ k, R.x ω k * R.W ω k) =
      ∑ k, R.M ω * R.C ω j * R.x ω k * R.W ω k := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  have expandc (ω : Ω) :
      R.M ω * R.C ω j * (∑ k, R.x ω k * (R.W ω k - R.mean μ k)) =
      ∑ k, R.M ω * R.C ω j * R.x ω k * (R.W ω k - R.mean μ k) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  simp only [Kcor, expand, expandc]
  rw [integral_finsetSum _ (fun k _ ↦ H.cor j k), integral_finsetSum _ (fun k _ ↦ hc k)]
  simp_rw [show ∀ k, (fun ω ↦ R.M ω * R.C ω j * R.x ω k *
      (R.W ω k - R.mean μ k)) =
      (fun ω ↦ R.M ω * R.C ω j * R.x ω k * R.W ω k -
        (R.M ω * R.C ω j * R.x ω k) * R.mean μ k) from
    fun k ↦ funext fun ω ↦ by ring]
  simp_rw [integral_sub (H.cor j _) ((H.G j _).mul_const _), integral_mul_const]
  simp only [G]
  rw [Finset.sum_sub_distrib]
  ring

omit [Fintype I] in
theorem binding_decomposition (j : I) :
    (∫ ω, R.M ω * R.x ω i * R.W ω j ∂μ) =
      R.d μ i * R.mean μ j + R.Kbind μ i j := by
  unfold Kbind d
  simp_rw [mul_sub]
  rw [integral_sub (H.bind j) (H.d.mul_const _), integral_mul_const]
  ring

theorem mean_balance (β : ℝ)
    (hz : ∀ j, (∫ ω, R.drift β i j ω ∂μ) = 0) :
    rowMap (R.G μ).mulVecLin (R.d μ i) β (R.mean μ) =
      rowRHS (R.f μ - R.Kcor μ) (R.h μ i - R.Kbind μ i) β := by
  have hcor (j : I) : Integrable
      (fun ω ↦ R.M ω * R.C ω j * (∑ k, R.x ω k * R.W ω k)) μ := by
    convert integrable_finsetSum Finset.univ (fun k _ ↦ H.cor j k) using 1
    funext ω
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  have heq (j : I) : (∫ ω, R.drift β i j ω ∂μ) =
      (1 - β) * R.f μ j + β * R.h μ i j -
      ((1 - β) * ((∑ k, R.G μ j k * R.mean μ k) + R.Kcor μ j) +
        β * (R.d μ i * R.mean μ j + R.Kbind μ i j)) := by
    have hd : R.drift β i j = fun ω ↦
        ((1 - β) * (R.M ω * R.C ω j * R.e ω) +
          β * (R.M ω * R.x ω i * R.C ω j)) -
        ((1 - β) * (R.M ω * R.C ω j * (∑ k, R.x ω k * R.W ω k)) +
          β * (R.M ω * R.x ω i * R.W ω j)) := by
      funext ω; unfold drift; ring
    rw [hd]
    have hF : Integrable (fun ω ↦ (1 - β) * (R.M ω * R.C ω j * R.e ω) +
        β * (R.M ω * R.x ω i * R.C ω j)) μ :=
      ((H.f j).const_mul (1 - β)).add ((H.h j).const_mul β)
    have hQ : Integrable (fun ω ↦ (1 - β) *
        (R.M ω * R.C ω j * (∑ k, R.x ω k * R.W ω k)) +
        β * (R.M ω * R.x ω i * R.W ω j)) μ :=
      ((hcor j).const_mul (1 - β)).add ((H.bind j).const_mul β)
    rw [integral_sub hF hQ,
      integral_add ((H.f j).const_mul (1 - β)) ((H.h j).const_mul β),
      integral_add ((hcor j).const_mul (1 - β)) ((H.bind j).const_mul β)]
    simp only [integral_const_mul]
    rw [correction_decomposition H j, binding_decomposition H j]
    rfl
  ext j
  have he := heq j
  rw [hz j] at he
  change (1 - β) * (∑ k, R.G μ j k * R.mean μ k) +
    (β * R.d μ i) * R.mean μ j =
      (1 - β) * (R.f μ j - R.Kcor μ j) + β * (R.h μ i j - R.Kbind μ i j)
  linarith

end RowData
end
end MindFormal.StationaryWriterRows
