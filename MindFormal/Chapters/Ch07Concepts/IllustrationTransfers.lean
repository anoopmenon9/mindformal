import MindFormal.Chapters.Ch07Concepts.FiniteProtocols
import MindFormal.Chapters.Ch07Concepts.IllustrationAlgebra
set_option linter.style.header false
set_option linter.style.whitespace false

/-! Finite instruments of 10.21–10.26 on the existing own-noise learning
applications. Primitive scoring is always applied to the actual native vector.
Reference calibration identities are about the declared map, never an observed
record, a release, a conditional chance or an actual mean. -/
namespace MindFormal.Concepts
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

theorem native_family_centers {ι : Type*} (C : ι → StateLearning Ω N n T Λ J)
    (contained : ∀ i, (C i).Contained) (input : ∀ i, (C i).control.εu=0) {K : ℕ}
    (label : ι → Ω → Fin K → Fin N) (lo hi : ι → Ω → Fin K → ℝ)
    (w : ∀ i, ∀ z ∈ (C i).run.good, ∀ q,
      LearningWindowMargins (C i).run z (label i z q) (lo i z q) (hi i z q))
    (initial : ∀ i z (hz : z ∈ (C i).run.good) (h : 0<K),
      (w i z hz ⟨0,h⟩).phase ≤ 0)
    (next : ∀ i z (hz : z ∈ (C i).run.good) (q : Fin K) (h : q.val+1<K),
      (w i z hz ⟨q.val+1,h⟩).phase ≤ lo i z q+(C i).run.data.pause false ∧
      hi i z q+(C i).run.data.pause false ≤ hi i z ⟨q.val+1,h⟩)
    (code : ι → Ω → (Fin K → Fin N ⊕ Unit) → ℝ)
    (meas : ∀ i, Measurable (Function.uncurry (code i)))
    {a b : ℝ} (hab : a≤b) (range : ∀ i z v, code i z v ∈ Icc a b)
    (r : ι → ℝ)
    (calibration : ∀ i z,
      (consecutivePlan (C i).run K (label i) (lo i) (hi i)).predicted (code i) z=r i) :
    (∀ i, ∀ᵐ z ∂(C i).run.data.μ,
      z ∈ (C i).run.good → (C i).experiment.OnOwnNoise z (C i).horizon) ∧
    (∀ i, |(∫ z, (consecutivePlan (C i).run K (label i) (lo i) (hi i)).read
      (code i) z ∂(C i).run.data.μ)-r i| ≤ (b-a)*(C i).control.failure) := by
  have h i := native_score_center (C i) (contained i) (input i) (label i) (lo i) (hi i)
    (w i) (initial i) (next i) (code i) (meas i) hab (range i) (calibration i)
  exact ⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩

/-- The four-arm comparison works for different prepared-state laws.
No equality of random-board reference counts or zero residual skill gap is used. -/
theorem reconstruction_mean_margins (actual reference ε : Fin 4 → ℝ)
    {pieces : ℝ} (bounds : ∀ i, |actual i-reference i|≤pieces*ε i) :
    reference 0-reference 1-pieces*(ε 0+ε 1) ≤ actual 0-actual 1 ∧
    (reference 0-reference 1)-(reference 2-reference 3)-pieces*∑ i,ε i ≤
      (actual 0-actual 1)-(actual 2-actual 3) := by
  have h₀ := abs_le.mp (bounds 0)
  have h₁ := abs_le.mp (bounds 1)
  have h₂ := abs_le.mp (bounds 2)
  have h₃ := abs_le.mp (bounds 3)
  simp [Fin.sum_univ_succ] at *
  constructor <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

theorem prototype_error_margin {novel prototype d εb εp : ℝ}
    (hb : |novel-d|≤εb) (hp : |prototype|≤εp) :
    d-εb-εp ≤ novel-prototype := by
  have hb' := (abs_le.mp hb).1
  have hp' := (abs_le.mp hp).2
  linarith

theorem old_prototype_tie {old prototype εo εp : ℝ}
    (ho : |old|≤εo) (hp : |prototype|≤εp) :
    |old-prototype|≤εo+εp := by
  exact (abs_sub old prototype).trans (add_le_add ho hp)

theorem abx_native_gap {across within εa εw pA : ℝ}
    (ha : |across-1|≤εa) (hw : |within-pA|≤εw) :
    1-pA-εa-εw ≤ across-within := by
  have ha' := (abs_le.mp ha).1
  have hw' := (abs_le.mp hw).2
  linarith

/-- VN3.8's exact six reference scores. Native ranges are [1,7], hence
the multiplier six. This algebra is separate from the native derivation. -/
def demandRating : Fin 6 → ℝ := ![5,4,4,2,1,1]

theorem rating_mean_margins (actual ε : Fin 6 → ℝ)
    (bounds : ∀ i, |actual i-demandRating i|≤6*ε i) :
    1-6*(ε 0+ε 1+ε 2+ε 3) ≤ (actual 2-actual 3)-(actual 0-actual 1) ∧
    |actual 4-actual 5|≤6*(ε 4+ε 5) := by
  have h₀ := abs_le.mp (bounds 0)
  have h₁ := abs_le.mp (bounds 1)
  have h₂ := abs_le.mp (bounds 2)
  have h₃ := abs_le.mp (bounds 3)
  have h₄ := abs_le.mp (bounds 4)
  have h₅ := abs_le.mp (bounds 5)
  norm_num [demandRating] at h₀ h₁ h₂ h₃ h₄ h₅
  constructor
  · linarith [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  · exact abs_le.mpr ⟨by linarith [h₄.1,h₅.2],by linarith [h₄.2,h₅.1]⟩

/-- The charged prefix is ordinary score addition; no continuation can
cancel an old error. Equal remaining counts close total order exactly when
the charged prefixes match. -/
theorem prefix_error_identity (prefixI prefixVI remaining : ℕ) :
    (prefixVI+remaining : ℤ)-(prefixI+remaining) = (prefixVI:ℤ)-prefixI ∧
    (prefixVI+remaining=prefixI+remaining ↔ prefixVI=prefixI) := by
  exact ⟨by omega,Nat.add_right_cancel_iff⟩

end
end MindFormal.Concepts
