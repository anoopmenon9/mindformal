import MindFormal.Chapters.Ch10.Native
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.Logic
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem indistinguishable_errors (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hab : Disjoint A B) :
    1 ≤ μ.real Aᶜ + μ.real Bᶜ := by
  have he := measureReal_union hab hB (μ := μ)
  have hu : μ.real (A ∪ B) ≤ 1 := measureReal_le_one
  have ha := probReal_add_probReal_compl (μ := μ) hA
  have hb := probReal_add_probReal_compl (μ := μ) hB
  linarith

theorem binary_equal_prior (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set Ω} (hA : MeasurableSet A) {δ : ℝ} (hd : |μ.real A-ν.real A| ≤ δ) :
    (μ.real Aᶜ + ν.real A)/2 ≤ (1+δ)/2 := by
  have ha := probReal_add_probReal_compl (μ := μ) hA
  have hh := abs_le.mp hd
  linarith [hh.1]

theorem equal_law_errors {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hLaw : μ = ν)
    {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) (hab : Disjoint A B) :
    1 ≤ μ.real Aᶜ + ν.real Bᶜ := by
  subst ν
  exact indistinguishable_errors μ hA hB hab

theorem support_excludes_exact_decoder {D : Type*} (μ ν : Measure Ω)
    (R₀ R₁ : Ω → D) (decode : D → Option Bool)
    (support : ∀ d, 0 < μ {ω | R₀ ω = d} ∧ 0 < ν {ω | R₁ ω = d})
    (terminatesSomewhere : ∃ d b, decode d = some b) :
    0 < μ {ω | decode (R₀ ω) = some true} ∨
      0 < ν {ω | decode (R₁ ω) = some false} := by
  obtain ⟨d,b,hd⟩ := terminatesSomewhere
  cases b
  · right
    exact (support d).2.trans_le (measure_mono fun ω hω ↦ by
      change R₁ ω = d at hω
      change decode (R₁ ω) = some false
      rw [hω,hd])
  · left
    exact (support d).1.trans_le (measure_mono fun ω hω ↦ by
      change R₀ ω = d at hω
      change decode (R₀ ω) = some true
      rw [hω,hd])

theorem unit_cube_impossible (p : Fin 8 → ℝ) (hbase : 0 < p 0) (hcap : p 7 ≤ 1)
    (h1 : p 1-p 0 = 0) (h2 : p 2-p 0 = 0) (h4 : p 4-p 0 = 0)
    (h3 : p 3-p 1-p 2+p 0 = 0) (h5 : p 5-p 1-p 4+p 0 = 0)
    (h6 : p 6-p 2-p 4+p 0 = 0) :
    p 7-p 3-p 5-p 6+p 1+p 2+p 4-p 0 ≠ 1 := by
  intro h7
  linarith

variable {N n : ℕ} {T Λ J : Type*} [Fintype T] [Fintype Λ] [Fintype J]

/-- A truth annotation is metadata on a complete physical experiment, not a drive or a value. -/
structure AnnotatedExperiment where
  physical : StateExperiment Ω N n T Λ J
  truth : Fin N → Bool

def AnnotatedExperiment.history (A : AnnotatedExperiment (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (ω : Ω) (H : ℝ≥0) :=
  ((ownGlobal A.physical ω).state,
    fun k ↦ (ownGlobal A.physical ω).finiteEvent H false k,
    fun k ↦ (ownGlobal A.physical ω).finiteEvent H true k)

theorem truth_blind_history (A B : AnnotatedExperiment (Ω := Ω) (N := N) (n := n)
    (T := T) (Λ := Λ) (J := J)) (samePhysical : A.physical = B.physical) (ω : Ω) (H : ℝ≥0) :
    A.history ω H = B.history ω H := by
  simp only [AnnotatedExperiment.history,samePhysical]

theorem truth_blind_law {Y : Type*} [MeasurableSpace Y]
    (A B : AnnotatedExperiment (Ω := Ω) (N := N) (n := n) (T := T) (Λ := Λ) (J := J))
    (samePhysical : A.physical = B.physical) (H : ℝ≥0)
    (read : (C(ℝ, MindState (Fin N) n T Λ) × (ℕ → Option (ℝ × Fin N)) ×
      (ℕ → Option (ℝ × Fin N))) → Y) :
    A.physical.ground.μ.map (fun ω ↦ read (A.history ω H)) =
      B.physical.ground.μ.map (fun ω ↦ read (B.history ω H)) := by
  simp only [AnnotatedExperiment.history,samePhysical]

end
end MindFormal.Logic
