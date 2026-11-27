import MindFormal.Tools.A617Judgment.EpisodeJumpList
set_option linter.style.header false

/-! Exact integration along the finite episode path. The jump sum and
continuous integral are derived by splitting at the actual event times. -/
namespace MindFormal.A617Judgment.Episodes.FiniteJumps
noncomputable section
open MeasureTheory Filter Set
variable {I : Type*}

def jumpSum (f : I → ℝ → ℝ) (s : I) : List (Event I) → ℝ
  | [] => 0
  | e :: es => f (e.2 s) e.1 - f s e.1 + jumpSum f (e.2 s) es

def segmentIntegral (g : I → ℝ → ℝ) (s : I) : List (Event I) → ℝ → ℝ → ℝ
  | [], a, b => ∫ t in a..b, g s t
  | e :: es, a, b => (∫ t in a..e.1, g s t) + segmentIntegral g (e.2 s) es e.1 b

theorem telescoping (f g : I → ℝ → ℝ) (s : I) (es : List (Event I)) {L H a b : ℝ}
    (ha : a ∈ Icc L H) (hb : b ∈ Icc L H) (he : ∀ e ∈ es, e.1 ∈ Icc L H)
    (hF : ∀ i c d, c ∈ Icc L H → d ∈ Icc L H →
      (∫ t in c..d, g i t) = f i d - f i c) :
    f (evolve s es) b - f s a = segmentIntegral g s es a b + jumpSum f s es := by
  induction es generalizing s a with
  | nil => simpa only [evolve,List.foldl_nil,segmentIntegral,jumpSum,add_zero] using
      (hF s a b ha hb).symm
  | cons e es ih =>
    have ht := he e (by simp)
    have hh := ih (e.2 s) ht (fun e he' ↦ he e (by simp [he']))
    simp only [evolve,List.foldl_cons,segmentIntegral,jumpSum] at hh ⊢
    rw [hF s a e.1 ha ht]
    linarith

theorem through_cons (s : I) (e : Event I) (es : List (Event I)) (t : ℝ) :
    through s (e :: es) t =
      if e.1 ≤ t then through (e.2 s) es t else through s es t := by
  by_cases h : e.1 ≤ t <;> simp [through,h]

theorem through_intervalIntegrable (g : I → ℝ → ℝ) (s : I)
    (es : List (Event I)) {a b : ℝ} (hg : ∀ i, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t ↦ g (through s es t) t) volume a b := by
  induction es generalizing s with
  | nil => exact hg s
  | cons e es ih =>
    rw [intervalIntegrable_iff]
    have h1 := (ih (e.2 s)).def'
    have h2 := (ih s).def'
    change Integrable (fun t ↦ g (through s (e :: es) t) t)
      (volume.restrict (Set.uIoc a b))
    apply (Integrable.piecewise (s := Ici e.1) measurableSet_Ici
      h1.integrableOn h2.integrableOn).congr
    filter_upwards [] with t
    by_cases h : e.1 ≤ t <;> simp [Set.piecewise,through_cons,h]

theorem segmentIntegral_eq (g : I → ℝ → ℝ) (s : I) (es : List (Event I)) {a b : ℝ}
    (hab : a ≤ b) (ht : es.Pairwise (fun e f ↦ e.1 < f.1))
    (he : ∀ e ∈ es, e.1 ∈ Icc a b)
    (hg : ∀ i, IntervalIntegrable (g i) volume a b) :
    segmentIntegral g s es a b = ∫ t in a..b, g (through s es t) t := by
  induction es generalizing s a with
  | nil => rfl
  | cons e es ih =>
    have he' := he e (by simp)
    obtain ⟨hfirst,htail⟩ := List.pairwise_cons.1 ht
    have hsub : Set.uIcc e.1 b ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab,Set.uIcc_of_le he'.2]
      exact Icc_subset_Icc he'.1 le_rfl
    have hgt : ∀ i, IntervalIntegrable (g i) volume e.1 b :=
      fun i ↦ (hg i).mono_set hsub
    have hex : ∀ f ∈ es, f.1 ∈ Icc e.1 b := fun f hf ↦
      ⟨(hfirst f hf).le,(he f (by simp [hf])).2⟩
    have hh := ih (e.2 s) he'.2 htail hex hgt
    simp only [segmentIntegral]
    rw [hh]
    have hw := through_intervalIntegrable g s (e :: es) hg
    have hleft : IntervalIntegrable (fun t ↦ g (through s (e :: es) t) t) volume a e.1 :=
      hw.mono_set (by
        rw [Set.uIcc_of_le hab,Set.uIcc_of_le he'.1]
        exact Icc_subset_Icc le_rfl he'.2)
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft (hw.mono_set hsub)]
    congr 1
    · apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne e.1] with t hne ht
      rw [Set.uIoc_of_le he'.1] at ht
      have htt : t < e.1 := lt_of_le_of_ne ht.2 hne
      have hn : ∀ f ∈ e :: es, t < f.1 := by
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact htt
        · exact htt.trans (hfirst f hf)
      rw [through_none s (e :: es) t hn]
    · apply intervalIntegral.integral_congr_ae
      filter_upwards [] with t ht
      rw [Set.uIoc_of_le he'.2] at ht
      rw [through_cons,ite_eq_left ht.1.le]

/-- Finite episode paths satisfy the exact continuous-plus-jump identity.
The hypotheses are ordinary calculus on the continuous coordinates. -/
theorem chain_rule (f g : I → ℝ → ℝ) (s : I) (es : List (Event I)) {a b : ℝ}
    (hab : a ≤ b) (ht : es.Pairwise (fun e f ↦ e.1 < f.1))
    (he : ∀ e ∈ es, e.1 ∈ Icc a b)
    (hg : ∀ i, IntervalIntegrable (g i) volume a b)
    (hF : ∀ i c d, c ∈ Icc a b → d ∈ Icc a b →
      (∫ t in c..d, g i t) = f i d - f i c) :
    f (evolve s es) b - f s a =
      (∫ t in a..b, g (through s es t) t) + jumpSum f s es := by
  rw [← segmentIntegral_eq g s es hab ht he hg]
  exact telescoping f g s es ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ he hF

end
end MindFormal.A617Judgment.Episodes.FiniteJumps
