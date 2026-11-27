import MindFormal.Chapters.Ch10.A595Paper.Battery

set_option linter.style.header false
set_option maxRecDepth 10000

namespace MindFormal.A595Paper
noncomputable section
open Logic Logic.L82.Paper

set_option maxHeartbeats 2000000 in
-- Expand the finite rule batteries while keeping the two verdict functions abstract.
theorem binaryProfile_congr (R S : Word → Fin 2 → Bool)
    (h : ∀ w ∈ binaryBattery 3, ∀ i, R w i = S w i) :
    binaryProfile R = binaryProfile S := by
  simp [binaryProfile, binaryBattery, binaryWords, List.range_succ, h]

theorem mask_profile (profile : Fin 16) :
    binaryProfile (maskRelation (runtimeMasks.getD profile 0)) = profile.val := by
  have h := congrArg (fun xs : List ℕ ↦
    xs.getD profile.val (binaryProfile (maskRelation 0))) ideal_profiles
  rw [List.getD_map] at h
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_range, profile.isLt,
    ↓reduceIte, Option.getD_some] using h

variable {Ω : Type*} [MeasurableSpace Ω]

theorem sixteen_native_profiles
    (ground : EquationGround Ω (PageFamily.Coord (viewCount PaperGlyph + 4)))
    (complete : CompletedEquationGround ground)
    (v : Fin (viewCount PaperGlyph + 4) → PageFamily.Values) (profile : Fin 16) :
    binaryProfile (majorityWord ground complete v profile) = profile.val := by
  rw [binaryProfile_congr _ _ (majority_word_matches ground complete v profile)]
  exact mask_profile profile

end
end MindFormal.A595Paper
