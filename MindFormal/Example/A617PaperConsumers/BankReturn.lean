import MindFormal.Example.A617PaperConsumers.BankQuiet

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem window_after_first {g f : ℝ → Fin 32 → ℝ} {H p τ r : ℝ}
    (S : NativeSchedule g f H p) (k : ℕ) (c : Fin 6)
    (he : (S.search k).event = some (τ, address c))
    (hτ : τ ∈ Ioc (ready : ℝ) 25) (hr : r ∈ Ioc τ (τ + p))
    (hfirst : ∀ m s i, (S.search m).event = some (s, i) → (ready : ℝ) ≤ s → τ ≤ s)
    (d : Fin 6) : ConditionalRoutes.windowLabel ready 25 (address d)
      (actionPast r (nativeActionHistory S)) ↔ d = c := by
  have hslot : (actionPast r (nativeActionHistory S)).val k = (τ, Sum.inl (address c)) := by
    simp only [actionPast, nativeActionHistory, he, hr.1, ite_eq_left]
  constructor
  · rintro ⟨j, hwindow, hlabel⟩
    change (if ((nativeActionHistory S).val j).1 < r then
      (nativeActionHistory S).val j else emptyActionSlot (Fin 32)).2 = Sum.inl (address d) at hlabel
    split_ifs at hlabel with hjr
    · cases hj : (S.search j).event with
      | none => simp [nativeActionHistory, hj, emptyActionSlot] at hlabel
      | some v =>
        have hvr : v.1 < r := by simpa only [nativeActionHistory, hj] using hjr
        have hv0 : (ready : ℝ) ≤ v.1 := by
          simpa only [actionPast, nativeActionHistory, hj, hvr, ite_eq_left] using hwindow.1
        have hτv := hfirst j v.1 v.2 hj hv0
        have hindex : j = k := by
          rcases lt_trichotomy j k with hlt | heq | hlt
          · have hh := native_event_separated S hlt hj he
            linarith [S.positive_pause]
          · exact heq
          · have hh := native_event_separated S hlt he hj
            linarith [hr.2]
        subst j
        have hh := congrArg Prod.snd (Option.some.inj (he.symm.trans hj))
        have hd : v.2 = address d := by simpa only [nativeActionHistory, hj, Sum.inl.injEq] using
            hlabel
        apply Fin.ext
        have hv := congrArg (fun i : Fin 32 ↦ i.val) (hd.symm.trans hh.symm)
        exact hv
    · simp [emptyActionSlot] at hlabel
  · rintro rfl
    exact ⟨k, by simpa only [hslot] using ⟨hτ.1.le, hτ.2⟩, by rw [hslot]⟩

theorem returned_after_first {g s : ℝ → Fin 32 → ℝ} {H p τ r : ℝ}
    (S : NativeSchedule g s H p) (k : ℕ) (c : Fin 6)
    (he : (S.search k).event = some (τ, address c))
    (hτ : τ ∈ Ioc (ready : ℝ) 25) (hr : r ∈ Ioc τ (τ + p))
    (hfirst : ∀ m u i, (S.search m).event = some (u, i) → (ready : ℝ) ≤ u → τ ≤ u)
    (f : Occupants) (i : Fin 32) :
    returned f (actionPast r (nativeActionHistory S)) i ↔ i ∈ f c := by
  simp only [returned, window_after_first S k c he hτ hr hfirst, exists_eq_left]

theorem new_literal_fields (reverse : Bool) (q : Fin 11)
    (h : FiniteActionHistory (Fin 32)) (i : Fin 32) (hi : 15 ≤ i.val ∧ i.val ≤ 18) :
    (∀ t, teachingDisplay reverse t i = 0) ∧ queryVector q i = 0 ∧ feedback h i = 0 := by
  have hteach : ∀ k : Fin 12, teachingVector reverse k i = 0 := by
    intro k
    exact teaching_excludes_new reverse k i (Or.inr hi)
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold teachingDisplay Page.stepSignal
    apply Finset.sum_eq_zero
    intro k _
    rcases k with ⟨k, b⟩
    cases b <;> simp [teachingInput, pulseJump, hteach, Page.stepJump]
  · have hn : i ∉ queryMask q := by
      intro hm
      have hh := query_mask_range q i hm
      omega
    simp [queryVector, hn]
  · have hp0 : i ≠ port 0 := by
      intro he
      have hh := congrArg Fin.val he
      norm_num [port] at hh
      omega
    have hp1 : i ≠ port 1 := by
      intro he
      have hh := congrArg Fin.val he
      norm_num [port] at hh
      omega
    have hn : ¬ ∃ c : Fin 6, i.val = 24 + c.val ∧ seen h c := by omega
    simp [feedback, hp0, hp1, hn]

variable {Ω : Type*} [MeasurableSpace Ω]
  (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
  (hB : CompletedEquationGround B) (H : ℝ≥0)
  (reverse : Bool) (q : Fin 11) (f : Occupants) (hf : OccupantsAllowed f) (ω : Ω)
local notation "W" => world noise B reverse q f hf
local notation "E" => experimentWorld noise hs B hB H (world noise B reverse q f hf)
local notation "G" => StateExperiment.supportHistory
  (experimentWorld noise hs B hB H (world noise B reverse q f hf)) ω

theorem actual_return
    (hω : (E).own.data.toPhysicalNoiseData.Good ω)
    (k : ℕ) (c : Fin 6) {τ : ℝ}
    (he : (((G).native 25 false).search k).event = some (τ, address c))
    (hτ : τ ∈ Ioc (ready : ℝ) ((ready : ℝ) + 1 / 5))
    (hfirst : ∀ m s i, (((G).native 25 false).search m).event = some (s, i) →
      (ready : ℝ) ≤ s → τ ≤ s)
    {r : ℝ} (hr : r ∈ Ioc τ (τ + 1 / 20)) (i : Fin 32) :
    (G).input r i = queryVector q i + (if i ∈ f c then 1 else 0) +
      feedback (actionPast r (nativeActionHistory ((G).native 25 false))) i := by
  have hr25 : r ∈ Icc (0 : ℝ) 25 := by
    constructor <;> norm_num [ready] at hτ ⊢ <;> linarith [hr.1, hr.2, hτ.1, hτ.2]
  rw [input_from_record noise hs B hB H reverse q f hf ω hω r hr25]
  have hp : (G).pause false = (1 / 10 : ℝ) := by
    change (mind noise).pause false = _
    norm_num [mind, base, RationalMind.toInstance]
  have hτ25 : τ ∈ Ioc (ready : ℝ) 25 := ⟨hτ.1, by norm_num [ready] at hτ ⊢; linarith [hτ.2]⟩
  have hrp : r ∈ Ioc τ (τ + (G).pause false) := ⟨hr.1, by rw [hp]; linarith [hr.2]⟩
  have hb := returned_after_first ((G).native 25 false) k c he hτ25 hrp hfirst f i
  have hready : (ready : ℝ) < r := hτ.1.trans hr.1
  have hr0 : 0 < r := lt_of_le_of_lt ready.coe_nonneg hready
  simp only [received, not_le.mpr hready, hready, hr0, true_and, ↓reduceIte, hb]

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
