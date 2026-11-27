import MindFormal.Run.GroupsWorld.NativeMargins
set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open MeasureTheory Set
open scoped NNReal
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {M n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Transfer a complete finite guard/score enclosure to the literal first
native event. The reference includes all possibly qualified rivals and
all earlier eligible times, not only the intended output's score. -/
theorem enclosed_first_margin
    (r : GroupsWorld.ObservedContinuation μ ℱ A M n V Λ J)
    (H : ℝ≥0) (ω : Ω) (a : A) (index : ℕ) (winner : Fin (M a))
    (entry deadline L U eg es : ℝ) (guard score : ℝ → Fin (M a) → ℝ)
    (hentry : entry ≤ L) (hwindow : L ≤ U) (hdeadline : U ≤ deadline)
    (hrelease : r.nativeRelease H ω a false index ≤ U) (hH : U ≤ H)
    (hguard : ∀ t ∈ Icc (min (r.nativeRelease H ω a false index) L) U, ∀ i,
      |r.nativeGuard H ω a false t i - guard t i| ≤ eg)
    (hscore : ∀ t ∈ Icc L U, ∀ i, |r.nativeScore H ω a false t i - score t i| ≤ es)
    (hbefore : ∀ t, r.nativeRelease H ω a false index ≤ t → t < L →
      ∀ i, guard t i < -eg)
    (hqualifies : eg ≤ guard U winner)
    (hdominates : ∀ t ∈ Icc L U, ∀ i, i ≠ winner → -eg ≤ guard t i →
      eg ≤ guard t winner ∧ score t i + 2 * es < score t winner)
    (hearlier : ∀ k, k < index → ((r.records H ω a false).val.val k).2 ≠ Sum.inr () →
      ((r.records H ω a false).val.val k).1 < entry) :
    ∃ t ∈ Icc entry deadline,
      (r.records H ω a false).val.val index=(t,Sum.inl winner) ∧
        ∀ k, k < index → ((r.records H ω a false).val.val k).2 ≠ Sum.inr () →
          ((r.records H ω a false).val.val k).1 < entry := by
  have race : r.RaceMargin H ω a false index winner L U := by
    refine ⟨hrelease,hH,?_,?_,?_⟩
    · intro t ht hlt i
      have he := (abs_le.mp (hguard t ⟨(min_le_left _ _).trans ht, hlt.le.trans hwindow⟩ i)).2
      have hb := hbefore t ht hlt i
      linarith
    · have he := (abs_le.mp (hguard U ⟨(min_le_left _ _).trans hrelease,le_rfl⟩ winner)).1
      linarith
    · intro t ht i hi hq
      have htime : t ∈ Icc (min (r.nativeRelease H ω a false index) L) U :=
        ⟨(min_le_right _ _).trans ht.1,ht.2⟩
      have he := (abs_le.mp (hguard t htime i)).2
      have hd := hdominates t ht i hi (by linarith)
      have hw := (abs_le.mp (hguard t htime winner)).1
      have hsi := (abs_le.mp (hscore t ht i)).2
      have hsw := (abs_le.mp (hscore t ht winner)).1
      constructor <;> linarith
  obtain ⟨t,ht,he⟩ := race.native_mark
  exact ⟨t,⟨hentry.trans ht.1,ht.2.trans hdeadline⟩,he,hearlier⟩

end
end MindFormal.A640Standards
