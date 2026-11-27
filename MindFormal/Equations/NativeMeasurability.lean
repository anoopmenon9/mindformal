import MindFormal.Equations.NativeCompletion
import MindFormal.Tools.Skorokhod
set_option linter.style.header false

/-!
02.12: Borel measurability of the first native hit on a compact horizon,
jointly in the release time and the continuous guard path. Scores need not be
measurable for the time statement; the selected label is a separate map.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.12: release and the complete finite family of continuous guards. -/
abbrev NativeSearchData (H : ℝ) (N : ℕ) := ℝ≥0 × C(HorizonTime H, Fin N → ℝ)

/-- 02.12: the native search on a supplied compact guard path. The extension
outside [0, H] is auxiliary, because the release is nonnegative. -/
def compactNativeSearch {H : ℝ} {N : ℕ} (hH : 0 ≤ H)
    (p : NativeSearchData H N) (score : ℝ → Fin N → ℝ) :
    NativeSearch (fun t i ↦ p.2.IccExtend hH t i) score p.1 H :=
  Classical.choice (native_search_exists _ score p.1 H (fun _ ↦ by fun_prop))

/-- 02.12: a real-valued encoding of the optional hit time, with H+1 for
deferral. The sentinel lies strictly beyond every actual event on the horizon. -/
def nativeHitTime {N : ℕ} {guard score : ℝ → Fin N → ℝ} {r H : ℝ}
    (search : NativeSearch guard score r H) : ℝ := search.event.elim (H+1) Prod.fst

/-- 02.12: changing the ranking scores cannot change a native first-hit
time when qualification guards, release and horizon are fixed. The selected
labels may differ. This follows from attainment/earliestness and deferral,
and permits extra measurable parameters in the later score-selection map. -/
theorem nativeHitTime_score_independent {N : ℕ} {guard leftScore rightScore : ℝ → Fin N → ℝ}
    {r H : ℝ} (left : NativeSearch guard leftScore r H)
    (right : NativeSearch guard rightScore r H) : nativeHitTime left = nativeHitTime right := by
  cases hl : left.event with
  | none =>
    cases hr : right.event with
    | none => simp [nativeHitTime, hl, hr]
    | some q =>
      have hq := right.attained q.1 q.2 hr
      exact False.elim ((not_lt_of_ge hq.2.2) (left.deferred hl q.1 ⟨hq.1, hq.2.1⟩ q.2))
  | some p =>
    cases hr : right.event with
    | none =>
      have hp := left.attained p.1 p.2 hl
      exact False.elim ((not_lt_of_ge hp.2.2) (right.deferred hr p.1 ⟨hp.1, hp.2.1⟩ p.2))
    | some q =>
      have hp := left.attained p.1 p.2 hl
      have hq := right.attained q.1 q.2 hr
      have ht : p.1 = q.1 := by
        apply le_antisymm
        · by_contra hn
          exact (not_lt_of_ge hq.2.2) (left.earliest p.1 p.2 hl q.1 hq.1 (lt_of_not_ge hn) q.2)
        · by_contra hn
          exact (not_lt_of_ge hp.2.2) (right.earliest q.1 q.2 hr p.1 hp.1 (lt_of_not_ge hn) p.2)
      simpa [nativeHitTime, hl, hr] using ht

/-- 02.12: for H>=0 and finitely many labels, the native first-hit time is
Borel measurable jointly in its nonnegative release and compact continuous
guard path. Arbitrary ranking-score assignments are allowed: they affect the
label but not the time. Deferral is encoded by H+1. The proof uses compact
projection of the closed guard-hit set, including empty candidate families. -/
theorem nativeHitTime_measurable {H : ℝ} {N : ℕ} (hH : 0 ≤ H)
    (score : NativeSearchData H N → ℝ → Fin N → ℝ) :
    Measurable (fun p ↦ nativeHitTime (compactNativeSearch hH p (score p))) := by
  apply measurable_of_Iic
  intro a
  by_cases hHa : H+1 ≤ a
  · have he : (fun p ↦ nativeHitTime (compactNativeSearch hH p (score p))) ⁻¹' Iic a =
        Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      cases ht : (compactNativeSearch hH p (score p)).event with
      | none => simpa [nativeHitTime, ht] using hHa
      | some q =>
        have hq := (compactNativeSearch hH p (score p)).attained q.1 q.2 ht
        have hqa : q.1 ≤ a := by linarith [hq.2.1]
        simpa [nativeHitTime, ht] using hqa
    rw [he]
    exact MeasurableSet.univ
  · let hits : Set (NativeSearchData H N × HorizonTime H) :=
      {z | (z.1.1 : ℝ) ≤ z.2 ∧ (z.2 : ℝ) ≤ a ∧ ∃ i, 0 ≤ z.1.2 z.2 i}
    have hc : IsClosed hits := by
      have hr : Continuous (fun z : NativeSearchData H N × HorizonTime H ↦
          (z.1.1 : ℝ)) := by fun_prop
      have ht : Continuous (fun z : NativeSearchData H N × HorizonTime H ↦
          (z.2 : ℝ)) := by fun_prop
      have hg : IsClosed {z : NativeSearchData H N × HorizonTime H | ∃ i, 0 ≤ z.1.2 z.2 i} := by
        simp only [Set.ofPred_exists]
        exact isClosed_iUnion_of_finite (fun i ↦ isClosed_le continuous_const (by fun_prop))
      exact (isClosed_le hr ht).inter ((isClosed_le ht continuous_const).inter hg)
    have he : (fun p ↦ nativeHitTime (compactNativeSearch hH p (score p))) ⁻¹' Iic a =
        Prod.fst '' hits := by
      ext p
      constructor
      · intro hp
        change nativeHitTime (compactNativeSearch hH p (score p)) ≤ a at hp
        cases ht : (compactNativeSearch hH p (score p)).event with
        | none => exact False.elim (hHa (by simpa [nativeHitTime, ht] using hp))
        | some q =>
          have hq := (compactNativeSearch hH p (score p)).attained q.1 q.2 ht
          let t : HorizonTime H := ⟨q.1, p.1.property.trans hq.1, hq.2.1⟩
          refine ⟨(p, t), ⟨hq.1, ?_, q.2, ?_⟩, rfl⟩
          · simpa [nativeHitTime, ht] using hp
          · have hx : p.2.IccExtend hH q.1 = p.2 t := Set.IccExtend_val hH p.2 t
            change 0 ≤ p.2 t q.2
            simpa only [hx] using hq.2.2
      · rintro ⟨⟨p', t⟩, ⟨hr, ht, i, hq⟩, rfl⟩
        have hguard : 0 ≤ p'.2.IccExtend hH t i := by
          rw [show p'.2.IccExtend hH t = p'.2 t from Set.IccExtend_val hH p'.2 t]
          exact hq
        obtain ⟨u, j, he, hu⟩ := native_qualified_by (compactNativeSearch hH p' (score p'))
          ⟨hr, t.property.2⟩ i hguard
        change nativeHitTime (compactNativeSearch hH p' (score p')) ≤ a
        simpa [nativeHitTime, he] using hu.trans ht
    rw [he]
    exact (isClosedMap_fst_of_compactSpace hits hc).measurableSet

end
end MindFormal
