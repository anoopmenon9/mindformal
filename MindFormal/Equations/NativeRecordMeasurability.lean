import MindFormal.Equations.NativeMeasurability
import MindFormal.Equations.NativePriority
set_option linter.style.header false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

/-- 02.12: exact finite-priority identification at any recorded native hit.
For arbitrary native guards/scores and a supplied event (t, i), the priority
code evaluated on that already determined state is i. No winner is postulated
beyond the event's native attainment, maximum and tie rules. -/
theorem native_event_priority_code {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {r H t : ℝ} (s : NativeSearch guard score r H) (i : Fin N)
    (he : s.event = some (t, i)) : nativePriorityCode (guard t) (score t) = i.castSucc := by
  apply (nativePriorityCode_winner _ _ i).mpr
  exact ⟨(s.attained t i he).2.2, s.maximal t i he, s.priority t i he⟩

/-- 02.12: the compact search's real time and finite label encoding. A hit
has its actual time/label; deferral has time H+1 and the separate last label. -/
def compactNativeRecord {H : ℝ} {N : ℕ} (hH : 0 ≤ H)
    (p : NativeSearchData H N) (score : ℝ → Fin N → ℝ) : ℝ × Fin (N+1) :=
  let t := nativeHitTime (compactNativeSearch hH p score)
  (t, if t ≤ H then nativePriorityCode (p.2.IccExtend hH t) (score t) else Fin.last N)

/-- 02.12: the constructed compact record is exactly the existing native
search event, for H>=0, finitely many labels, nonnegative release, a supplied
continuous compact guard path and arbitrary scores, with explicit deferral
encoding. This proves that the measurable
time/priority construction preserves the native selector including ties. -/
theorem compactNativeRecord_exact {H : ℝ} {N : ℕ} (hH : 0 ≤ H)
    (p : NativeSearchData H N) (score : ℝ → Fin N → ℝ) :
    compactNativeRecord hH p score =
      (compactNativeSearch hH p score).event.elim (H+1, Fin.last N)
        (fun q ↦ (q.1, q.2.castSucc)) := by
  cases he : (compactNativeSearch hH p score).event with
  | none => simp [compactNativeRecord, nativeHitTime, he]
  | some q =>
    have ht := (compactNativeSearch hH p score).attained q.1 q.2 he
    have hlabel := native_event_priority_code (compactNativeSearch hH p score) q.2 he
    simp only [compactNativeRecord, nativeHitTime, he, Option.elim_some, ht.2.1, ↓reduceIte]
    exact congrArg (fun i ↦ (q.1, i)) hlabel

/-- 02.12, B3: for H>=0, finitely many labels, an arbitrary measurable
parameter space, measurable
nonnegative releases and continuous-guard paths, and ranking scores jointly
measurable in parameter and time, the complete compact native record is
measurable. Scores may carry information absent from the qualification guard.
This proves the event-map kernel needed by the random switch recursion. -/
theorem compactNativeRecord_measurable_parameters {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {N : ℕ} (hH : 0 ≤ H) (release : Ω → ℝ≥0)
    (guard : Ω → C(HorizonTime H, Fin N → ℝ)) (score : Ω → ℝ → Fin N → ℝ)
    (hr : Measurable release) (hg : Measurable guard)
    (hs : Measurable (fun p : Ω × ℝ ↦ score p.1 p.2)) :
    Measurable (fun z ↦ compactNativeRecord hH (release z, guard z) (score z)) := by
  have ht : Measurable (fun z ↦ nativeHitTime
      (compactNativeSearch hH (release z, guard z) (score z))) := by
    convert (nativeHitTime_measurable hH (fun _ _ _ ↦ 0)).comp (hr.prodMk hg) using 1
    funext z
    exact nativeHitTime_score_independent _ _
  have heval : Continuous (fun p : C(HorizonTime H, Fin N → ℝ) × ℝ ↦ p.1.IccExtend hH p.2) := by
    change Continuous (fun p : C(HorizonTime H, Fin N → ℝ) × ℝ ↦ p.1 (Set.projIcc 0 H hH p.2))
    fun_prop
  have hguard := heval.measurable.comp (hg.prodMk ht)
  have hscore := hs.comp (measurable_id.prodMk ht)
  have hl := nativePriorityCode_measurable.comp (hguard.prodMk hscore)
  exact ht.prodMk (hl.ite (measurableSet_le ht measurable_const) measurable_const)

end
end MindFormal
