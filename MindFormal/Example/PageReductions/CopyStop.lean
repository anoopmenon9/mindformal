import MindFormal.Run.ReadinessAnswer
import MindFormal.Example.PageReductions.FlatRun
set_option linter.style.header false

/-! R2 uses the existing native answer clock with the universal zero-bar
instrument. Nonnegative activity makes this exactly the first post-request
act. Its bounded version is a stopping time even on unsuccessful trials. -/
namespace MindFormal.PageReductions.Roles
noncomputable section
open Set MeasureTheory Readiness
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

abbrev firstAct (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N)) (T : ℝ≥0) :=
  answerTimeFrom E Finset.univ 0 0 (fun _ ↦ T)

def copyStart (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N)) (T h : ℝ≥0)
    (ω : Ω) : ℝ≥0 := (min (firstAct E T ω) ((T+h : ℝ≥0) : WithTop ℝ≥0)).untopD 0

theorem coe_copyStart (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N)) (T h : ℝ≥0)
    (ω : Ω) : (copyStart E T h ω : WithTop ℝ≥0) = min (firstAct E T ω) (↑(T+h)) := by
  unfold copyStart
  induction firstAct E T ω using WithTop.recTopCoe with
  | top => rw [min_eq_right le_top]; rfl
  | coe t => rw [← WithTop.coe_min]; rfl

theorem copyStart_stopping (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N)) (T h : ℝ≥0) :
    IsStoppingTime E.ground.filtration (fun ω ↦ (copyStart E T h ω : WithTop ℝ≥0)) := by
  simp only [coe_copyStart]
  exact (answerFrom_stopping_time_own_floor E Finset.univ 0 0
    (isStoppingTime_const _ T)).min_const (T+h)

theorem copyStart_le (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N)) (T h : ℝ≥0)
    (ω : Ω) : copyStart E T h ω ≤ T+h := by
  apply WithTop.coe_le_coe.mp
  rw [coe_copyStart]
  exact min_le_right _ _

/-- A proved first native mark determines the existing stopping clock;
no new policy or recorded answer is supplied by the instrument. -/
theorem copyStart_eq (E : StateExperiment Ω N 1 Unit Unit (Flat.Coord N)) (T h H : ℝ≥0)
    (ω : Ω) (n : ℕ) (τ : ℝ) (i : Fin N) (hτ : τ ∈ Icc (T : ℝ) (T + h))
    (hn : E.supportRecord H false n ω = (τ, Sum.inl i))
    (hfirst : ∀ m s j, E.supportRecord H false m ω = (s, Sum.inl j) → (T : ℝ) ≤ s → τ ≤ s) :
    (copyStart E T h ω : ℝ) = τ := by
  let t : ℝ≥0 := ⟨τ,T.coe_nonneg.trans hτ.1⟩
  have hn' := (slot_iff_event E H n ω τ i).mp hn
  rw [physicalGlobal_event_eq] at hn'
  obtain ⟨hglobal,hτH⟩ := (censorNativeEvent_some _ _ _).mp hn'
  have hfinite : (E.supportHistory ω).finiteEvent t false n = some ((t:ℝ),i) := by
    rw [physicalGlobal_event_eq]
    exact (censorNativeEvent_some _ _ _).mpr ⟨hglobal,le_rfl⟩
  have hle : firstAct E T ω ≤ t :=
    (answerFrom_time_le_iff E Finset.univ 0 0 (fun _ ↦ T) t ω).mpr
      ((answeredFrom_iff E Finset.univ 0 0 (fun _ ↦ T) t ω).mpr
        ⟨t,hτ.1,le_rfl,(i,i,i),Finset.mem_univ _,by
          rw [zero_add]
          change 0 ≤ mindActivity ((E.supportHistory ω).state t) i
          exact ((E.supportHistory ω).realPath t).property.1 i,by
          rw [zero_add]
          change 0 ≤ mindActivity ((E.supportHistory ω).state t) i
          exact ((E.supportHistory ω).realPath t).property.1 i,n,hfinite⟩)
  have he : firstAct E T ω = t := by
    cases hs : firstAct E T ω with
    | top => exact (WithTop.not_top_le_coe t (hs ▸ hle)).elim
    | coe s =>
      have hst : s ≤ t := WithTop.coe_le_coe.mp (hs ▸ hle)
      obtain ⟨r,hTr,hrs,q,_,_,_,m,hm⟩ :=
        (answeredFrom_iff E Finset.univ 0 0 (fun _ ↦ T) s ω).mp
          ((answerFrom_time_le_iff E Finset.univ 0 0 (fun _ ↦ T) s ω).mp hs.le)
      have hrH : r ≤ H := (hrs.trans hst).trans hτH
      have hmH : E.supportRecord H false m ω = ((r:ℝ),Sum.inl q.2.2) := by
        apply (slot_iff_event E H m ω r q.2.2).mpr
        rw [physicalGlobal_event_censor _ r H hrH] at hm
        exact ((censorNativeEvent_some _ _ _).mp hm).1
      have htr := hfirst m r q.2.2 hmH hTr
      exact congrArg WithTop.some (le_antisymm hst (show t ≤ s from htr.trans hrs))
  have hc := coe_copyStart E T h ω
  rw [he,min_eq_left (WithTop.coe_le_coe.mpr (show t ≤ T+h from hτ.2))] at hc
  exact congrArg NNReal.toReal (WithTop.coe_injective hc)

end
end MindFormal.PageReductions.Roles
