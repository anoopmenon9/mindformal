import MindFormal.Run.GroupsWorld.InheritedPieces
import MindFormal.Run.GroupsWorld.ClockPrefix
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Extracting both carried native clocks from a measurable process. The
entering releases are known at time zero and are retained on every prefix. -/

namespace MindFormal.GroupsWorld
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} {N n : ℕ} {V Λ : Type*}
  (R : PhysicalNativeReads N n V) (pause : Bool → ℝ) (hp : ∀ c, 0 < pause c)

theorem measurable_carriedPathRecord {m : MeasurableSpace Ω} {H : ℝ} (hH : 0 ≤ H)
    (remaining : Ω → Bool → ℝ≥0) {z : Ω → C(HorizonTime H, MindState (Fin N) n V Λ)}
    (hr : Measurable remaining) (hz : Measurable z) (c : Bool) :
    Measurable fun ω ↦ carriedPathRecord R pause hp (remaining ω) hH (z ω) c := by
  have hre : Measurable (fun ω ↦ retractPath (z ω)) :=
    (ContinuousMap.continuous_postcomp (⟨physicalRetract, continuous_physicalRetract⟩ :
      C(MindState (Fin N) n V Λ, PhysicalState N n V Λ))).measurable.comp hz
  exact inherited_history_measurable hH (hp c) (fun ω ↦ remaining ω c)
    (fun ω ↦ (R.guards c).comp (retractPath (z ω)))
    (fun ω t ↦ R.scores c ((retractPath (z ω)).IccExtend hH t))
    ((measurable_pi_apply c).comp hr)
    ((ContinuousMap.continuous_postcomp (R.guards c)).measurable.comp hre)
    ((native_read_extend_continuous hH (R.scores c)).measurable.comp
      ((hre.comp measurable_fst).prodMk measurable_snd))

def carriedProcRecord (remaining : Ω → Bool → ℝ≥0)
    {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (ω : Ω) (c : Bool) :
    FiniteActionHistory (Fin N) :=
  carriedPathRecord R pause hp (remaining ω) H.property (processPath hX H ω) c

def carriedProcRecords (remaining : Ω → Bool → ℝ≥0)
    {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (ω : Ω) : ClockHistories N :=
  carriedPathRecords R pause hp (remaining ω) H.property (processPath hX H ω)

variable (remaining : Ω → Bool → ℝ≥0)

theorem carriedProcRecord_le {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) {t H : ℝ≥0} (ht : t ≤ H)
    (ω : Ω) (c : Bool) :
    carriedProcRecord R pause hp remaining hX t ω c = censorHistory t
      (carriedProcRecord R pause hp remaining hX H ω c) := by
  have h := carriedPathRecord_prefix R pause hp (remaining ω) H.property
    ⟨t, t.property, by exact_mod_cast ht⟩ (processPath hX H ω) c
  rw [Real.toNNReal_coe] at h
  exact h

theorem carriedProcRecords_prefix {X Y : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hY : ∀ ω, Continuous fun t ↦ Y t ω)
    {S T : ℝ≥0} (hST : S ≤ T) (ω : Ω)
    (hag : ∀ t ≤ S, X t ω = Y t ω) :
    carriedProcRecords R pause hp remaining hX S ω =
      cutClocks S (carriedProcRecords R pause hp remaining hY T ω) := by
  have hz : processPath hX S ω = processPath hY S ω := by
    apply ContinuousMap.ext
    intro t
    exact hag _ (Real.toNNReal_le_iff_le_coe.mpr t.property.2)
  funext c
  apply Subtype.ext
  change carriedProcRecord R pause hp remaining hX S ω c =
    censorHistory S (carriedProcRecord R pause hp remaining hY T ω c)
  calc
    _ = carriedProcRecord R pause hp remaining hY S ω c := by
      unfold carriedProcRecord
      rw [hz]
    _ = _ := carriedProcRecord_le R pause hp remaining hY hST ω c

theorem measurable_carriedProcRecord [Finite V] [Finite Λ] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → MindState (Fin N) n V Λ}
    (hr : Measurable[ℱ 0] remaining) (hXa : StronglyAdapted ℱ X)
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (H : ℝ≥0) (c : Bool) :
    Measurable[ℱ H] (fun ω ↦ carriedProcRecord R pause hp remaining hX H ω c) :=
  measurable_carriedPathRecord R pause hp H.property remaining
    (hr.mono (ℱ.mono zero_le) le_rfl) (measurable_processPath hXa hX H) c

end
end MindFormal.GroupsWorld
