import MindFormal.Run.A771GlobalWellPosed.Contract
import MindTag

set_option linter.style.header false

/-!
02.12 clauses 2 and 4 (ORDER L771) on the G01 contract `MindFormal.A771GlobalWellPosed`.
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J]

/-- 02.12 clause 2; ORDER L771. Every admitted mind under the equations (instance `I` with its
admission `A`: finitely many contents, value elements, horizons, trace rates and Brownian sources,
its noise amplitude reading its state, input and focus; only activity is reflected, at zero; links,
values and every other coordinate unbounded), on a completed ground `G`, `hG` carrying the
finitely many independent Brownian sources, with a causal world `W` (jointly measurable in finite
action history and progressive randomness, every fixed-history input locally bounded on one common
probability-one set) and a finite physical start `S` known at time zero (no moment assumed).
Supplied steps: none. Conclusion: there is a run `X` that is a global continuous strong physical
run on the mind's own noise (`IsOwnRun`: continuous on every path and adapted; at every level,
horizon `H`, radius `r + 1`, clamp `r`, up to its own exit and the horizon, it is the reflection
at the activity floor of the start plus the drift integral plus the integral against the sources
of the mind's drift and amplitude read at its own state, its world input along its own action
record and its own focus pulse); it is physical at every time almost surely; at every level its
floor's push (the run minus its free path) is zero off the activities and on each activity the
running maximum of the free path's negative part, continuous, nondecreasing, zero at the start and
constant where the activity stays positive (`FloorPush`); and every strong run `X'` from the same
start, Brownian drivers and world is indistinguishable from `X`, with the same timed focus and
action records on every horizon and the same push at every level. A rectified underlying
realization `Z` whose projection (activity positive part, other coordinates kept) solves the
closed reflected equation (the Scope's Itô–Tanaka verification or projected-equation agreement,
kept as the hypothesis) has that projection indistinguishable from `X`; the underlying state's own
local-Lipschitz and nonexplosion conditions concern its construction and are not used. -/
@[clause "02.12" 2]
theorem result_02_12_2_L771 {G : EquationGround Ω J} {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) (hG : CompletedEquationGround G) (W : ConstructedWorld I G)
    (S : EquationStart G N n T Λ) :
    ∃ X : ℝ≥0 → Ω → MindState (Fin N) n T Λ, ∃ hX : IsOwnRun S A hG W X,
      (∀ᵐ ω ∂G.μ, ∀ t, PhysicalMindState (X t ω)) ∧
      (∀ H r : ℕ, FloorPush (M := runLevel S A hG W H r) hX.continuous hX.adapted
        fun ω ↦ (S.state ω).val) ∧
      (∀ (X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ) (hX' : IsOwnRun S A hG W X'),
        ∀ᵐ ω ∂G.μ, (∀ t, X' t ω = X t ω) ∧
          (∀ H : ℝ≥0, procRecords I.reads I.pause A.pause_positive hX'.continuous H ω =
            procRecords I.reads I.pause A.pause_positive hX.continuous H ω) ∧
          ∀ H r : ℕ, ∀ t ≤ (H : ℝ≥0),
            levelPush (M := runLevel S A hG W H r) hX'.continuous hX'.adapted
                (fun ω ↦ (S.state ω).val) t ω =
              levelPush (M := runLevel S A hG W H r) hX.continuous hX.adapted
                (fun ω ↦ (S.state ω).val) t ω) ∧
      ∀ Z : ℝ≥0 → Ω → MindState (Fin N) n T Λ,
        IsOwnRun S A hG W (fun t ω c ↦ if mindFloor c then max (Z t ω c) 0 else Z t ω c) →
          ∀ᵐ ω ∂G.μ, ∀ t, (fun c ↦ if mindFloor c then max (Z t ω c) 0 else Z t ω c) =
            X t ω := by
  have hrun := globalRun_isOwnRun S A hG W
  refine ⟨globalRun S A hG W, hrun, globalRun_physical S A hG W,
    fun H r ↦ push_spec hrun.continuous hrun.adapted rfl (fun ω ↦ (S.state ω).property)
      (hrun.solves H r), fun X' hX' ↦ ?_, fun Z hZ ↦ isOwnRun_unique S A hG W hZ hrun⟩
  have hpush : ∀ H r : ℕ, ∀ᵐ ω ∂G.μ, (∀ t ≤ (H : ℝ≥0), X' t ω = globalRun S A hG W t ω) →
      ∀ t ≤ (H : ℝ≥0),
        levelFree (M := runLevel S A hG W H r) hX'.continuous hX'.adapted
            (fun ω ↦ (S.state ω).val) t ω =
          levelFree (M := runLevel S A hG W H r) hrun.continuous hrun.adapted
            (fun ω ↦ (S.state ω).val) t ω ∧
        levelPush (M := runLevel S A hG W H r) hX'.continuous hX'.adapted
            (fun ω ↦ (S.state ω).val) t ω =
          levelPush (M := runLevel S A hG W H r) hrun.continuous hrun.adapted
            (fun ω ↦ (S.state ω).val) t ω := fun H r ↦
    levelPush_congr (M := runLevel S A hG W H r) hX'.continuous hX'.adapted hrun.continuous
      hrun.adapted _
  filter_upwards [isOwnRun_unique S A hG W hX' hrun,
    ae_all_iff.mpr fun H ↦ ae_all_iff.mpr fun r ↦ hpush H r] with ω hω hp
  exact ⟨hω, fun H ↦ procRecords_congr_path _ _ _ hX'.continuous hrun.continuous hω H,
    fun H r t ht ↦ (hp H r (fun s _ ↦ hω s) t ht).2⟩

/-- 02.12 clause 4; ORDER L771. The same admitted mind, completed ground, causal world and finite
start as clause 2 (`A`, `hG`, `W`, `S`). Supplied steps: none. Conclusion: changing only the
focus pulse's endpoint conventions (each focus window closed or open on the left, `l`, and on
the right, `r`; the native pulse is closed on the left and open on the right) leaves the state,
the floor's push and the timed records identical. Under every convention the global run is a
strong run on the mind's own noise (`IsOwnRunE`: the clause-2 equation with the convention's
pulse read in both drift and amplitude); and any two strong runs under any two conventions are
indistinguishable, have the same timed focus and action records on every horizon, and at every
level the same floor's push (the run minus its free path under its own convention) at every time
of the level's horizon. The pulses of two conventions differ only at the countably many window
endpoints, so their predictable versions, and the coefficients read along the run, are the same. -/
@[clause "02.12" 4]
theorem result_02_12_4_L771 {G : EquationGround Ω J} {I : EquationInstance N n T Λ J}
    (A : InstanceAdmission I) (hG : CompletedEquationGround G) (W : ConstructedWorld I G)
    (S : EquationStart G N n T Λ) :
    (∀ l r : Bool, IsOwnRunE S A hG W l r (globalRun S A hG W)) ∧
      ∀ (l r l' r' : Bool) (X X' : ℝ≥0 → Ω → MindState (Fin N) n T Λ)
        (hX : IsOwnRunE S A hG W l r X) (hX' : IsOwnRunE S A hG W l' r' X'),
        ∀ᵐ ω ∂G.μ, (∀ t, X t ω = X' t ω) ∧
          (∀ H : ℝ≥0, procRecords I.reads I.pause A.pause_positive hX.continuous H ω =
            procRecords I.reads I.pause A.pause_positive hX'.continuous H ω) ∧
          ∀ H r'' : ℕ, ∀ t ≤ (H : ℝ≥0),
            levelPushE (M := runLevel S A hG W H r'') hX.continuous hX.adapted l r
                (fun ω ↦ (S.state ω).val) t ω =
              levelPushE (M := runLevel S A hG W H r'') hX'.continuous hX'.adapted l' r'
                (fun ω ↦ (S.state ω).val) t ω := by
  refine ⟨fun l r ↦ (isOwnRunE_iff S A hG W l r _).mpr (globalRun_isOwnRun S A hG W),
    fun l r l' r' X X' hX hX' ↦ ?_⟩
  have h1 := (isOwnRunE_iff S A hG W l r X).mp hX
  have h2 := (isOwnRunE_iff S A hG W l' r' X').mp hX'
  have hpush : ∀ H r'' : ℕ, ∀ᵐ ω ∂G.μ, (∀ t ≤ (H : ℝ≥0), X t ω = X' t ω) →
      ∀ t ≤ (H : ℝ≥0),
        levelFree (M := runLevel S A hG W H r'') hX.continuous hX.adapted
            (fun ω ↦ (S.state ω).val) t ω =
          levelFree (M := runLevel S A hG W H r'') hX'.continuous hX'.adapted
            (fun ω ↦ (S.state ω).val) t ω ∧
        levelPush (M := runLevel S A hG W H r'') hX.continuous hX.adapted
            (fun ω ↦ (S.state ω).val) t ω =
          levelPush (M := runLevel S A hG W H r'') hX'.continuous hX'.adapted
            (fun ω ↦ (S.state ω).val) t ω := fun H r'' ↦
    levelPush_congr (M := runLevel S A hG W H r'') hX.continuous hX.adapted hX'.continuous
      hX'.adapted _
  filter_upwards [isOwnRun_unique S A hG W h1 h2,
    ae_all_iff.mpr fun H ↦ ae_all_iff.mpr fun r'' ↦ hpush H r'',
    ae_all_iff.mpr fun H ↦ ae_all_iff.mpr fun r'' ↦
      levelFreeE_eq (M := runLevel S A hG W H r'') hX.continuous hX.adapted l r
        (fun ω ↦ (S.state ω).val),
    ae_all_iff.mpr fun H ↦ ae_all_iff.mpr fun r'' ↦
      levelFreeE_eq (M := runLevel S A hG W H r'') hX'.continuous hX'.adapted l' r'
        (fun ω ↦ (S.state ω).val)] with ω hω hp e1 e2
  refine ⟨hω, fun H ↦ procRecords_congr_path _ _ _ hX.continuous hX'.continuous hω H,
    fun H r'' t ht ↦ ?_⟩
  rw [(e1 H r'' t).2, (e2 H r'' t).2]
  exact (hp H r'' (fun s _ ↦ hω s) t ht).2

end
end MindFormal.A771GlobalWellPosed
