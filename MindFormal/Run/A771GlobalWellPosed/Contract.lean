import MindFormal.Run.A771GlobalWellPosed.Endpoint
set_option linter.style.header false

/-!
02.12, **G01 — general physical well-posedness and endpoint transport: the public contract.**

Takes: an admitted mind under the equations (`EquationInstance` with `InstanceAdmission`: finitely
many contents, value elements, horizons, trace rates and Brownian sources; its amplitude may read
its state, input and focus; only activity is reflected, at zero; links and values are unbounded),
a completed ground carrying the finitely many independent Brownian sources
(`EquationGround`, `CompletedEquationGround`), a causal world (`ConstructedWorld`: jointly
measurable in finite action history and progressive randomness, its fixed-history inputs locally
bounded on one common probability-one set) and a finite physical start known at time zero
(`EquationStart`; no moment is assumed).

Provides: the global run (`globalRun`), continuous on every path, adapted and physical, which is a
strong run on the mind's own noise (`IsOwnRun`: at every level, up to its own exit and the level's
horizon, the activity-floor reflection of the start plus the drift integral plus the integral
against the sources of the mind's drift and amplitude read at its own state, its world input along
its own action record and its own focus pulse); any strong run is indistinguishable from it
(`isOwnRun_unique`), so are its timed native records on every horizon (`procRecords_congr_path`)
and its floor's push at every level (`levelPush_congr`; the push is described by `push_spec`).
Under any convention for the focus pulse's window endpoints (`IsOwnRunE`) the strong runs are the
same (`isOwnRunE_iff`), with the same free paths and pushes (`levelFreeE_eq`).

Proved scope: exactly the above, with no moment, cap, extra boundary, constant-noise or
stopping-time premise on a candidate run. Instantiation: a consumer passes the instance, admission,
completed ground, world and start, and reads the run as `globalRun S A hG W`; a supplied candidate
is identified with it by `isOwnRun_unique`.
-/

namespace MindFormal.A771GlobalWellPosed
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MindFormal.StateMindData MindFormal.ItoFiltration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*} [Fintype T]
  [Fintype Λ] [Fintype J] {G : EquationGround Ω J} (S : EquationStart G N n T Λ)
  {I : EquationInstance N n T Λ J} (A : InstanceAdmission I) (hG : CompletedEquationGround G)
  (W : ConstructedWorld I G)

/-- **02.12, G01: a strong run on the mind's own noise under the pulse's endpoint conventions**
`l` (each focus window closed on the left) and `r` (closed on the right). -/
structure IsOwnRunE (l r : Bool) (X : ℝ≥0 → Ω → MindState (Fin N) n T Λ) : Prop where
  continuous : ∀ ω, Continuous fun t ↦ X t ω
  adapted : StronglyAdapted G.filtration X
  solves : ∀ H r' : ℕ, SolvesOwnE (M := runLevel S A hG W H r') continuous adapted l r
    fun ω ↦ (S.state ω).val

/-- **Changing only the pulse's endpoint conventions changes nothing**: a strong run under any
convention is exactly a strong run under the native one. -/
theorem isOwnRunE_iff (l r : Bool) (X : ℝ≥0 → Ω → MindState (Fin N) n T Λ) :
    IsOwnRunE S A hG W l r X ↔ IsOwnRun S A hG W X := by
  constructor
  · intro h
    exact ⟨h.continuous, h.adapted, fun H r' ↦ (solvesOwnE_iff h.continuous h.adapted l r _).mp
      (h.solves H r')⟩
  · intro h
    exact ⟨h.continuous, h.adapted, fun H r' ↦ (solvesOwnE_iff h.continuous h.adapted l r _).mpr
      (h.solves H r')⟩

omit mΩ [Fintype T] [Fintype Λ] [Fintype J] in
/-- **Agreeing paths have the same timed records** on every horizon, read with any native reads
and pauses. -/
theorem procRecords_congr_path (R : PhysicalNativeReads N n T) (pause : Bool → ℝ)
    (hp : ∀ c, 0 < pause c) {X Y : ℝ≥0 → Ω → MindState (Fin N) n T Λ}
    (hX : ∀ ω, Continuous fun t ↦ X t ω) (hY : ∀ ω, Continuous fun t ↦ Y t ω) {ω : Ω}
    (h : ∀ t, X t ω = Y t ω) (H : ℝ≥0) :
    procRecords R pause hp hX H ω = procRecords R pause hp hY H ω := by
  have hpath : processPath hX H ω = processPath hY H ω := by
    ext u
    change X (Real.toNNReal u) ω _ = Y (Real.toNNReal u) ω _
    rw [h]
  simp only [procRecords, hpath]

/-- **02.12, G01: general physical well-posedness and endpoint transport.** The global run is a
strong run on the mind's own noise, physical at every time on almost every path; every strong run
is indistinguishable from it; and a strong run under any endpoint convention of the focus pulse is
a strong run. -/
theorem wellPosed :
    IsOwnRun S A hG W (globalRun S A hG W) ∧
      (∀ᵐ ω ∂G.μ, ∀ t, PhysicalMindState (globalRun S A hG W t ω)) ∧
      (∀ X, IsOwnRun S A hG W X → ∀ᵐ ω ∂G.μ, ∀ t, X t ω = globalRun S A hG W t ω) ∧
      ∀ l r X, IsOwnRunE S A hG W l r X ↔ IsOwnRun S A hG W X :=
  ⟨globalRun_isOwnRun S A hG W, globalRun_physical S A hG W,
    fun _ h ↦ isOwnRun_unique S A hG W h (globalRun_isOwnRun S A hG W),
    isOwnRunE_iff S A hG W⟩

end
end MindFormal.A771GlobalWellPosed
