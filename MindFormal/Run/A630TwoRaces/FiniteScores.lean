import MindFormal.Run.A630TwoRaces.FiniteEstimate
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

namespace FiniteData
variable (C : FiniteData P)

def lowerActivity (p : ℝ) (lo : ℝ → Fin (N a) → ℝ) (t : ℝ) (i : Fin (N a)) : ℝ :=
  max 0 (C.reference t i + lo t i - C.Ex p)
def upperActivity (p : ℝ) (hi : ℝ → Fin (N a) → ℝ) (t : ℝ) (i : Fin (N a)) : ℝ :=
  max 0 (C.reference t i + hi t i + C.Ex p)
def lowerScore (p Lv : ℝ) (lo : ℝ → Fin (N a) → ℝ) (t : ℝ) (i : Fin (N a)) : ℝ :=
  readAtValue (E.observed.member a).reads.output (mindValue P.center i)
    (C.lowerActivity p lo t i).toNNReal - Lv * C.Ev
def upperScore (p Lv : ℝ) (hi : ℝ → Fin (N a) → ℝ) (t : ℝ) (i : Fin (N a)) : ℝ :=
  readAtValue (E.observed.member a).reads.output (mindValue P.center i)
    (C.upperActivity p hi t i).toNNReal + Lv * C.Ev

/-- The value Lipschitz estimate is needed at actual activities in [0,1].
Admission supplies global activity monotonicity, so the deterministic lower
and upper activities need not be physical caps or remain below one. -/
def OutputValueControl (P : Prefix.Parameters E a H) (Lv : ℝ) : Prop :=
  ∀ i (x : ℝ≥0), (x : ℝ) ≤ 1 → ∀ v : Fin (n a) → V a → ℝ,
    (∀ b z, |v b z - mindValue P.center i b z| ≤ 1) →
    |readAtValue (E.observed.member a).reads.output v x -
      readAtValue (E.observed.member a).reads.output (mindValue P.center i) x| ≤
      Lv * ‖v - mindValue P.center i‖

variable {ω : Ω} (G : CertifiedPath P ω)

theorem activity_envelopes {p : ℝ} (hp : 0 ≤ p)
    (lo hi : ℝ → Fin (N a) → ℝ)
    (hpulse : ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
      |directPulse G.realization.path (unfocusedTarget G.realization.path) i t| ≤ p)
    (hsign : ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
      lo t i ≤ directPulse G.realization.path (unfocusedTarget G.realization.path) i t ∧
      directPulse G.realization.path (unfocusedTarget G.realization.path) i t ≤ hi t i)
    (t : ℝ≥0) (ht : t ≤ H) (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) :
    C.lowerActivity p lo t i ≤ mindActivity (E.observed.path a t ω) i ∧
      mindActivity (E.observed.path a t ω) i ≤ C.upperActivity p hi t i := by
  have he := abs_le.mp (C.activity_estimate G hp hpulse t ht htu i)
  have hs := hsign t ht htu i
  have hn := (G.box t ht htu).1 i |>.1
  exact ⟨max_le hn (by linarith),
    (show mindActivity (E.observed.path a t ω) i ≤
      C.reference t i + hi t i + C.Ex p by linarith).trans (le_max_right _ _)⟩

theorem score_envelopes {p Lv : ℝ} (hp : 0 ≤ p) (hLv : 0 ≤ Lv)
    (lo hi : ℝ → Fin (N a) → ℝ) (hread : OutputValueControl P Lv)
    (hpulse : ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
      |directPulse G.realization.path (unfocusedTarget G.realization.path) i t| ≤ p)
    (hsign : ∀ t ≤ H, (t : WithTop ℝ≥0) ≤ P.endTime ω → ∀ i,
      lo t i ≤ directPulse G.realization.path (unfocusedTarget G.realization.path) i t ∧
      directPulse G.realization.path (unfocusedTarget G.realization.path) i t ≤ hi t i)
    (t : ℝ≥0) (ht : t ≤ H) (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) :
    C.lowerScore p Lv lo t i ≤
        readAtValue (E.observed.member a).reads.output
          (mindValue (E.observed.path a t ω) i) (mindActivity (E.observed.path a t ω) i).toNNReal ∧
      readAtValue (E.observed.member a).reads.output
          (mindValue (E.observed.path a t ω) i) (mindActivity (E.observed.path a t ω) i).toNNReal ≤
        C.upperScore p Lv hi t i := by
  have hb := G.box t ht htu
  have hx := C.activity_envelopes G hp lo hi hpulse hsign t ht htu i
  have hm := (E.admitted a).output_activity_monotone (mindValue P.center i)
  have hlo := hm (Real.toNNReal_mono hx.1)
  have hhi := hm (Real.toNNReal_mono hx.2)
  have hl := hread i (mindActivity (E.observed.path a t ω) i).toNNReal
    (by rw [Real.coe_toNNReal _ (hb.1 i).1]; simpa only [C.activity_radius] using (hb.1 i).2)
    (mindValue (E.observed.path a t ω) i)
    (fun b z ↦ by simpa only [C.value_radius] using hb.2.2.2 i b z)
  have hv := mul_le_mul_of_nonneg_left (C.value_norm G t ht htu i) hLv
  have he := abs_le.mp (hl.trans hv)
  change readAtValue (E.observed.member a).reads.output (mindValue P.center i)
    (C.lowerActivity p lo t i).toNNReal ≤
    readAtValue (E.observed.member a).reads.output (mindValue P.center i)
      (mindActivity (E.observed.path a t ω) i).toNNReal at hlo
  change readAtValue (E.observed.member a).reads.output (mindValue P.center i)
    (mindActivity (E.observed.path a t ω) i).toNNReal ≤
    readAtValue (E.observed.member a).reads.output (mindValue P.center i)
      (C.upperActivity p hi t i).toNNReal at hhi
  dsimp only [lowerScore, upperScore]
  constructor <;> linarith

include G in
theorem action_guard (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    E.observed.nativeGuard H ω a false t i =
      if (E.observed.member a).reads.outputs i then
        readAtValue (E.observed.member a).reads.output
          (mindValue (E.observed.path a t.toNNReal ω) i)
          (mindActivity (E.observed.path a t.toNNReal ω) i).toNNReal -
            (E.observed.member a).reads.actionBar else -1 := by
  rw [guardProcess_native E.observed a false H ω ht]
  have hp : PhysicalMindState (E.observed.path a t.toNNReal ω) := by
    simpa only [G.realization.state, Real.toNNReal_coe] using
      G.realization.path.physical t.toNNReal
  have hstate : physicalRetract (E.observed.path a t.toNNReal ω) =
      ⟨E.observed.path a t.toNNReal ω, hp⟩ :=
    Subtype.ext (physicalRetract_of_physical hp)
  simp only [guardProcess, hstate, PhysicalNativeReads.guards, ContinuousMap.coe_mk,
    Bool.false_eq_true, ite_false]
  congr 1
  congr 1
  apply congrArg (E.observed.member a).reads.output
  apply Subtype.ext
  exact Prod.ext (Real.coe_toNNReal _ (hp.1 i)).symm rfl

end FiniteData
end
end MindFormal.A630TwoRaces
