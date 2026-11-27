import MindFormal.Run.A630TwoRaces.NativePulse
import MindFormal.Run.A630TwoRaces.Weighted
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB}
  {a : A} {H : ℝ≥0} {P : Prefix.Parameters E a H}

namespace FiniteData
variable (C : FiniteData P)

def AttentionControl (P : Prefix.Parameters E a H) (Lx Lv : ℝ) : Prop :=
  ∀ i (x y : ℝ≥0), (x : ℝ) ≤ 1 → (y : ℝ) ≤ 1 →
    ∀ v : Fin (n a) → V a → ℝ,
    (∀ b z, |v b z - mindValue P.center i b z| ≤ 1) →
    |readAtValue (E.observed.member a).reads.attention v x -
      readAtValue (E.observed.member a).reads.attention (mindValue P.center i) y| ≤
      Lx * |(x : ℝ) - y| + Lv * ‖v - mindValue P.center i‖

def QuietMargins (Lx Lv : ℝ) : Prop := ∀ t ∈ Icc 0 (H : ℝ), ∀ i,
  C.reference t i + C.Ex 0 < (E.observed.member a).reads.awarenessBar ∨
    readAtValue (E.observed.member a).reads.attention (mindValue P.center i)
      (C.reference t i).toNNReal + (Lx * C.Ex 0 + Lv * C.Ev) <
        (E.observed.member a).reads.attentionBar

variable {ω : Ω} (G : CertifiedPath P ω)

include G in
theorem focus_guard (t : ℝ) (ht : t ∈ Icc 0 (H : ℝ)) (i : Fin (N a)) :
    E.observed.nativeGuard H ω a true t i =
      min (mindActivity (E.observed.path a t.toNNReal ω) i -
        (E.observed.member a).reads.awarenessBar)
        (readAtValue (E.observed.member a).reads.attention
          (mindValue (E.observed.path a t.toNNReal ω) i)
          (mindActivity (E.observed.path a t.toNNReal ω) i).toNNReal -
            (E.observed.member a).reads.attentionBar) := by
  rw [guardProcess_native E.observed a true H ω ht]
  have hp : PhysicalMindState (E.observed.path a t.toNNReal ω) := by
    simpa only [G.realization.state, Real.toNNReal_coe] using
      G.realization.path.physical t.toNNReal
  have hstate : physicalRetract (E.observed.path a t.toNNReal ω) =
      ⟨E.observed.path a t.toNNReal ω, hp⟩ :=
    Subtype.ext (physicalRetract_of_physical hp)
  simp only [guardProcess, hstate, PhysicalNativeReads.guards, ContinuousMap.coe_mk,
    ite_true]
  congr 2
  apply congrArg (E.observed.member a).reads.attention
  apply Subtype.ext
  exact Prod.ext (Real.coe_toNNReal _ (hp.1 i)).symm rfl

variable {Lx Lv : ℝ} (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv)
  (hread : AttentionControl P Lx Lv) (hq : C.QuietMargins Lx Lv)

include G hLx hLv hread hq in
/-- A hypothetical first focus contradicts the deterministic strict
awareness/attention margins. The estimate is stopped jointly with the
actual first action, and no absence-of-focus premise is supplied. -/
theorem quiet_before_action (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) :
    (t : WithTop ℝ≥0) < firstQualification E.observed a true ω := by
  by_contra hn
  have hle : firstQualification E.observed a true ω ≤ t := le_of_not_gt hn
  have hs := (firstQualification_native_le E.observed a true H ω
    (C.release ω true) ht).mp hle
  cases hit : (firstSearch E.observed H ω a true (C.release ω true)).event with
  | none => simp only [firstTime, hit, WithTop.top_le_iff, WithTop.coe_ne_top] at hs
  | some p =>
    have ha := (firstSearch E.observed H ω a true (C.release ω true)).attained p.1 p.2 hit
    have hF := firstQualification_of_event E.observed a true H ω (C.release ω true) hit
    have hpt : p.1.toNNReal ≤ t := by
      simpa only [firstTime, hit, WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe] using hs
    have hpH : p.1.toNNReal ≤ H := hpt.trans ht
    have hpU : (p.1.toNNReal : WithTop ℝ≥0) ≤ P.endTime ω :=
      (WithTop.coe_le_coe.mpr hpt).trans htu
    have hz (s : ℝ≥0) (hs : s ≤ p.1.toNNReal) (i) :
        directPulse G.realization.path (unfocusedTarget G.realization.path) i s = 0 :=
      directPulse_zero_until_first G.realization (C.release ω true) (C.entering_pulse ω)
        p.1.toNNReal (le_of_eq hF.symm) s hs i
    have he (i) : |mindActivity (E.observed.path a p.1.toNNReal ω) i -
        C.reference p.1 i| ≤ C.Ex 0 := by
      have hh := C.activity_estimate_to G (p := 0) le_rfl _ hpH hpU
        (fun s hs i ↦ by rw [hz s hs i]; simp) i
      rw [hz _ le_rfl i, sub_zero] at hh
      simpa only [Real.coe_toNNReal _ ha.1] using hh
    have hb := G.box _ hpH hpU
    have hbar := C.reference_bounds p.1 ⟨ha.1, ha.2.1⟩ p.2
    have hy := hread p.2
      (mindActivity (E.observed.path a p.1.toNNReal ω) p.2).toNNReal
      (C.reference p.1 p.2).toNNReal
      (by rw [Real.coe_toNNReal _ (hb.1 p.2).1];
          simpa only [C.activity_radius] using (hb.1 p.2).2)
      (by rw [Real.coe_toNNReal _ hbar.1];
          have := (E.observed.member a).activity.g_pos; linarith [hbar.2])
      (mindValue (E.observed.path a p.1.toNNReal ω) p.2)
      (fun b z ↦ by simpa only [C.value_radius] using hb.2.2.2 p.2 b z)
    rw [Real.coe_toNNReal _ (hb.1 p.2).1, Real.coe_toNNReal _ hbar.1] at hy
    have hy' := hy.trans (add_le_add
      (mul_le_mul_of_nonneg_left (he p.2) hLx)
      (mul_le_mul_of_nonneg_left (C.value_norm G _ hpH hpU p.2) hLv))
    have hguard := ha.2.2
    rw [focus_guard G p.1 ⟨ha.1, ha.2.1⟩ p.2, le_min_iff] at hguard
    rcases hq p.1 ⟨ha.1, ha.2.1⟩ p.2 with hx | hY
    · have := (abs_le.mp (he p.2)).2
      linarith [hguard.1]
    · have := (abs_le.mp hy').2
      linarith [hguard.2]

include hLx hLv hread hq in
theorem quiet_pulse (t : ℝ≥0) (ht : t ≤ H)
    (htu : (t : WithTop ℝ≥0) ≤ P.endTime ω) (i : Fin (N a)) :
    directPulse G.realization.path (unfocusedTarget G.realization.path) i t = 0 :=
  directPulse_zero_until_first G.realization (C.release ω true) (C.entering_pulse ω)
    t (C.quiet_before_action G hLx hLv hread hq t ht htu).le t le_rfl i

def quietControl : PulseControl P where
  bound := 0
  lo := 0
  hi := 0
  bounded := fun _ G t ht htu i ↦ by
    rw [C.quiet_pulse G hLx hLv hread hq t ht htu i]; simp
  signed := fun _ G t ht htu i ↦ by
    rw [C.quiet_pulse G hLx hLv hread hq t ht htu i]; exact ⟨le_rfl, le_rfl⟩

end FiniteData
end
end MindFormal.A630TwoRaces
