import MindFormal.Tools.ScalarRestart
import MindFormal.Run.ScalarTargetComparison
import MindFormal.Run.ScalarOUDeviation
import MindFormal.Run.ScoreCorridor
set_option linter.style.header false

/-! The existing scalar comparison on a nonzero-time window of the original
physical run. Strict-past inputs may retain their old value at the cut. -/
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The finite window's activity is a restriction of the original state. -/
theorem PhysicalGlobalData.window_activity (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (i : Fin N) (r : HorizonTime (H : ℝ)) :
    pathCoordinate ((G.toFinite H).response (G.toFinite H).coupledHistory) (.inr (.inl i)) r =
      mindActivity (G.state r) i := by
  exact (congrArg (fun z ↦ mindActivity z i)
    ((physicalGlobal_state_eq G H r r.property).trans
      (Set.IccExtend_val H.property _ r))).symm

/-- The finite window retains the same original innovation. -/
theorem PhysicalGlobalData.window_driver (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (i : Fin N) (r : HorizonTime (H : ℝ)) :
    pathCoordinate (G.toFinite H).driver (.inr (.inl i)) r =
      G.driver (r : ℝ).toNNReal (.inr (.inl i)) := by
  change G.driver ⟨r, r.property.1⟩ (.inr (.inl i)) = _
  have he : (⟨r, r.property.1⟩ : ℝ≥0) = (r : ℝ).toNNReal := by
    ext
    exact (Real.coe_toNNReal _ r.property.1).symm
  rw [he]

/-- A shifted coordinate still reads the same original activity at the translated time. -/
theorem PhysicalGlobalData.shift_activity (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : HorizonTime (H : ℝ)) (i : Fin N)
    (r : HorizonTime ((H : ℝ) - c)) :
    shiftPath c (pathCoordinate ((G.toFinite H).response
      (G.toFinite H).coupledHistory) (.inr (.inl i))) r =
        mindActivity (G.state (c+r)) i := G.window_activity H i (shiftTime c r)

/-- A shifted driver is the original innovation evaluated at the translated time. -/
theorem PhysicalGlobalData.shift_driver (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : HorizonTime (H : ℝ)) (i : Fin N)
    (r : HorizonTime ((H : ℝ) - c)) :
    shiftPath c (pathCoordinate (G.toFinite H).driver (.inr (.inl i))) r =
      G.driver ((c : ℝ)+r).toNNReal (.inr (.inl i)) :=
  G.window_driver H i (shiftTime c r)

/-- The finite window's actual target includes the original world and native pulse. -/
theorem PhysicalGlobalData.window_target (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (i : Fin N) {r : ℝ} (hr : r ∈ Icc 0 (H : ℝ)) :
    (G.toFinite H).scalarTarget (G.toFinite H).coupledHistory i r = G.target i r := by
  unfold PhysicalGlobalData.target PhysicalCouplingData.scalarTarget
  rw [physicalGlobal_input_eq G H r hr, physicalGlobal_state_eq G H r hr,
    show G.pulse r = historyPulse ((G.toFinite H).pause true)
      ((G.toFinite H).coupledHistory true).val r from
        funext (physicalGlobal_pulse_eq G H r hr)]
  rfl

/-- Scalar dynamics after a cut are a restriction and shift of the original
physical run. No second run or supplied reflection law is introduced. -/
theorem PhysicalGlobalData.activity_window_dynamics (G : PhysicalGlobalData N n T Λ)
    (H : ℝ≥0) (c : HorizonTime (H : ℝ)) (i : Fin N) :
    let hc : 0 ≤ (H : ℝ)-c := sub_nonneg.mpr c.property.2
    let x := pathCoordinate ((G.toFinite H).response (G.toFinite H).coupledHistory) (.inr (.inl i))
    let w := pathCoordinate (G.toFinite H).driver (.inr (.inl i))
    ScalarDynamics hc (shiftPath c x) (shiftPath c w)
      (fun r ↦ G.data.activity.ν*(G.target i (c+r)-(shiftPath c x).IccExtend hc r)) := by
  dsimp only
  let D := G.toFinite H
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
  let hc : 0 ≤ (H : ℝ)-c := sub_nonneg.mpr c.property.2
  have hb := (physical_scalar_dynamics D D.coupledHistory i).shift c
  apply hb.congr_forcing
  intro r hr
  have har : (c : ℝ)+r ∈ Icc 0 (H : ℝ) := ⟨by linarith [c.property.1, hr.1], by
    linarith [hr.2]⟩
  have hrr : r ∈ Icc 0 ((H : ℝ) - c) := ⟨hr.1.le, hr.2.le⟩
  change G.data.activity.ν*(D.scalarTarget D.coupledHistory i (c+r)-x.IccExtend H.property (c+r)) =
    G.data.activity.ν*(G.target i (c+r)-(shiftPath c x).IccExtend hc r)
  rw [G.window_target H i har,
    show x.IccExtend H.property (c+r) = x ⟨c+r, har⟩ from
      Set.IccExtend_val H.property x ⟨c+r, har⟩,
    show (shiftPath c x).IccExtend hc r = shiftPath c x ⟨r, hrr⟩ from
      Set.IccExtend_val hc (shiftPath c x) ⟨r, hrr⟩]
  rfl

/-- The actual target bounds and original driver increments enclose activity
after any nonnegative cut. The target condition is on (a,t], so an input's
single old endpoint value is not silently replaced by its returned value. -/
theorem PhysicalGlobalData.activity_from_bounds (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) {a t lo hi b : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hlh : lo ≤ hi) (hb : 0 ≤ b)
    (hT : ∀ r ∈ Ioc a t, lo ≤ G.target i r ∧ G.target i r ≤ hi)
    (hξ : ∀ r ∈ Icc a t,
      |G.driver r.toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    referenceActivity G.data.activity.ν lo (mindActivity (G.state a) i) (t - a) - 2 * b ≤
        mindActivity (G.state t) i ∧
      mindActivity (G.state t) i ≤
        referenceActivity G.data.activity.ν hi (mindActivity (G.state a) i) (t - a) + 2 * b := by
  let H : ℝ≥0 := ⟨t, ha.trans hat⟩
  let D := G.toFinite H
  let c : HorizonTime (H : ℝ) := ⟨a, ha, hat⟩
  let hc : 0 ≤ (H : ℝ) - c := sub_nonneg.mpr hat
  let ν : ℝ≥0 := ⟨G.data.activity.ν, G.data.activity.ν_pos.le⟩
  let x := pathCoordinate (D.response D.coupledHistory) (.inr (.inl i))
  let w := pathCoordinate D.driver (.inr (.inl i))
  let xx := shiftPath c x
  let ww := shiftPath c w
  let target : ℝ → ℝ := fun r ↦ if r = 0 then lo else G.target i (a + r)
  let e : HorizonTime ((H : ℝ) - c) := ⟨t - a, hc, le_rfl⟩
  let o : HorizonTime ((H : ℝ) - c) := ⟨0, le_rfl, hc⟩
  have hzero : shiftTime c o = c := by apply Subtype.ext; exact add_zero _
  have hx (r : HorizonTime (H : ℝ)) : x r = mindActivity (G.state r) i :=
    G.window_activity H i r
  have hw (r : HorizonTime (H : ℝ)) :
      w r = G.driver (r : ℝ).toNNReal (.inr (.inl i)) := G.window_driver H i r
  have hbase := G.activity_window_dynamics H c i
  have hd : ScalarDynamics hc xx ww
      (fun r ↦ (ν : ℝ)*(target r-xx.IccExtend hc r)) := by
    apply hbase.congr_forcing
    intro r hr
    change G.data.activity.ν*(G.target i (a+r)-xx.IccExtend hc r) =
      G.data.activity.ν*((if r = 0 then lo else G.target i (a+r))-xx.IccExtend hc r)
    rw [ite_eq_right (ne_of_gt hr.1)]
  have htargets (r : HorizonTime ((H : ℝ) - c)) (_hr : r ≤ e) :
      lo ≤ target r ∧ target r ≤ hi := by
    dsimp only [target]
    split_ifs with h
    · exact ⟨le_rfl, hlh⟩
    · have hrpos : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (Ne.symm h)
      exact hT (a + r) ⟨by linarith, by
        have hh : (r : ℝ) ≤ t - a := r.property.2
        linarith⟩
  have hnoise (r : HorizonTime ((H : ℝ) - c)) (_hr : r ≤ e) :
      |ww r - ww o| ≤ b := by
    change |w (shiftTime c r) - w (shiftTime c o)| ≤ b
    rw [hzero, hw, hw]
    exact hξ (a + r) ⟨by linarith [r.property.1], by
      have hh : (r : ℝ) ≤ t - a := r.property.2
      linarith⟩
  have enc := scalar_target_enclosure hc ν xx ww target hd e htargets
  have dl := scalarOU_reference_deviation hc ν hlo (hd.nonnegative o) ww e hb hnoise
  have du := scalarOU_reference_deviation hc ν hhi (hd.nonnegative o) ww e hb hnoise
  have hx0 : xx o = mindActivity (G.state a) i := by
    change x (shiftTime c o) = _
    rw [hzero, hx]
  have hxe : xx e = mindActivity (G.state t) i := by
    change x (shiftTime c e) = _
    rw [hx]
    congr 2
    change a + (t - a) = t
    ring
  change referenceActivity (ν : ℝ) lo (mindActivity (G.state a) i) (t - a) - 2 * b ≤
    mindActivity (G.state t) i ∧ mindActivity (G.state t) i ≤
      referenceActivity (ν : ℝ) hi (mindActivity (G.state a) i) (t - a) + 2 * b
  change |scalarOU hc ν lo (xx o) ww e -
    referenceActivity (ν : ℝ) lo (xx o) (t - a)| ≤ 2 * b at dl
  change |scalarOU hc ν hi (xx o) ww e -
    referenceActivity (ν : ℝ) hi (xx o) (t - a)| ≤ 2 * b at du
  rw [hx0] at dl du
  rw [hx0, hxe] at enc
  constructor <;> linarith [(abs_le.mp dl).1, (abs_le.mp du).2, enc.1, enc.2]

end
end MindFormal
