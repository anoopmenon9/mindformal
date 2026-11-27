import MindFormal.Example.PageReductions.ActivityControl
import MindFormal.Example.PageReductions.JointTube
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false

/-! Robust wrong first actions after an arbitrary finite training prefix. -/
namespace MindFormal.PageReductions
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

def wrongControl (ν A c : ℝ) (w i : Fin N) (t : ℝ≥0) : ℝ :=
  if i = w then -ν * min (t : ℝ) c + ν * A * max ((t : ℝ) - c) 0 else -ν * t

theorem wrongControl_continuous (ν A c : ℝ) (w i : Fin N) :
    Continuous (wrongControl ν A c w i) := by
  unfold wrongControl
  split_ifs <;> fun_prop

theorem wrongControl_zero (ν A : ℝ) {c : ℝ} (hc : 0 ≤ c) (w i : Fin N) :
    wrongControl ν A c w i 0 = 0 := by
  simp [wrongControl, min_eq_left hc, max_eq_right (neg_nonpos.mpr hc)]

/-- Whatever occurred in teaching, positive independent activity innovations
permit an actual wrong first V act after any chosen finite prefix. The two
strict inequalities are only primitive threshold/control choices; all own-run
bounds and the native outcome are proved. -/
theorem wrong_first_positive (P : PageFamily.Parameters N)
    (G : EquationGround Ω (PageFamily.Coord N)) (hG : CompletedEquationGround G)
    (c h : ℝ≥0) (W : ConstructedWorld (PageFamily.mind P) G)
    (w : Fin N) (hwout : P.outputs w = true) (δ A : ℝ)
    (hδ : 0 < δ) (hA : 0 ≤ A)
    (hquiet : 2 * δ + 2 * P.a < P.action)
    (hhigh : P.action + 2 * P.a + 4 * δ <
      referenceActivity P.activity.ν A 0 h) :
    0 < G.μ {ω | ∃ t ∈ Icc (c : ℝ) (c + h),
      ((((PageFamily.experimentWorld P G hG (c+h) W).supportHistory ω).native
        (c+h) false).search 0).event = some (t, w)} := by
  let H := c+h
  let E := PageFamily.experimentWorld P G hG H W
  let y := wrongControl P.activity.ν A c w
  have hp := page_activity_tube P G hG H W y
    (wrongControl_continuous _ _ _ _) (wrongControl_zero _ _ c.property _) δ hδ
  apply hp.trans_le (measure_mono ?_)
  intro ω hω
  let R := E.supportHistory ω
  have hν : R.data.activity.ν = P.activity.ν := rfl
  have hstart (i : Fin N) : mindActivity (R.state 0) i = 0 := by
    rw [physicalGlobal_state_zero]
    rfl
  have hneg (i : Fin N) (hi : i ≠ w) : ∀ t ∈ Icc (0 : ℝ) H,
      mindActivity (R.state t) i ≤ 2 * δ := by
    apply suppress_global R i H hδ.le (hstart i)
    intro t ht
    have he := (hω i t.toNNReal (by simpa using Real.toNNReal_le_toNNReal ht.2)).le
    rw [hν]
    simpa [R, E, y, wrongControl, hi, Real.coe_toNNReal _ ht.1, sub_neg_eq_add] using he
  have hbefore (i : Fin N) : ∀ t ∈ Icc (0 : ℝ) c,
      mindActivity (R.state t) i ≤ 2 * δ := by
    apply suppress_global R i c hδ.le (hstart i)
    intro t ht
    have htH : t ≤ (H : ℝ) := ht.2.trans (by exact le_add_of_nonneg_right h.property)
    have he := (hω i t.toNNReal (by simpa using Real.toNNReal_le_toNNReal htH)).le
    have hc : max (t - c) 0 = 0 := max_eq_right (sub_nonpos.mpr ht.2)
    rw [hν]
    simpa [R, E, y, wrongControl, Real.coe_toNNReal _ ht.1, min_eq_left ht.2, hc,
      sub_neg_eq_add] using he
  have hrise : referenceActivity P.activity.ν A 0 h - 4 * δ ≤
      mindActivity (R.state H) w := by
    have he := raise_global R w H ⟨c, c.property, le_add_of_nonneg_right h.property⟩
      (δ := 2 * δ) (by linarith) hA ?_
    · rw [hν] at he
      dsimp [H] at he ⊢
      simp only [add_sub_cancel_left] at he
      linarith
    · intro t ht
      change (c : ℝ) ≤ t ∧ t ≤ (H : ℝ) at ht
      have htc : 0 ≤ t := c.property.trans ht.1
      have h1 := (hω w t.toNNReal (by simpa using Real.toNNReal_le_toNNReal ht.2)).le
      have h0 := (hω w c (by dsimp [H]; exact le_add_of_nonneg_right h.property)).le
      have hyt : y w t.toNNReal = -P.activity.ν * c + P.activity.ν * A * (t-c) := by
        simp [y, wrongControl, Real.coe_toNNReal _ htc, min_eq_right ht.1,
          max_eq_left (sub_nonneg.mpr ht.1)]
      have hyc : y w c = -P.activity.ν * c := by simp [y, wrongControl]
      rw [hyt] at h1
      rw [hyc] at h0
      have hb := (abs_sub (R.driver t.toNNReal (.inr (.inl w)) -
        (-P.activity.ν * c + P.activity.ν * A * (t-c)))
        (R.driver c (.inr (.inl w)) - (-P.activity.ν * c))).trans (add_le_add h1 h0)
      rw [hν]
      simpa only [Real.toNNReal_coe] using
        (show |R.driver t.toNNReal (.inr (.inl w)) - R.driver c (.inr (.inl w)) -
          P.activity.ν * A * (t-c)| ≤ 2 * δ by convert hb using 1 <;> congr 1 <;> ring)
  have hscore (t : ℝ) (i : Fin N) :
      |(PageFamily.mind P).reads.output (physicalReadState i (R.realPath t)) -
        mindActivity (R.state t) i| < 2 * P.a :=
    PageFamily.score_error P.a_pos (physicalReadState i (R.realPath t)).val
  have hguard (t : ℝ) (i : Fin N) (hb : mindActivity (R.state t) i ≤ 2 * δ) :
      R.reads.guards false (R.realPath t) i < 0 := by
    have ho := hscore t i
    change (if P.outputs i then PageFamily.score P.a (physicalReadState i (R.realPath t)).val -
      P.action else -1) < 0
    split_ifs
    · change |PageFamily.score P.a (physicalReadState i (R.realPath t)).val -
        mindActivity (R.state t) i| < 2 * P.a at ho
      linarith [(abs_lt.mp ho).2]
    · norm_num
  have hqual : 0 ≤ R.reads.guards false (R.realPath H) w := by
    have ho := (abs_lt.mp (hscore H w)).1
    change 0 ≤ if P.outputs w then PageFamily.score P.a
      (physicalReadState w (R.realPath H)).val - P.action else -1
    rw [hwout]
    change 0 ≤ PageFamily.score P.a (physicalReadState w (R.realPath H)).val - P.action
    change -(2 * P.a) < PageFamily.score P.a (physicalReadState w (R.realPath H)).val -
      mindActivity (R.state H) w at ho
    linarith
  let S := R.native H false
  have he := native_first_certificate (S.search 0) w
    (L := c) (U := H) (by rw [S.initial_release]; exact H.property) le_rfl
    (fun t ht hc i ↦ hguard t i (hbefore i t ⟨by simpa [S.initial_release] using ht, hc.le⟩))
    hqual (fun t ht i hi hgi ↦ False.elim
      ((not_lt_of_ge hgi) (hguard t i (hneg i hi t ⟨c.property.trans ht.1, ht.2⟩))))
  exact he

end
end MindFormal.PageReductions
