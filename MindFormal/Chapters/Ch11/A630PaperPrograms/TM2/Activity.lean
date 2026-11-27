import MindFormal.Chapters.Ch11.A630PaperPrograms.TM2.Numeric
import MindFormal.Run.RestartedActivity

set_option linter.style.header false

/-! CR0 activity bounds on a window of the original run. The incoming
state, native pulse, and zero - floor reflection are all retained. Target
bounds use an open left endpoint, allowing the strict - past return at a cut. -/
namespace MindFormal.A630TM2
noncomputable section
open Set MeasureTheory
open Logic.L82.Paper

variable {N : ℕ}

theorem activity_unit_reentry_upper {m x0 ν x : ℝ}
    (hmmax : m ≤ 1 / 128) (hx0 : x0 ≤ 11 / 10) (hν : 20 ≤ ν)
    (hx : x ≤ 1 + (x0 - 1) * Real.exp (-ν) + m / 16) : x ≤ 11 / 10 := by
  have he := unit_decay_bound hν
  have hp := (Real.exp_pos (-ν)).le
  have hxmul := mul_le_mul_of_nonneg_right hx0 hp
  nlinarith


theorem activity_window_bracket (G : PhysicalGlobalData N 2 Unit Unit)
    {a t lo hi b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (i : Fin N)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hlh : lo ≤ hi) (hb : 0 ≤ b)
    (hnoise : ∀ s ∈ Icc 0 t,
      |G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ s ∈ Ioc 0 t, lo ≤ G.target i (a + s) ∧ G.target i (a + s) ≤ hi) :
    lo + (G.x a i - lo) * Real.exp (-G.data.activity.ν * t) - 2 * b ≤ G.x (a + t) i ∧
      G.x (a + t) i ≤ hi + (G.x a i - hi) * Real.exp (-G.data.activity.ν * t) + 2 * b := by
  have hT : ∀ r ∈ Ioc a (a + t), lo ≤ G.target i r ∧ G.target i r ≤ hi := by
    intro r hr
    have h := htarget (r - a) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simpa only [add_sub_cancel] using h
  have hξ : ∀ r ∈ Icc a (a + t),
      |G.driver r.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ b := by
    intro r hr
    have h := hnoise (r - a) ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simpa only [add_sub_cancel] using h
  simpa only [referenceActivity, add_sub_cancel_left, PhysicalGlobalData.x] using
    G.activity_from_bounds i ha (by linarith : a ≤ a + t) hlo hhi hlh hb hT hξ

theorem activity_upper_from (G : PhysicalGlobalData N 2 Unit Unit)
    {a size : ℝ} (ha : 0 ≤ a) (hsize : 4 ≤ size)
    (hx0 : ∀ i, G.x a i ≤ 11 / 10)
    (hnoise : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      |G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ activityNoiseRoom size)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin N) : G.x (a + t) i < 2 := by
  have hm := room_bounds hsize
  have hmpos := hm.1
  have hb : 0 ≤ activityNoiseRoom size := by unfold activityNoiseRoom; positivity
  have h := (activity_window_bracket G ha ht.1 i (lo := 0) (hi := 1)
    le_rfl zero_le_one zero_le_one hb
    (fun s hs ↦ hnoise i s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s _ ↦ ⟨(G.target_bounds i (a + s)).1, by
      linarith [(G.target_bounds i (a + s)).2, G.data.activity.g_pos]⟩)).2
  have he0 := (Real.exp_pos (-G.data.activity.ν * t)).le
  have he1 : Real.exp (-G.data.activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos, ht.1])
  dsimp only [activityNoiseRoom] at h
  nlinarith [mul_le_mul_of_nonneg_right (hx0 i) he0]

theorem trace_upper_from (G : PhysicalGlobalData N 2 Unit Unit)
    {a size : ℝ} (ha : 0 ≤ a) (hsize : 4 ≤ size)
    (hx0 : ∀ i, G.x a i ≤ 11 / 10) (hr0 : ∀ i, G.r a i () ≤ 2)
    (hnoise : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      |G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ activityNoiseRoom size)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin N) : G.r (a + t) i () ≤ 2 := by
  apply G.trace_le_from ha (by linarith [ht.1] : a ≤ a + t) (X := 2) le_rfl
    (fun j _ ↦ hr0 j)
  intro s hs j
  have h := activity_upper_from G ha hsize hx0 hnoise (s - a)
    ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩ j
  simpa only [add_sub_cancel, PhysicalGlobalData.x] using h.le

theorem activity_lower_from (G : PhysicalGlobalData N 2 Unit Unit)
    {a size t : ℝ} (ha : 0 ≤ a) (hsize : 4 ≤ size) (ht : t ∈ Icc (0 : ℝ) 1)
    (i : Fin N) (hstart : 3 * activityRoom size / 2 ≤ G.x a i)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) 1,
      |G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ activityNoiseRoom size)
    (htarget : ∀ s ∈ Ioc 0 t, 2 * activityRoom size ≤ G.target i (a + s)) :
    activityRoom size < G.x (a + t) i := by
  have hm := room_bounds hsize
  have hmpos := hm.1
  have hb : 0 ≤ activityNoiseRoom size := by unfold activityNoiseRoom; positivity
  have h := (activity_window_bracket G ha ht.1 i
    (lo := 2 * activityRoom size) (hi := 1) (by positivity) zero_le_one
    (by linarith [hm.2]) hb (fun s hs ↦ hnoise s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ ⟨htarget s hs, by
      linarith [(G.target_bounds i (a + s)).2, G.data.activity.g_pos]⟩)).1
  have he0 := (Real.exp_pos (-G.data.activity.ν * t)).le
  have he1 : Real.exp (-G.data.activity.ν * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos, ht.1])
  dsimp only [activityNoiseRoom] at h
  nlinarith [mul_nonneg hm.1.le (sub_nonneg.mpr he1),
    mul_le_mul_of_nonneg_right hstart he0]

theorem activity_reentry_from (G : PhysicalGlobalData N 2 Unit Unit)
    {a size : ℝ} (ha : 0 ≤ a) (hsize : 4 ≤ size) (hν : 20 ≤ G.data.activity.ν)
    (i : Fin N) (hxlo : 3 * activityRoom size / 2 ≤ G.x a i)
    (hxhi : G.x a i ≤ 11 / 10)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) 1,
      |G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ activityNoiseRoom size)
    (htarget : ∀ s ∈ Ioc (0 : ℝ) 1, 2 * activityRoom size ≤ G.target i (a + s)) :
    3 * activityRoom size / 2 ≤ G.x (a + 1) i ∧ G.x (a + 1) i ≤ 11 / 10 := by
  have hm := room_bounds hsize
  have hmpos := hm.1
  have hb : 0 ≤ activityNoiseRoom size := by unfold activityNoiseRoom; positivity
  have h := activity_window_bracket G ha zero_le_one i
    (lo := 2 * activityRoom size) (hi := 1) (by positivity) zero_le_one
    (by linarith [hm.2]) hb hnoise (fun s hs ↦ ⟨htarget s hs, by
      linarith [(G.target_bounds i (a + s)).2, G.data.activity.g_pos]⟩)
  dsimp only [activityNoiseRoom] at h
  simp only [mul_one] at h
  constructor
  · apply activity_unit_reentry_lower hm.1 hxlo hν
    convert h.1 using 1; ring
  · apply activity_unit_reentry_upper hm.2 hxhi hν
    convert h.2 using 1; ring

theorem activity_reentry_strict_from (G : PhysicalGlobalData N 2 Unit Unit)
    {a size : ℝ} (ha : 0 ≤ a) (hsize : 4 ≤ size) (hν : 20 ≤ G.data.activity.ν)
    (i : Fin N) (hxlo : 3 * activityRoom size / 2 ≤ G.x a i)
    (hxhi : G.x a i ≤ 11 / 10)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) 1,
      |G.driver (a + s).toNNReal (.inr (.inl i)) -
        G.driver a.toNNReal (.inr (.inl i))| ≤ activityNoiseRoom size)
    (htarget : ∀ s ∈ Ioc (0 : ℝ) 1, 2 * activityRoom size ≤ G.target i (a + s)) :
    G.x (a + 1) i ∈ Ioo (3 * activityRoom size / 2) (11 / 10) := by
  have hm := room_bounds hsize
  have hmpos := hm.1
  have hb := (activity_noise_room_positive hsize).le
  have h := activity_window_bracket G ha zero_le_one i
    (lo := 2 * activityRoom size) (hi := 1) (by positivity) zero_le_one
    (by linarith [hm.2]) hb hnoise (fun s hs ↦ ⟨htarget s hs, by
      linarith [(G.target_bounds i (a + s)).2, G.data.activity.g_pos]⟩)
  dsimp only [activityNoiseRoom] at h
  simp only [mul_one] at h
  have he := unit_decay_bound hν
  have hp := (Real.exp_pos (-G.data.activity.ν)).le
  have hmullo := mul_le_mul_of_nonneg_right hxlo hp
  have hmulhi := mul_le_mul_of_nonneg_right hxhi hp
  have hmexp := mul_le_mul_of_nonneg_left he hm.1.le
  constructor <;> nlinarith [hm.1, hm.2]

end
end MindFormal.A630TM2
