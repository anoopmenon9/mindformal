import MindFormal.Chapters.Ch10.L82.PrimitiveReentry
import MindFormal.Chapters.Ch06.NoiseThreshold
import MindFormal.Run.ScoreCorridor

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Activity re-entry arithmetic on the continuing native path. The
source's complete moving target bounds are explicit local premises.
They still need to be obtained uniformly from the constructed interpreter
mind and world. No target is held in the actual equation, and these
comparisons do not insert a reset or omit the reflecting coordinate. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set MeasureTheory

theorem room_bounds {n : ℝ} (hn : 4 ≤ n) :
    0<activityRoom n ∧ activityRoom n ≤ 1/1024 := by
  unfold activityRoom
  have hd : 0<256*n := by linarith
  refine ⟨div_pos one_pos hd,(div_le_iff₀ hd).mpr ?_⟩
  nlinarith

theorem unit_decay_bound {ν : ℝ} (hν : 20 ≤ ν) : Real.exp (-ν) ≤ 1/121 := by
  have he := Real.add_one_le_exp (ν/2)
  have hp := (Real.exp_pos (ν/2)).le
  have hm : Real.exp ν=Real.exp (ν/2)*Real.exp (ν/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hl : (121:ℝ) ≤ Real.exp ν := by rw [hm]; nlinarith
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hl

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Bounds use the full actual target over a unit block. They are
transported through the saved convolution and reflection estimate. -/
theorem actual_unit_activity_bracket (P : PhysicalGlobalData N n T Λ)
    (i : Fin N) {lo hi b : ℝ}
    (hnoise : ∀ s∈Icc (0:ℝ) 1,|mindActivity (P.driver s.toNNReal) i| ≤ b)
    (hlo : ∀ s∈Icc (0:ℝ) 1,lo ≤ P.target i s)
    (hhi : ∀ s∈Icc (0:ℝ) 1,P.target i s ≤ hi) :
    lo+(P.x 0 i-lo)*Real.exp (-P.data.activity.ν)-2*b ≤ P.x 1 i ∧
      P.x 1 i ≤ hi+(P.x 0 i-hi)*Real.exp (-P.data.activity.ν)+2*b := by
  have hl := expConv_mono P.data.activity.ν_pos (by norm_num : (0:ℝ) ≤ 1)
    (le_refl (P.x 0 i)) intervalIntegrable_const (P.target_integrable i (by norm_num)) hlo
  have hh := expConv_mono P.data.activity.ν_pos (by norm_num : (0:ℝ) ≤ 1)
    (le_refl (P.x 0 i)) (P.target_integrable i (by norm_num)) intervalIntegrable_const hhi
  rw [expConv_const _ _ _ _ P.data.activity.ν_pos] at hl hh
  have he := abs_le.mp (P.activity_near_targetConv i hnoise 1 ⟨by norm_num,le_rfl⟩)
  change _ ≤ P.targetConv i 1 at hl
  change P.targetConv i 1 ≤ _ at hh
  simp only [mul_one] at hl hh
  change -(2*b) ≤ P.x 1 i-P.targetConv i 1 ∧ P.x 1 i-P.targetConv i 1 ≤ 2*b at he
  constructor <;> linarith [he.1,he.2]

theorem foreground_unit_lower {m x0 ν x : ℝ} (hmmax : m ≤ 1/1024)
    (hx0 : 0 ≤ x0) (hν : 20 ≤ ν)
    (hx : (41/100)+(x0-41/100)*Real.exp (-ν)-m/16 ≤ x) :
    (81/200:ℝ)<x := by
  have he := unit_decay_bound hν
  have hp := (Real.exp_pos (-ν)).le
  nlinarith [mul_nonneg hx0 hp]

theorem background_unit_upper {m x0 ν x : ℝ} (hmmax : m ≤ 1/1024)
    (hx0 : x0 ≤ 11/10) (hν : 20 ≤ ν)
    (hx : x ≤ (12/100)+(x0-12/100)*Real.exp (-ν)+m/16) :
    x<129/1000 := by
  have he := unit_decay_bound hν
  have hp := (Real.exp_pos (-ν)).le
  have hxmul := mul_le_mul_of_nonneg_right hx0 hp
  nlinarith

theorem activity_unit_reentry_lower {m x0 ν x : ℝ} (hm : 0 < m)
    (hx0 : 3*m/2 ≤ x0) (hν : 20 ≤ ν)
    (hx : 2*m+(x0-2*m)*Real.exp (-ν)-m/16 ≤ x) : 3*m/2 ≤ x := by
  have he := unit_decay_bound hν
  have hp := (Real.exp_pos (-ν)).le
  have hxmul := mul_le_mul_of_nonneg_right hx0 hp
  have hme := mul_le_mul_of_nonneg_left he hm.le
  nlinarith

theorem activity_unit_reentry_upper {m x0 ν x : ℝ}
    (hmmax : m ≤ 1/1024) (hx0 : x0 ≤ 11/10) (hν : 20 ≤ ν)
    (hx : x ≤ 1+(x0-1)*Real.exp (-ν)+m/16) : x ≤ 11/10 := by
  have he := unit_decay_bound hν
  have hp := (Real.exp_pos (-ν)).le
  have hxmul := mul_le_mul_of_nonneg_right hx0 hp
  nlinarith

/-- Unit-end foreground and background margins concern actual
activity. The separate score correction is paid in PrimitivePool. -/
theorem actual_foreground_unit (P : PhysicalGlobalData N n T Λ)
    (i : Fin N) {size : ℝ} (hsize : 4 ≤ size) (hν : 20 ≤ P.data.activity.ν)
    (hnoise : ∀ s∈Icc (0:ℝ) 1,
      |mindActivity (P.driver s.toNNReal) i| ≤ activityNoiseRoom size)
    (htarget : ∀ s∈Icc (0:ℝ) 1,(41/100:ℝ) ≤ P.target i s) :
    (81/200:ℝ)<P.x 1 i := by
  have h := (actual_unit_activity_bracket P i hnoise htarget
    (fun s _ ↦ (P.target_bounds i s).2.le)).1
  have hm := room_bounds hsize
  have hx0 : 0 ≤ P.x 0 i := (P.realPath 0).property.1 i
  apply foreground_unit_lower hm.2 hx0 hν
  dsimp only [activityNoiseRoom] at h
  convert h using 1; ring

theorem actual_background_unit (P : PhysicalGlobalData N n T Λ)
    (i : Fin N) {size : ℝ} (hsize : 4 ≤ size) (hν : 20 ≤ P.data.activity.ν)
    (hx0 : P.x 0 i ≤ 11/10)
    (hnoise : ∀ s∈Icc (0:ℝ) 1,
      |mindActivity (P.driver s.toNNReal) i| ≤ activityNoiseRoom size)
    (htarget : ∀ s∈Icc (0:ℝ) 1,P.target i s ≤ 12/100) :
    P.x 1 i<129/1000 := by
  have h := (actual_unit_activity_bracket P i hnoise
    (fun s _ ↦ (P.target_bounds i s).1) htarget).2
  have hm := room_bounds hsize
  apply background_unit_upper hm.2 hx0 hν
  dsimp only [activityNoiseRoom] at h
  convert h using 1; ring

/-- The joint stop's activity faces have strict clearance throughout
the whole unit block, including its entering endpoint. The target
premises still range over the complete native pulse/input history. -/
theorem actual_activity_block_clearance (P : PhysicalGlobalData N n T Λ)
    (i : Fin N) {size : ℝ} (hsize : 4 ≤ size)
    (hxlo : 3*activityRoom size/2 ≤ P.x 0 i) (hxhi : P.x 0 i ≤ 11/10)
    (hnoise : ∀ s∈Icc (0:ℝ) 1,
      |mindActivity (P.driver s.toNNReal) i| ≤ activityNoiseRoom size)
    (htarget : ∀ s∈Icc (0:ℝ) 1,2*activityRoom size ≤ P.target i s)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    activityRoom size<P.x t i ∧ P.x t i<2 := by
  have hm := room_bounds hsize
  have hν := P.data.activity.ν_pos
  have he0 := (Real.exp_pos (-P.data.activity.ν*t)).le
  have he1 : Real.exp (-P.data.activity.ν*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hlo := expConv_mono hν ht.1 hxlo intervalIntegrable_const
    (P.target_integrable i ht.1) (fun s hs ↦ htarget s ⟨hs.1,hs.2.trans ht.2⟩)
  rw [expConv_const _ _ _ _ hν] at hlo
  change _ ≤ P.targetConv i t at hlo
  have hnear := abs_le.mp (P.activity_near_targetConv i hnoise t ht)
  change -(2*activityNoiseRoom size) ≤ P.x t i-P.targetConv i t ∧
    P.x t i-P.targetConv i t ≤ 2*activityNoiseRoom size at hnear
  have hupper := P.targetConv_le i ht.1
  have hg := P.data.activity.g_pos.le
  have hmax : max (P.x 0 i) (1-P.data.activity.g) ≤ 11/10 :=
    max_le hxhi (by linarith)
  have hu : P.targetConv i t ≤ 11/10 := hupper.trans hmax
  dsimp only [activityNoiseRoom] at hnear
  constructor
  · nlinarith [mul_nonneg hm.1.le (sub_nonneg.mpr he1)]
  · linarith [hnear.2]

/-- Re-entry restores the next block's entering activity envelope.
It follows from the continuing path and cumulative innovation, with
the actual target bound and initial state paid exactly once. -/
theorem actual_activity_unit_reentry (P : PhysicalGlobalData N n T Λ)
    (i : Fin N) {size : ℝ} (hsize : 4 ≤ size) (hν : 20 ≤ P.data.activity.ν)
    (hxlo : 3*activityRoom size/2 ≤ P.x 0 i) (hxhi : P.x 0 i ≤ 11/10)
    (hnoise : ∀ s∈Icc (0:ℝ) 1,
      |mindActivity (P.driver s.toNNReal) i| ≤ activityNoiseRoom size)
    (htarget : ∀ s∈Icc (0:ℝ) 1,2*activityRoom size ≤ P.target i s) :
    3*activityRoom size/2 ≤ P.x 1 i ∧ P.x 1 i ≤ 11/10 := by
  have hm := room_bounds hsize
  have hhi : ∀ s∈Icc (0:ℝ) 1,P.target i s ≤ 1 := by
    intro s _
    have h := (P.target_bounds i s).2
    have hg := P.data.activity.g_pos
    linarith
  have hb := actual_unit_activity_bracket P i hnoise htarget hhi
  dsimp only [activityNoiseRoom] at hb
  constructor
  · apply activity_unit_reentry_lower hm.1 hxlo hν
    convert hb.1 using 1; ring
  · apply activity_unit_reentry_upper hm.2 hxhi hν
    convert hb.2 using 1; ring

end
end MindFormal.Logic.L82.Paper
