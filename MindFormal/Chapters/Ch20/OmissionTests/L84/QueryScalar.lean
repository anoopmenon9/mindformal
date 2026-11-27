import MindFormal.Chapters.Ch20.OmissionTests.L84.QueryWindow

set_option linter.style.header false

/-! Scalar barriers used only in this six - content common query. The
primitive integral equation, original innovation and minimal floor push
are retained; target inequalities are explicit remaining obligations. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

theorem query_push_flat (G : PhysicalGlobalData 6 1 Unit Unit) (i : Fin 6)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (hp : ∀ u ∈ Ioc a t, 0 < G.x u i) : G.realPush a i = G.realPush t i := by
  rcases eq_or_lt_of_le hat with he | hlt
  · rw [he]
  · have hrefl := physicalGlobal_reflection_field G i
    have hflat (u : ℝ) (hu : u ∈ Ioc a t) : G.realPush u i = G.realPush t i :=
      hrefl.2.2.2 u t (ha.trans hu.1.le) hu.2
        (fun v hv ↦ hp v ⟨lt_of_lt_of_le hu.1 hv.1,hv.2⟩)
    have hc : ContinuousWithinAt (fun u ↦ G.realPush u i) (Ioi a) a :=
      ((continuous_apply i).comp G.realPush.continuous).continuousWithinAt
    have hl : Filter.Tendsto (fun u ↦ G.realPush u i) (nhdsWithin a (Ioi a))
        (nhds (G.realPush t i)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
      exact (hflat u ⟨hu.1,hu.2.le⟩).symm
    exact tendsto_nhds_unique hc hl

theorem query_activity_cap (G : PhysicalGlobalData 6 1 Unit Unit) (i : Fin 6)
    {t c b : ℝ} (ht : 4 ≤ t) (hc : 0 ≤ c) (hstart : G.x 4 i ≤ c)
    (hnoise : ∀ u ∈ Icc (4 : ℝ) t, |G.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ u ∈ Icc (4 : ℝ) t, c ≤ G.x u i → G.target i u ≤ c) :
    G.x t i ≤ c + 2 * b := by
  let ν := G.data.activity.ν
  let D := fun u ↦ ν * (G.target i u - G.x u i)
  have hD : IntervalIntegrable D volume 4 t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) (by norm_num) ht
  have hbnd := barrier_upper_le ht (fun u ↦ G.x u i - c) D (fun _ ↦ 0)
    (fun u ↦ G.driver u.toNNReal (.inr (.inl i)))
    (by unfold PhysicalGlobalData.x mindActivity; fun_prop)
    hD intervalIntegrable_const (fun _ _ ↦ le_rfl) hnoise
    (fun a ha hpos ↦ by
      have hp := query_push_flat G i (by linarith [ha.1]) ha.2 (by
        intro u hu
        have hh := hpos u hu
        linarith)
      have hi := G.activity_increment i (by linarith [ha.1]) ha.2
      rw [hp] at hi
      change G.x t i - G.x a i = _ at hi
      dsimp only [D,ν]
      simp only [PhysicalGlobalData.x] at *
      linarith)
    (fun u hu hp ↦ by
      have hh := htarget u hu (by linarith)
      dsimp only [D,ν]
      exact mul_nonpos_of_nonneg_of_nonpos G.data.activity.ν_pos.le (by linarith))
    (by linarith)
  have hh : G.x t i - c ≤ 2 * b := by simpa using hbnd
  linarith

theorem query_activity_difference (G : PhysicalGlobalData 6 1 Unit Unit) (i j : Fin 6)
    {t c b : ℝ} (ht : 4 ≤ t) (hc : 0 ≤ c) (hstart : G.x 4 i - G.x 4 j ≤ c)
    (hnoise : ∀ u ∈ Icc (4 : ℝ) t, ∀ k : Fin 6,
      |G.driver u.toNNReal (.inr (.inl k))| ≤ b)
    (htarget : ∀ u ∈ Icc (4 : ℝ) t, G.target i u - G.target j u ≤ c) :
    G.x t i - G.x t j ≤ c + 4 * b := by
  let ν := G.data.activity.ν
  let f := fun u ↦ ν * (G.target i u - G.x u i)
  let g := fun u ↦ ν * (G.target j u - G.x u j)
  have hf : IntervalIntegrable f volume 4 t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) (by norm_num) ht
  have hg : IntervalIntegrable g volume 4 t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inl j)) (by norm_num) ht
  have hbnd := barrier_upper_le (b := 2 * b) ht (fun u ↦ G.x u i - G.x u j - c)
    (fun u ↦ f u - g u) (fun _ ↦ 0)
    (fun u ↦ G.driver u.toNNReal (.inr (.inl i)) - G.driver u.toNNReal (.inr (.inl j)))
    (by unfold PhysicalGlobalData.x mindActivity; fun_prop)
    (hf.sub hg) intervalIntegrable_const (fun _ _ ↦ le_rfl)
    (fun u hu ↦ by
      have hn := abs_sub (G.driver u.toNNReal (.inr (.inl i)))
        (G.driver u.toNNReal (.inr (.inl j)))
      linarith [hnoise u hu i,hnoise u hu j])
    (fun a ha hpos ↦ by
      have hp := query_push_flat G i (by linarith [ha.1]) ha.2 (by
        intro u hu
        have hh := hpos u hu
        have hn := (G.realPath u).property.1 j
        change 0 ≤ G.x u j at hn
        linarith)
      have hk := (physicalGlobal_reflection_field G j).2.2.1
        (mem_Ici.mpr (by linarith [ha.1]))
        (mem_Ici.mpr (by linarith [ha.1,ha.2])) ha.2
      have hi := G.activity_increment i (by linarith [ha.1]) ha.2
      have hj := G.activity_increment j (by linarith [ha.1]) ha.2
      rw [hp] at hi
      have hs : (∫ u in a..t, f u - g u) =
          (∫ u in a..t, f u) - (∫ u in a..t, g u) := intervalIntegral.integral_sub
        (physicalGlobal_drift_coordinate_integrable G (.inr (.inl i))
          (by linarith [ha.1]) ha.2)
        (physicalGlobal_drift_coordinate_integrable G (.inr (.inl j))
          (by linarith [ha.1]) ha.2)
      rw [hs]
      change G.x t i - G.x a i = _ at hi
      change G.x t j - G.x a j = _ at hj
      dsimp only [f,g,ν] at *
      simp only [PhysicalGlobalData.x] at *
      linarith)
    (fun u hu hp ↦ by
      have hh := htarget u hu
      dsimp only [f,g,ν]
      nlinarith [G.data.activity.ν_pos]) (by linarith)
  have hh : G.x t i - G.x t j - c ≤ 2 * (2 * b) := by
    simpa only [intervalIntegral.integral_zero,zero_add] using hbnd
  linarith

theorem query_activity_floor (G : PhysicalGlobalData 6 1 Unit Unit) (i : Fin 6)
    {t c b : ℝ} (ht : 4 ≤ t) (hc : 0 ≤ c)
    (hnoise : ∀ u ∈ Icc (4 : ℝ) t, |G.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (htarget : ∀ u ∈ Icc (4 : ℝ) t, G.x u i ≤ c → c ≤ G.target i u) :
    referenceActivity G.data.activity.ν c 0 (t - 4) - 2 * b ≤ G.x t i := by
  let ν := G.data.activity.ν
  let m := fun u ↦ referenceActivity ν c 0 (u - 4)
  have hm : Continuous m := by dsimp [m,referenceActivity]; fun_prop
  have hmd (u : ℝ) : HasDerivAt m (ν * (c - m u)) u := by
    have hh := (referenceActivity_solves ν c 0 (u - 4)).comp u
      ((hasDerivAt_id u).sub_const 4)
    simpa [m,Function.comp_def] using hh
  have hmi (a : ℝ) : (∫ u in a..t, ν * (c - m u)) = m t - m a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hmd u)
      ((continuous_const.mul (continuous_const.sub hm)).intervalIntegrable _ _)
  have hmb (u : ℝ) : m u ≤ c := by
    dsimp only [m,referenceActivity]
    nlinarith [Real.exp_pos (-ν * (u - 4))]
  let f := fun u ↦ ν * (G.target i u - G.x u i)
  let g := fun u ↦ ν * (c - m u)
  have hf : IntervalIntegrable f volume 4 t :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) (by norm_num) ht
  have hg : IntervalIntegrable g volume 4 t :=
    (continuous_const.mul (continuous_const.sub hm)).intervalIntegrable _ _
  have hbnd := barrier_upper_le ht (fun u ↦ m u - G.x u i)
    (fun u ↦ g u - f u) (fun _ ↦ 0)
    (fun u ↦ -G.driver u.toNNReal (.inr (.inl i)))
    (hm.continuousOn.sub (by unfold PhysicalGlobalData.x mindActivity; fun_prop))
    (hg.sub hf) intervalIntegrable_const (fun _ _ ↦ le_rfl)
    (fun u hu ↦ by rw [abs_neg]; exact hnoise u hu)
    (fun a ha _ ↦ by
      have hk := (physicalGlobal_reflection_field G i).2.2.1
        (mem_Ici.mpr (by linarith [ha.1]))
        (mem_Ici.mpr (by linarith [ha.1,ha.2])) ha.2
      have hi := G.activity_increment i (by linarith [ha.1]) ha.2
      have hs : (∫ u in a..t, g u - f u) =
          (∫ u in a..t, g u) - (∫ u in a..t, f u) := intervalIntegral.integral_sub
        ((show Continuous g from continuous_const.mul
          (continuous_const.sub hm)).intervalIntegrable a t)
        (physicalGlobal_drift_coordinate_integrable G (.inr (.inl i))
          (by linarith [ha.1]) ha.2)
      rw [hs]
      dsimp only [g]
      rw [hmi]
      change G.x t i - G.x a i = _ at hi
      dsimp only [f,ν] at *
      simp only [PhysicalGlobalData.x] at *
      linarith)
    (fun u hu hp ↦ by
      have hmc := hmb u
      have hh := htarget u hu (by linarith)
      dsimp only [g,f,ν]
      nlinarith [G.data.activity.ν_pos]) (by
        have hn := (G.realPath 4).property.1 i
        change 0 ≤ G.x 4 i at hn
        simpa [m,referenceActivity] using neg_nonpos.mpr hn)
  change m t - 2 * b ≤ G.x t i
  have hh : m t - G.x t i ≤ 2 * b := by simpa using hbnd
  linarith

end
end MindFormal.OmissionTests.L84
