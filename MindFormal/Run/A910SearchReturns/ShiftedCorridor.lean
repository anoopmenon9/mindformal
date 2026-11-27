import MindFormal.Run.ScoreCorridor
set_option linter.style.header false
set_option linter.style.longLine false

/-! The activity corridor for a driver that follows a drive. If content i's
innovation stays within ϖ of ν∫₀ˢ k for a nonnegative integrable k on
[0,t1], its activity stays within 2ϖ of the convolution of its own actual
target plus k: the floor's push is flat above that convolution and only helps
below it, exactly as for the centered corridor. -/

namespace MindFormal.A910SearchReturns
noncomputable section
open Set MeasureTheory Filter Topology
open scoped NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem activity_near_shifted (G : PhysicalGlobalData N n T Λ) (i : Fin N) {t1 ϖ : ℝ}
    (k : ℝ → ℝ) (hk0 : ∀ s, 0 ≤ k s) (hki : ∀ c, 0 ≤ c → IntervalIntegrable k volume 0 c)
    (hξ : ∀ s ∈ Icc 0 t1, |G.driver s.toNNReal (.inr (.inl i)) -
      G.data.activity.ν * ∫ u in (0 : ℝ)..s, k u| ≤ ϖ) :
    ∀ t ∈ Icc 0 t1, |mindActivity (G.state t) i -
      expConv G.data.activity.ν (mindActivity (G.state 0) i)
        (fun s ↦ G.target i s + k s) t| ≤ 2 * ϖ := by
  set ν := G.data.activity.ν with hνdef
  have hν : 0 < ν := G.data.activity.ν_pos
  set x : ℝ → ℝ := fun s ↦ mindActivity (G.state s) i with hx
  set m : ℝ → ℝ := expConv ν (mindActivity (G.state 0) i) (fun s ↦ G.target i s + k s) with hm
  set ξ : ℝ → ℝ := fun s ↦ G.driver s.toNNReal (.inr (.inl i)) with hξdef
  set M : ℝ → ℝ := fun s ↦ ξ s - ν * ∫ u in (0 : ℝ)..s, k u with hMdef
  have hxc : Continuous x := (continuous_apply _).comp G.state.continuous
  have hxnn (s : ℝ) : 0 ≤ x s := (G.realPath s).property.1 i
  have hrefl := physicalGlobal_reflection_field G i
  intro t ht
  have hTint := G.target_integrable i ht.1
  have hTk : IntervalIntegrable (fun s ↦ G.target i s + k s) volume 0 t := hTint.add (hki t ht.1)
  obtain ⟨hmac, hmeq0⟩ := expConv_integral (ν := ν) (x₀ := mindActivity (G.state 0) i) ht.1 hTk
  have hmeq : ∀ a t', 0 ≤ a → a ≤ t' → t' ≤ t →
      m t' - m a = ∫ w in a..t', ν * ((G.target i w + k w) - m w) := hmeq0
  have hmc : ContinuousOn m (Icc 0 t) := by
    have := hmac.continuousOn
    rwa [uIcc_of_le ht.1] at this
  have hm0 : m 0 = x 0 := expConv_zero _ _ _
  have hmnn (s : ℝ) (hs : 0 ≤ s) : 0 ≤ m s := by
    simp only [hm, expConv]
    apply mul_nonneg (Real.exp_pos _).le
    have h1 : 0 ≤ ∫ w in (0:ℝ)..s, Real.exp (ν * w) * (G.target i w + k w) :=
      intervalIntegral.integral_nonneg hs fun w _ ↦
        mul_nonneg (Real.exp_pos _).le (add_nonneg (G.target_bounds i w).1 (hk0 w))
    have := hxnn 0
    positivity
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) : uIcc a b ⊆ uIcc 0 t := by
    rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc ha hb
  have hxint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun s ↦ ν * (G.target i s - x s)) volume a b :=
    physicalGlobal_drift_coordinate_integrable G (.inr (.inl i)) ha hab
  have hkab (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable k volume a b := (hki t ht.1).mono_set (hsub ha hab hb)
  have hmint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable (fun s ↦ ν * (G.target i s - m s)) volume a b := by
    refine ((hTint.mono_set (hsub ha hab hb)).sub ?_).const_mul ν
    exact (hmc.mono (by rw [← uIcc_of_le ht.1]; exact hsub ha hab hb)).intervalIntegrable
  have hD (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
      IntervalIntegrable (fun s ↦ -ν * (x s - m s)) volume a b := by
    refine ((hxc.continuousOn.sub (hmc.mono ?_)).const_mul (-ν)).intervalIntegrable_of_Icc hab
    exact Icc_subset_Icc ha hb
  -- the shifted target's integral splits into the target's and the drive's
  have hmsplit (a : ℝ) (ha : a ∈ Icc 0 t) :
      (∫ w in a..t, ν * ((G.target i w + k w) - m w)) =
        (∫ w in a..t, ν * (G.target i w - m w)) + ν * ∫ w in a..t, k w := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hmint a t ha.1 ha.2 le_rfl) ((hkab a t ha.1 ha.2 le_rfl).const_mul ν)]
    congr 1; funext w; ring
  have hMinc (a : ℝ) (ha : a ∈ Icc 0 t) :
      M t - M a = (ξ t - ξ a) - ν * ∫ w in a..t, k w := by
    have hs := intervalIntegral.integral_add_adjacent_intervals (hkab 0 a le_rfl ha.1 ha.2)
      (hkab a t ha.1 ha.2 le_rfl)
    simp only [hMdef]
    rw [← hs]; ring
  have hpush_flat (a : ℝ) (ha : a ∈ Icc 0 t) (hpos : ∀ s ∈ Ioc a t, 0 < x s) :
      G.realPush a i = G.realPush t i := by
    rcases eq_or_lt_of_le ha.2 with he | hlt
    · rw [he]
    · have hflat (u : ℝ) (hu : u ∈ Ioc a t) : G.realPush u i = G.realPush t i :=
        hrefl.2.2.2 u t (ha.1.trans hu.1.le) hu.2
          (fun v hv ↦ hpos v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2⟩)
      have hcont : ContinuousWithinAt (fun u ↦ G.realPush u i) (Ioi a) a :=
        ((continuous_apply i).comp G.realPush.continuous).continuousWithinAt
      have hlim : Filter.Tendsto (fun u ↦ G.realPush u i) (nhdsWithin a (Ioi a))
          (nhds (G.realPush t i)) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
        exact (hflat u ⟨hu.1, hu.2.le⟩).symm
      exact tendsto_nhds_unique hcont hlim
  have hMb : ∀ s ∈ Icc 0 t, |M s| ≤ ϖ := fun s hs ↦ hξ s ⟨hs.1, hs.2.trans ht.2⟩
  have hupper : x t - m t ≤ 2 * ϖ := by
    have hw := barrier_upper_le ht.1 (fun s ↦ x s - m s) (fun s ↦ -ν * (x s - m s)) (fun _ ↦ 0) M
      (hxc.continuousOn.sub hmc) (hD 0 t le_rfl ht.1 le_rfl) intervalIntegrable_const
      (fun _ _ ↦ le_rfl) hMb
      (fun a ha hpos ↦ by
        have hxpos (s : ℝ) (hs : s ∈ Ioc a t) : 0 < x s := by
          have := hpos s hs
          have := hmnn s (ha.1.trans hs.1.le)
          linarith
        have hinc := G.activity_increment i ha.1 ha.2
        have hpa := hpush_flat a ha hxpos
        have hma := hmeq a t ha.1 ha.2 le_rfl
        rw [hmsplit a ha] at hma
        have hs1 := intervalIntegral.integral_sub (hxint a t ha.1 ha.2) (hmint a t ha.1 ha.2 le_rfl)
        have hcomb : (∫ s in a..t, -ν * (x s - m s)) =
            (∫ s in a..t, ν * (G.target i s - x s)) - ∫ s in a..t, ν * (G.target i s - m s) := by
          rw [← hs1]; congr 1; funext s; ring
        have hMi := hMinc a ha
        change x t - x a = _ at hinc
        rw [hpa] at hinc
        rw [hcomb]
        change (x t - m t) - (x a - m a) ≤ _ + (M t - M a)
        linarith)
      (fun s _ hpos ↦ by nlinarith) (by simp [hm0])
    simpa using hw
  have hlower : m t - x t ≤ 2 * ϖ := by
    have hw := barrier_upper_le ht.1 (fun s ↦ m s - x s) (fun s ↦ -ν * (m s - x s)) (fun _ ↦ 0)
      (fun s ↦ -M s) (hmc.sub hxc.continuousOn)
      (by
        have := hD 0 t le_rfl ht.1 le_rfl
        have h2 := this.neg
        refine h2.congr ?_
        intro s _
        simp only [Pi.neg_apply]
        ring)
      intervalIntegrable_const (fun _ _ ↦ le_rfl)
      (fun s hs ↦ by rw [abs_neg]; exact hMb s hs)
      (fun a ha _ ↦ by
        have hinc := G.activity_increment i ha.1 ha.2
        have hma := hmeq a t ha.1 ha.2 le_rfl
        rw [hmsplit a ha] at hma
        have hpush : G.realPush a i ≤ G.realPush t i :=
          hrefl.2.2.1 (mem_Ici.mpr ha.1) (mem_Ici.mpr (ha.1.trans ha.2)) ha.2
        have hs1 := intervalIntegral.integral_sub (hmint a t ha.1 ha.2 le_rfl) (hxint a t ha.1 ha.2)
        have hcomb : (∫ s in a..t, -ν * (m s - x s)) =
            (∫ s in a..t, ν * (G.target i s - m s)) - ∫ s in a..t, ν * (G.target i s - x s) := by
          rw [← hs1]; congr 1; funext s; ring
        have hMi := hMinc a ha
        change x t - x a = _ at hinc
        rw [hcomb]
        change (m t - x t) - (m a - x a) ≤ _ + (-M t - -M a)
        linarith)
      (fun s _ hpos ↦ by nlinarith) (by simp [hm0])
    simpa using hw
  rw [abs_le]
  constructor <;> linarith

end
end MindFormal.A910SearchReturns
