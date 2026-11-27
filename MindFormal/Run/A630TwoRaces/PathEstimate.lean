import MindFormal.Run.A630TwoRaces.Comparison
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A630TwoRaces
noncomputable section
open Set MeasureTheory CountableContinuationRepair

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The signed-pulse path estimate. The final finite-run adapter supplies
the primitive coefficient bound and derives this theorem's local discrepancy;
the physical lower push remains in the installed two-excursion estimate. -/
theorem signed_path_estimate (G : SharpPath N n T Λ)
    {H b Q W P : ℝ} (hH : 0 ≤ H) (hb : 0 ≤ b) (hQ : 0 ≤ Q)
    (hW : 0 ≤ W) (hP : 0 ≤ P)
    (base target : Fin N → ℝ → ℝ) (bar : C(ℝ, Fin N → ℝ))
    (hbase : ∀ i, IntervalIntegrable (base i) volume 0 H)
    (htarget : ∀ i, IntervalIntegrable (target i) volume 0 H)
    (hbar : ∀ t ∈ Icc 0 H, ∀ i,
      bar t i = expConv G.data.activity.ν (mindActivity (G.state 0) i) (target i) t)
    (hnoise : ∀ s ∈ Icc 0 H, ∀ i, |G.driver s.toNNReal (.inr (.inl i))| ≤ b)
    (hpulse : ∀ t ∈ Icc 0 H, ∀ i, |directPulse G base i t| ≤ P)
    (hmove : ∀ t ∈ Icc 0 H, ∀ i,
      |base i t - target i t| ≤ Q + W * ‖mindActivity (G.state t) - bar t‖) :
    ∀ t ∈ Icc 0 H, ∀ i,
      |mindActivity (G.state t) i - bar t i - directPulse G base i t| ≤
        (2 * b + Q + W * (1 - Real.exp (-G.data.activity.ν * H)) * P) *
          Real.exp (G.data.activity.ν * W * H) := by
  let ν := G.data.activity.ν
  have hν : 0 < ν := G.data.activity.ν_pos
  have hpc (i : Fin N) : ContinuousOn (directPulse G base i) (Icc 0 H) := by
    have hh := (expConv_integral (ν := ν) (x₀ := 0) hH
      ((G.target_integrable i hH).sub (hbase i))).1.continuousOn
    rwa [uIcc_of_le hH] at hh
  let p : C(HorizonTime H, Fin N → ℝ) :=
    ⟨fun t i ↦ directPulse G base i t, continuous_pi fun i ↦ (hpc i).domRestrict⟩
  let pr := p.IccExtend hH
  let x : C(ℝ, Fin N → ℝ) := ⟨fun t ↦ mindActivity (G.state t),
    continuous_pi fun i ↦ (continuous_apply _).comp G.state.continuous⟩
  let e := x - bar - pr
  have hpr (t : ℝ) (ht : t ∈ Icc 0 H) :
      pr t = fun i ↦ directPulse G base i t := Set.IccExtend_val hH p ⟨t, ht⟩
  have hei (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) :
      e t i = mindActivity (G.state t) i - bar t i - directPulse G base i t := by
    change (x t - bar t - pr t) i = _
    rw [hpr t ht]
    rfl
  have hpn (t : ℝ) (ht : t ∈ Icc 0 H) : ‖pr t‖ ≤ P := by
    refine (pi_norm_le_iff_of_nonneg hP).mpr fun i ↦ ?_
    rw [hpr t ht, Real.norm_eq_abs]
    exact hpulse t ht i
  have hgap (t : ℝ) (ht : t ∈ Icc 0 H) :
      ‖mindActivity (G.state t) - bar t‖ ≤ ‖e t‖ + P := by
    have hh : x t - bar t = e t + pr t := by
      change x t - bar t = x t - bar t - pr t + pr t
      abel
    change ‖x t - bar t‖ ≤ _
    rw [hh]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hpn t ht))
  have hi (i) : IntervalIntegrable (fun t ↦ base i t - target i t) volume 0 H :=
    (hbase i).sub (htarget i)
  have hf (t) (ht : t ∈ Icc 0 H) (i) :
      |base i t - target i t| ≤ Q + W * P + W * ‖e t‖ := by
    have hh := (hmove t ht i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgap t ht) hW))
    linarith
  have he (t) (ht : t ∈ Icc 0 H) (i) :
      |e t i| ≤ 2 * b + ν * ∫ s in (0 : ℝ)..t,
        Real.exp (-ν * (t - s)) * |base i s - target i s| := by
    have hsub : uIcc 0 t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl ht.2
    have hb0 := (hbase i).mono_set hsub
    have ht0 := (htarget i).mono_set hsub
    have hsplit := expConv_split (ν := ν) (x := mindActivity (G.state 0) i)
      hb0 ((G.target_integrable i ht.1).sub hb0)
    have hident : base i + (fun s ↦ G.target i s - base i s) = G.target i := by
      ext s
      simp
    rw [hident] at hsplit
    have hc := expConv_sub_le hν ht.1 hb0 ht0
      (show |mindActivity (G.state 0) i - mindActivity (G.state 0) i| ≤ 0 by simp)
    simp only [zero_add] at hc
    rw [← hbar t ht i] at hc
    have hn := G.activity_near_targetConv i
      (fun s hs ↦ hnoise s ⟨hs.1, hs.2.trans ht.2⟩ i) t ⟨ht.1, le_rfl⟩
    change |mindActivity (G.state t) i -
      expConv ν (mindActivity (G.state 0) i) (G.target i) t| ≤ 2 * b at hn
    have hh := abs_add_le
      (mindActivity (G.state t) i - expConv ν (mindActivity (G.state 0) i) (G.target i) t)
      (expConv ν (mindActivity (G.state 0) i) (base i) t - bar t i)
    rw [hei t ht i]
    change |mindActivity (G.state t) i - bar t i -
      expConv ν 0 (G.target i - base i) t| ≤ _
    have hid : mindActivity (G.state t) i - bar t i -
        expConv ν 0 (G.target i - base i) t =
      (mindActivity (G.state t) i - expConv ν (mindActivity (G.state 0) i) (G.target i) t) +
        (expConv ν (mindActivity (G.state 0) i) (base i) t - bar t i) := by
      change mindActivity (G.state t) i - bar t i -
          expConv ν 0 (fun s ↦ G.target i s - base i s) t = _
      rw [hsplit]
      ring
    rw [hid]
    linarith
  have hout := signed_convolution_bound hH hν hb hQ hW hP e
    (fun i t ↦ base i t - target i t) hi hf he
  intro t ht i
  rw [← hei t ht i]
  have hc : |e t i| ≤ ‖e t‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (e t) i
  exact hc.trans (hout t ht)

end
end MindFormal.A630TwoRaces
