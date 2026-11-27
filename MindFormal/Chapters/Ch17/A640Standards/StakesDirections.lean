import MindFormal.Chapters.Ch17.A640Standards.CouplingScope

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Standards
noncomputable section
open Set Filter Topology
open scoped BigOperators NNReal ENNReal

/-- A matched gain change amplifies the signed sum of both II writers.
The instantaneous residual, complete row, trace, value bank and mode are
the actual ones; this does not freeze them during a primary-stakes change. -/
@[clause "19.63" 5]
theorem result_full_gain_19_63_5_L641 {C T Λ : Type*} [Fintype C] [Fintype Λ] {n : ℕ}
    (d : MindDriftData C n T Λ) (u q : C → ℝ) (s : MindState C n T Λ)
    (i j : C) (changeGain : ℝ) :
    assembledDrift {d with gain := fun z ↦ d.gain z+changeGain} u q s (.inl (i,j))-
      assembledDrift d u q s (.inl (i,j)) = changeGain *
      ((1-d.β)*d.presence (mindTrace s j)*
        (d.drive (u i) (q i) (mindValue s i)-∑ k,mindRelation s i k*mindActivity s k)+
      d.β*mindActivity s i*(d.presence (mindTrace s j)-mindRelation s i j)) := by
  simp only [assembledDrift,assembledResidual,assembledPresenceRate,Sum.elim_inl]
  ring

/-- SM3's matched native target direction: the own transformed support,
the entire remaining pool and offset have the stated derivatives at t.
With nonzero pool and strictly active unclipped target, the clipped target
has derivative (other dz-z dr)/(z+other)^2-dg, with every signed term retained. -/
@[clause "19.63" 5]
theorem result_native_target_direction_19_63_5_L641
    {z other g : ℝ → ℝ} {dz dr dg t : ℝ}
    (hz : HasDerivAt z dz t) (hr : HasDerivAt other dr t) (hg : HasDerivAt g dg t)
    (positivePool : z t + other t ≠ 0) (interior : 0 < z t / (z t + other t) - g t) :
    HasDerivAt (fun s ↦ max (z s/(z s+other s)-g s) 0)
      ((other t*dz-z t*dr)/(z t+other t)^2-dg) t :=
  HeldPool.clipped_target_derivative hz hr hg positivePool interior

/-- SM3's stated affine stakes margin: a positive initial margin and
negative slope give the first outward loss of its weak nonnegativity test
at the positive root -initial/slope, including passage at the root itself. -/
@[clause "19.63" 5]
theorem result_stakes_roots_19_63_5_L641 {initial slope : ℝ}
    (hi : 0 < initial) (hs : slope < 0) :
    FirstExit.outward (fun z ↦ 0 ≤ initial+slope*(z : ℝ))=
      (↑(NNReal.mk (-initial/slope)
        (div_pos_of_neg_of_neg (neg_neg_of_pos hi) hs).le) : ℝ≥0∞) :=
  StakesRamp.outward_root hi hs

/-- The exact probability ramp formula gives a whole time interval,
not just a hit at the proposed boundary. -/
@[clause "19.63" 5]
theorem result_ramp_interval_19_63_5_L641 {ν ε u t : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hsmall : ν * ε < |u|) (ht : 0 ≤ t) :
    (|-u/ν*(1-Real.exp (-ν*t))| ≤ ε ↔
      t ≤ -Real.log (1-ν*ε/|u|)/ν) := by
  have hu : 0 < |u| := lt_trans (mul_pos hν hε) hsmall
  have hr : 0 < 1-ν*ε/|u| := sub_pos.mpr ((div_lt_one hu).mpr hsmall)
  have hE : 0 ≤ 1-Real.exp (-ν*t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [abs_mul,abs_div,abs_neg,abs_of_pos hν,abs_of_nonneg hE]
  have ha : |u|/ν*(1-Real.exp (-ν*t)) ≤ ε ↔
      1-ν*ε/|u| ≤ Real.exp (-ν*t) := by
    have hid : (|u|/ν*(1-Real.exp (-ν*t)))*ν=
        |u| * (1-Real.exp (-ν*t)) := by field_simp
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_right h hν.le
      have hd : 1-Real.exp (-ν*t) ≤ ν*ε/|u| :=
        (le_div_iff₀ hu).mpr (by nlinarith)
      linarith
    · intro h
      have h' := (le_div_iff₀ hu).mp (show 1-Real.exp (-ν*t) ≤ ν*ε/|u| by linarith)
      nlinarith
  rw [ha,← Real.log_le_iff_le_exp hr,le_div_iff₀ hν]
  constructor <;> intro h <;> nlinarith

/-- SM3's world ramp with positive rate and tolerance and |u| greater
than rate times tolerance: the whole lag-tolerance test has first outward
exit -log(1-rate tolerance/|u|)/rate. The interval calculation, including
the weak boundary endpoint, supplies both sides of this exit equality. -/
@[clause "19.63" 5]
theorem result_ramp_outward_19_63_5_L641 {ν ε u : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hsmall : ν * ε < |u|) :
    FirstExit.outward (fun t ↦ |-u/ν*(1-Real.exp (-ν*(t : ℝ)))| ≤ ε)=
      (↑(NNReal.mk (-Real.log (1-ν*ε/|u|)/ν)
        (StakesRamp.ramp_boundary hν hε hsmall).1.le) : ℝ≥0∞) := by
  apply FirstExit.cutoff
  intro t _
  exact result_ramp_interval_19_63_5_L641 hν hε hsmall t.property

/-- The stated local zero-curve hold yields the full implicit root
sensitivity, while the nonzero derivative hypothesis stays explicit. -/
@[clause "19.63" 2]
theorem result_root_sensitivity_19_63_2_L641 (G : ℝ × ℝ → ℝ) (root : ℝ → ℝ)
    {d a b v : ℝ} (ha : a ≠ 0) (hr : HasDerivAt root v d)
    (hG : HasFDerivAt G
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b) (root d, d))
    (zero : ∀ᶠ z in 𝓝 d, G (root z, z) = 0) : v= -b/a :=
  FirstExit.simple_root_derivative G root ha hr hG zero

end
end MindFormal.A640Standards
