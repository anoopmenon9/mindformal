import MindFormal.Equations.CoefficientRegularity
set_option linter.style.header false

/-!
02.12: local regularity of the complete I--III/D4 coefficient map from its
primitive functions. Joint time measurability and uniform local state bounds
follow after substituting a bounded measurable fixed-history input. Constant
additive amplitudes are the stochastic application; native gluing is separate.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology BigOperators

/-- 02.12: input, attention mode and full physical-coordinate state. -/
abbrev MindArguments (C : Type*) (n : ℕ) (T Λ : Type*) :=
  (C → ℝ) × (C → ℝ) × MindState C n T Λ

/-- 02.12, constant-amplitude C1 assembly. For finite coordinate sets and
MindCoefficientRegularity (the primitive local Lipschitz conditions, drive/
delivery/response linear growth, bounded gain and beta signs), the complete
drift is locally Lipschitz jointly in input, mode and state. Only the local
regularity fields are needed here. The positive pool floor handles division;
all contributors, both writers and the declared D4 presence-rate expression
remain. This proves coefficient regularity, not a native or causal world. -/
theorem assembledDrift_localLipschitz {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : MindCoefficientRegularity d) :
    LocallyLipschitz (fun z : MindArguments C n T Λ ↦ assembledDrift d z.1 z.2.1 z.2.2) := by
  have hstate : LocallyLipschitz (fun z : MindArguments C n T Λ ↦ z.2.2) :=
    (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).locallyLipschitz
  have hu : LocallyLipschitz (fun z : MindArguments C n T Λ ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hq : LocallyLipschitz (fun z : MindArguments C n T Λ ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hs i : LocallyLipschitz (fun z : MindArguments C n T Λ ↦ z.2.2 i) :=
    (LipschitzWith.eval i).locallyLipschitz.comp hstate
  have hx i : LocallyLipschitz (fun z : MindArguments C n T Λ ↦ mindActivity z.2.2 i) :=
    hs (.inr (.inl i))
  have hr i : LocallyLipschitz (fun z : MindArguments C n T Λ ↦ mindTrace z.2.2 i) :=
    localLipschitz_pi (fun l ↦ hs (.inr (.inr (.inr (i,l)))))
  have hv i : LocallyLipschitz (fun z : MindArguments C n T Λ ↦ mindValue z.2.2 i) :=
    localLipschitz_pi (fun b ↦ localLipschitz_pi (fun a ↦ hs (.inr (.inr (.inl (i,b,a))))))
  have hv' i b a : LocallyLipschitz (fun z : MindArguments C n T Λ ↦ mindValue z.2.2 i b a) :=
    hs (.inr (.inr (.inl (i,b,a))))
  have hp i : LocallyLipschitz (fun z : MindArguments C n T Λ ↦ d.presence (mindTrace z.2.2 i)) :=
    hd.presence.comp (hr i)
  have he i : LocallyLipschitz (fun z : MindArguments C n T Λ ↦
      d.drive (z.1 i) (z.2.1 i) (mindValue z.2.2 i)) :=
    hd.drive.comp (((LipschitzWith.eval i).locallyLipschitz.comp hu).prodMk
      (((LipschitzWith.eval i).locallyLipschitz.comp hq).prodMk (hv i)))
  have hχ i : LocallyLipschitz
      (fun z : MindArguments C n T Λ ↦ assembledPresenceRate d z.2.2 i) := by
    apply localLipschitz_sum
    intro l
    exact localLipschitz_real_mul
      (localLipschitz_real_mul ((LipschitzWith.eval l).locallyLipschitz.comp
        (hd.derivative.comp (hr i))) (LocallyLipschitz.const (d.rate l)))
      ((hx i).sub ((LipschitzWith.eval l).locallyLipschitz.comp (hr i)))
  have hδ a b : LocallyLipschitz
      (fun z : MindArguments C n T Λ ↦ assembledResidual d z.1 z.2.2 a b) := by
    apply ((LipschitzWith.eval b).locallyLipschitz.comp (hd.reward.comp hu)).add
    apply localLipschitz_sum
    intro j
    have hdiv := localLipschitz_real_mul (hp j) (LocallyLipschitz.const (d.τ a)⁻¹)
    simpa only [div_eq_mul_inv] using
      localLipschitz_real_mul ((hχ j).sub hdiv) (hv' j b a)
  have hpred i : LocallyLipschitz (fun z : MindArguments C n T Λ ↦
      ∑ j, mindRelation z.2.2 i j * mindActivity z.2.2 j) :=
    localLipschitz_sum (fun j ↦ localLipschitz_real_mul (hs (.inl (i,j))) (hx j))
  have hJ i : LocallyLipschitz
      (fun z : MindArguments C n T Λ ↦ assembledInputs d z.1 z.2.1 z.2.2 i) :=
    hd.transform.comp (((he i).add (hd.residue.comp (hr i))).add (hpred i))
  have hpool : LocallyLipschitz (fun z : MindArguments C n T Λ ↦
      pool d.activity.σ (assembledInputs d z.1 z.2.1 z.2.2)) :=
    (LocallyLipschitz.const d.activity.σ).add (localLipschitz_sum hJ)
  have hinv := localLipschitz_real_inv hpool (fun z ↦
    (pool_pos _ _ d.activity.σ_pos (fun _ ↦ d.transform.nonneg _)).ne')
  have htarget i : LocallyLipschitz (fun z : MindArguments C n T Λ ↦
      normalizedTarget d.activity.σ d.activity.g (assembledInputs d z.1 z.2.1 z.2.2) i) := by
    simpa only [normalizedTarget, div_eq_mul_inv] using
      ((localLipschitz_real_mul (hJ i) hinv).sub (LocallyLipschitz.const d.activity.g)).max_const 0
  have hgain : LocallyLipschitz (fun z : MindArguments C n T Λ ↦
      d.gain (fun a b ↦ |assembledResidual d z.1 z.2.2 a b|)) := by
    apply hd.gain.comp
    apply localLipschitz_pi
    intro a
    apply localLipschitz_pi
    intro b
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      lipschitzWith_one_norm.locallyLipschitz.comp (hδ a b)
  apply localLipschitz_pi
  intro k
  rcases k with ⟨i,j⟩ | (i | (⟨i,b,a⟩ | ⟨i,l⟩))
  · exact localLipschitz_real_mul
      ((localLipschitz_real_mul
        (localLipschitz_real_mul (LocallyLipschitz.const (1-d.β)) (hp j))
          ((he i).sub (hpred i))).add
        (localLipschitz_real_mul (localLipschitz_real_mul (LocallyLipschitz.const d.β) (hx i))
          ((hp j).sub (hs (.inl (i,j)))))) hgain
  · exact localLipschitz_real_mul (LocallyLipschitz.const d.activity.ν) ((htarget i).sub (hx i))
  · exact localLipschitz_real_mul (localLipschitz_real_mul (hp i) (LocallyLipschitz.const (d.η b)))
      ((LipschitzWith.eval b).locallyLipschitz.comp (hd.response.comp (localLipschitz_pi (hδ a))))
  · exact localLipschitz_real_mul (LocallyLipschitz.const (d.rate l))
      ((hx i).sub ((LipschitzWith.eval l).locallyLipschitz.comp (hr i)))

/-- 02.12, constant-amplitude fixed-history coefficient hypothesis check.
For finite indices, primitive MindCoefficientRegularity, measurable input and
mode arrays, a uniform finite-horizon input bound U>=0 and mode norm<=1,
the assembled drift is jointly measurable, uniformly Lipschitz on each
state ball and bounded at zero. Compactness is used on the joint input/mode/
state ball. Mere time measurability without local input boundedness is not
asserted to suffice. This theorem checks LocalDriftOn, not a solution. -/
theorem assembledDrift_localDriftOn {C T Λ : Type*} {n : ℕ}
    [Fintype C] [Fintype T] [Fintype Λ]
    (d : MindDriftData C n T Λ) (hd : MindCoefficientRegularity d)
    {H U : ℝ} (hU : 0 ≤ U) (u q : ℝ → C → ℝ)
    (hu : Measurable u) (hq : Measurable q)
    (hub : ∀ t ∈ Icc 0 H, ‖u t‖ ≤ U) (hqb : ∀ t ∈ Icc 0 H, ‖q t‖ ≤ 1) :
    LocalDriftOn H (fun t s ↦ assembledDrift d (u t) (q t) s) := by
  let F := fun z : MindArguments C n T Λ ↦ assembledDrift d z.1 z.2.1 z.2.2
  have hF : LocallyLipschitz F := assembledDrift_localLipschitz d hd
  have harg (R : ℝ) (hR : 0 ≤ R) (t : ℝ) (ht : t ∈ Icc 0 H)
      (s : MindState C n T Λ) (hs : ‖s‖ ≤ R) :
      (u t, q t, s) ∈ Metric.closedBall (0 : MindArguments C n T Λ) (U + 1 + R) := by
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨by linarith [hub t ht], by linarith [hqb t ht], by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hF.continuous.measurable.comp
      ((hu.comp measurable_fst).prodMk ((hq.comp measurable_fst).prodMk measurable_snd))
  · intro R hR
    obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : MindArguments C n T Λ) (U + 1 + R))
      hF.locallyLipschitzOn
    refine ⟨L, fun t ht ↦ LipschitzOnWith.of_dist_le_mul (fun a ha b hb ↦ ?_)⟩
    have ha' : ‖a‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
    have hb' : ‖b‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hb
    have h := hL.dist_le_mul _ (harg R hR.le t ht a ha') _ (harg R hR.le t ht b hb')
    simpa only [F, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using h
  · obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : MindArguments C n T Λ) (U + 1))
      |>.exists_bound_of_continuousOn hF.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
    apply (hM (u t, q t, 0) ?_).trans (le_max_left _ _)
    simpa only [add_zero] using harg 0 le_rfl t ht 0 (by simp)

end
end MindFormal
