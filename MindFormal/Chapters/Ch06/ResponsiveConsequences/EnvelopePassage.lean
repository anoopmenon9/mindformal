import MindFormal.Chapters.Ch06.ResponsiveConsequences.Envelopes
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- SR11 with the original own loading. The proof first obtains the stronger
raw-driver H allowance; H≤V₀(H) gives the printed integrating-factor bill.
No selected winner, conditional independence, or constant-loading surrogate
enters either the target comparison or this probability. -/
theorem envelope_passage (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (hpos : 0 < H) (B : OwnBox E H)
    (i : Fin N) (hload : B.loading (.inr (.inl i)) ≠ 0)
    (lo hi : ℝ → ℝ) (x0 α d : ℝ) (hd : 0 < d)
    (start : ∀ s0 ∈ B.starts, mindActivity s0.val i = x0)
    (hint : ∀ t ∈ Icc (0 : ℝ) H,
      IntervalIntegrable lo volume 0 t ∧ IntervalIntegrable hi volume 0 t)
    (bounds : ∀ t ∈ Icc (0 : ℝ) H, ∀ s0 ∈ B.starts, ∀ s,
      PhysicalMindState s → InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ B.inputs →
      (∀ j, q j ∈ ({0,1} : Set ℝ)) →
      lo t ≤ normalizedTarget E.mind.drift.activity.σ E.mind.drift.activity.g
        (assembledInputs E.mind.drift u q s) i ∧
      normalizedTarget E.mind.drift.activity.σ E.mind.drift.activity.g
        (assembledInputs E.mind.drift u q s) i ≤ hi t) :
    let ν := E.mind.drift.activity.ν
    let V0 := (Real.exp (2*ν*H)-1)/(2*ν)
    let price := B.errorProbability+2*Real.exp (-d^2/(8*B.loading (.inr (.inl i))^2*V0))
    let hit := {ω | ∃ t ∈ Icc (0 : ℝ) H, α ≤ (E.supportHistory ω).x t i}
    ((∀ t ∈ Icc (0 : ℝ) H, expConv ν x0 hi t ≤ α-d) →
      E.ground.μ.real hit ≤ min 1 price) ∧
    ((∃ t ∈ Icc (0 : ℝ) H, α+d ≤ expConv ν x0 lo t) →
      max 0 (1-price) ≤ E.ground.μ.real hit) := by
  classical
  intro ν V0 price hit
  let : IsProbabilityMeasure E.ground.μ := E.ground.probability
  obtain ⟨enclosure,hm,hs,hp,hg,hbad⟩ :=
    box_coordinate_tail E hH hpos B (.inr (.inl i)) (d := d/2) (by positivity) hload
  let bad := {ω | ω ∈ enclosure ∧ ∃ t ∈ Icc (0 : ℝ) H,
    d/2 ≤ |(E.supportHistory ω).driver t.toNNReal (.inr (.inl i))|}
  let tail := 2*Real.exp (-(d/2)^2/(2*(B.loading (.inr (.inl i))^2*H)))
  have hb : E.ground.μ.real bad ≤ tail := hbad
  obtain ⟨good,hgm,hsub,hgood,hmass⟩ := finite_certificate_event E.ground.μ enclosure hm hp
    (fun _ : Unit ↦ bad) (fun _ ↦ tail) (fun _ ↦ hb) (Q := fun _ ↦ True) (ae_of_all _ fun _ ↦
      trivial)
  have hν : 0 < ν := E.mind.drift.activity.ν_pos
  have hV : (H : ℝ) ≤ V0 := by
    dsimp [V0]
    apply (le_div_iff₀ (mul_pos (by norm_num) hν)).mpr
    nlinarith [Real.add_one_le_exp (2*ν*H)]
  have htprice : B.errorProbability+tail ≤ price := by
    have hden : 0 < 8*B.loading (.inr (.inl i))^2*(H : ℝ) := by positivity
    have hden' : 8*B.loading (.inr (.inl i))^2*(H : ℝ) ≤
        8*B.loading (.inr (.inl i))^2*V0 :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have he : -(d^2/(8*B.loading (.inr (.inl i))^2*(H : ℝ))) ≤
        -(d^2/(8*B.loading (.inr (.inl i))^2*V0)) :=
      neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg d) hden hden')
    have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0:ℝ) ≤ 2)
    have heq : -(d/2)^2/(2*(B.loading (.inr (.inl i))^2*(H : ℝ))) =
        -(d^2/(8*B.loading (.inr (.inl i))^2*(H : ℝ))) := by ring
    dsimp [price,tail]
    rw [heq]
    simpa only [neg_div,add_comm] using add_le_add_left hh B.errorProbability
  have mass : 1-min 1 price ≤ E.ground.μ.real good := by
    simp only [Finset.univ_unique,Finset.sum_singleton] at hmass
    exact (sub_le_sub_left (min_le_min_left 1 htprice) 1).trans hmass
  have compare := box_target_comparison E B hs
    (fun ω hω ↦ ⟨(hg ω hω).1,fun t ht ↦ ((hg ω hω).2 t ht).1⟩)
    i lo hi x0 start hint bounds
  have path_error (ω) (hω : ω ∈ good) (t) (ht : t ∈ Icc (0 : ℝ) H) :
      |(E.supportHistory ω).x t i-(E.supportHistory ω).targetConv i t| < d := by
    let G := E.supportHistory ω
    have hstrict (s) (hs' : s ∈ Icc (0 : ℝ) H) :
        |G.driver s.toNNReal (.inr (.inl i))| < d/2 := by
      by_contra hn
      exact (hgood ω hω).2 () ⟨hsub hω,s,hs',le_of_not_gt hn⟩
    have hc : Continuous (fun s : ℝ ↦ |G.driver s.toNNReal (.inr (.inl i))|) :=
      (((continuous_apply _).comp G.driver.continuous).comp continuous_real_toNNReal).abs
    obtain ⟨s,hs',hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr H.coe_nonneg) hc.continuousOn
    have hh := G.activity_near_targetConv i (fun z hz ↦ hmax hz) t ht
    exact hh.trans_lt (by linarith [hstrict s hs'])
  refine ⟨?_,?_⟩
  · intro upper
    have incl : hit ⊆ goodᶜ := by
      rintro ω ⟨t,ht,ha⟩ hω
      have he := (abs_lt.mp (path_error ω hω t ht)).2
      have hu := (compare ω (hsub hω) t ht).2
      linarith [upper t ht]
    have hc := probReal_add_probReal_compl (μ := E.ground.μ) hgm
    exact le_min measureReal_le_one ((measureReal_mono incl).trans (by
      have hm1 : min 1 price ≤ price := min_le_right _ _
      linarith))
  · rintro ⟨t,ht,lower⟩
    have incl : good ⊆ hit := by
      intro ω hω
      refine ⟨t,ht,?_⟩
      have he := (abs_lt.mp (path_error ω hω t ht)).1
      have hl := (compare ω (hsub hω) t ht).1
      linarith
    exact max_le measureReal_nonneg
      (((sub_le_sub_left (min_le_right 1 price) 1).trans mass).trans (measureReal_mono incl))

end
end MindFormal.ResponsiveConsequences
