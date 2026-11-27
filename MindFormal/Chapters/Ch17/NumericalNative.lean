import MindFormal.Chapters.Ch17.NumericalCode
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.NumericalCode
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The complete target error, before the original activity innovation is charged. -/
theorem convolution_error {ν H x y dx : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (target reference error : ℝ → ℝ)
    (ht : IntervalIntegrable target volume 0 H)
    (hr : IntervalIntegrable reference volume 0 H)
    (he : IntervalIntegrable error volume 0 H)
    (hx : |x-y| ≤ dx) (herror : ∀ t ∈ Icc 0 H, |target t-reference t| ≤ error t) :
    |expConv ν x target H-expConv ν y reference H| ≤
      Real.exp (-ν*H)*dx + ν * ∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*error t := by
  have hit := ht.continuousOn_mul (g := fun t ↦ Real.exp (-ν*(H-t))) (by fun_prop)
  have hir := hr.continuousOn_mul (g := fun t ↦ Real.exp (-ν*(H-t))) (by fun_prop)
  have hie := he.continuousOn_mul (g := fun t ↦ Real.exp (-ν*(H-t))) (by fun_prop)
  have hb : |∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*(target t-reference t)| ≤
      ∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*error t := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hH _ hie
    filter_upwards [] with t ht'
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (herror t ⟨ht'.1.le,ht'.2⟩) (Real.exp_pos _).le
  rw [expConv_eq, expConv_eq]
  have hid :
      Real.exp (-ν*H)*x + ν*(∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*target t) -
        (Real.exp (-ν*H)*y + ν*(∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*reference t)) =
      Real.exp (-ν*H)*(x-y) + ν*(∫ t in (0 : ℝ)..H,
        Real.exp (-ν*(H-t))*(target t-reference t)) := by
    rw [show (∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*(target t-reference t)) =
      (∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*target t) -
        (∫ t in (0 : ℝ)..H, Real.exp (-ν*(H-t))*reference t) by
      rw [← intervalIntegral.integral_sub hit hir]
      apply intervalIntegral.integral_congr
      intro t _
      ring]
    ring
  rw [hid]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hν]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hb hν.le)

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- G5's complete target and entering-coordinate errors give G7's score error.
Only the named comparison is quadratic. The actual gain, banks, attention,
returns and original state-dependent innovations keep running. -/
theorem actual_code_error (G : PhysicalGlobalData N n T Λ) (H : ℝ)
    (hH : 0 ≤ H) (menu : Fin N → Prop) (number : Fin N → ℝ) (ell : T → Fin n → ℝ)
    (χ a₀ b₀ old goal common dx dv bx : ℝ) (a b dT : ℝ → ℝ)
    (hχ : 0 ≤ χ) (hb : 0 ≤ bx)
    (ha : IntervalIntegrable a volume 0 H) (hcurv : IntervalIntegrable b volume 0 H)
    (hdT : IntervalIntegrable dT volume 0 H)
    (initial : ∀ j, menu j → |G.x 0 j-(a₀-b₀*(number j-old)^2)| ≤ dx)
    (target : ∀ t ∈ Icc 0 H, ∀ j, menu j → |G.target j t-(a t-b t*(number j-goal)^2)| ≤ dT t)
    (innovation : ∀ t ∈ Icc 0 H, ∀ j, menu j → |G.driver t.toNNReal (.inr (.inl j))| ≤ bx)
    (value : ∀ j, menu j → |(∑ r, ∑ d, ell r d*G.v H j d r)-common| ≤ dv) :
    ∀ j, menu j → |(χ*G.x H j+∑ r, ∑ d, ell r d*G.v H j d r) -
      (χ*(expConv G.data.activity.ν a₀ a H -
        (Real.exp (-G.data.activity.ν*H)*b₀*(number j-old)^2 +
          (G.data.activity.ν * ∫ t in (0 : ℝ)..H,
            Real.exp (-G.data.activity.ν*(H-t))*b t)*(number j-goal)^2))+common)| ≤
      χ*(Real.exp (-G.data.activity.ν*H)*dx +
        G.data.activity.ν*(∫ t in (0 : ℝ)..H,
          Real.exp (-G.data.activity.ν*(H-t))*dT t)+4*bx)+dv := by
  intro j hj
  have hconv := convolution_error G.data.activity.ν_pos hH (G.target j)
    (fun t ↦ a t-b t*(number j-goal)^2) dT (G.target_integrable j hH)
    (ha.sub (hcurv.mul_const _)) hdT (initial j hj) (fun t ht ↦ target t ht j hj)
  have hnoise := G.activity_near_targetConv j (fun t ht ↦ innovation t ht j hj) H ⟨hH,le_rfl⟩
  have hact := (abs_sub_le (G.x H j) (G.targetConv j H)
    (expConv G.data.activity.ν (a₀-b₀*(number j-old)^2)
      (fun t ↦ a t-b t*(number j-goal)^2) H)).trans (add_le_add hnoise hconv)
  rw [integrated_quadratic _ _ _ _ _ _ _ _ _ ha hcurv] at hact
  let ref := expConv G.data.activity.ν a₀ a H -
    (Real.exp (-G.data.activity.ν*H)*b₀*(number j-old)^2 +
      (G.data.activity.ν*∫ t in (0 : ℝ)..H,
        Real.exp (-G.data.activity.ν*(H-t))*b t)*(number j-goal)^2)
  have he := abs_add_le (χ*(G.x H j-ref))
    ((∑ r, ∑ d, ell r d*G.v H j d r)-common)
  rw [abs_mul, abs_of_nonneg hχ] at he
  have hmul := mul_le_mul_of_nonneg_left hact hχ
  have hv := value j hj
  have herr := mul_nonneg hχ hb
  convert (he.trans (add_le_add hmul hv)).trans
    (show χ*(2*bx+(Real.exp (-G.data.activity.ν*H)*dx +
      G.data.activity.ν*(∫ t in (0 : ℝ)..H,
        Real.exp (-G.data.activity.ν*(H-t))*dT t)))+dv ≤
      χ*(Real.exp (-G.data.activity.ν*H)*dx +
        G.data.activity.ν*(∫ t in (0 : ℝ)..H,
          Real.exp (-G.data.activity.ν*(H-t))*dT t)+4*bx)+dv by nlinarith) using 1
  congr 1
  ring

/-- A scalar read of the existing schedule, not another release or record interface. -/
abbrev readTime {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0) (k : ℕ) : ℝ :=
  ((E.supportHistory ω).native H false).release k

/-- Any qualified nearest code starts a native release. Maximality gives the
whole G7 band, including thin gaps; a strict gap alone gives a unique number.
The release is read from the original schedule, with no native event assumed. -/
theorem native_grid {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0) (k : ℕ)
    (number : Fin N → ℝ) (nearest : Fin N) (intercept q c err : ℝ)
    (hq : 0 < q) (he : 0 ≤ err)
    (time_domain : readTime E ω H k ∈ Icc 0 (H : ℝ))
    (output : E.mind.reads.outputs nearest = true)
    (enclosure : ∀ j, E.mind.reads.outputs j = true → |(E.supportHistory ω).reads.scores false
      ((E.supportHistory ω).realPath (readTime E ω H k)) j -
        (intercept-q*(number j-c)^2)| ≤ err)
    (qualification : E.mind.reads.actionBar+err < intercept-q*(number nearest-c)^2) :
    ∃ chosen : Fin N, E.mind.reads.outputs chosen = true ∧
      E.supportRecord H false k ω = (readTime E ω H k,Sum.inl chosen) ∧
      |number chosen-c| ≤ Real.sqrt ((number nearest-c)^2+2*err/q) ∧
      ( (∀ j, E.mind.reads.outputs j = true → j ≠ nearest → 2*err < q*((number j-c)^2-(number nearest-c)^2)) →
        chosen = nearest) := by
  let G := E.supportHistory ω
  let R := readTime E ω H k
  have hq' : 0 ≤ G.reads.guards false (G.realPath R) nearest := by
    have hs := (abs_le.mp (enclosure nearest output)).1
    change 0 ≤ (if E.mind.reads.outputs nearest then
      E.mind.reads.output (physicalReadState nearest (G.realPath R)) - E.mind.reads.actionBar else -1)
    rw [output, ite_eq_left rfl]
    apply sub_nonneg.mpr
    change E.mind.reads.actionBar ≤ G.reads.scores false (G.realPath R) nearest
    linarith
  obtain ⟨t,chosen,hevent,ht⟩ := native_qualified_by ((G.native H false).search k)
    ⟨le_rfl,time_domain.2⟩ nearest hq'
  have ha := ((G.native H false).search k).attained t chosen hevent
  have htR : t = R := le_antisymm ht ha.1
  subst t
  have hout : E.mind.reads.outputs chosen = true := by
    by_contra hn
    have hh : G.reads.outputs chosen = false := Bool.eq_false_iff.mpr hn
    have hh' := ha.2.2
    simp only [PhysicalNativeReads.guards, ContinuousMap.coe_mk, Bool.false_eq_true,
      ite_false, hh] at hh'
    norm_num at hh'
  have hm := ((G.native H false).search k).maximal R chosen hevent nearest hq'
  let score := fun j ↦ if E.mind.reads.outputs j = true then
    G.reads.scores false (G.realPath R) j else intercept-q*(number j-c)^2
  have hs (j : Fin N) : |score j-(intercept-q*(number j-c)^2)| ≤ err := by
    dsimp only [score]
    split_ifs with hj
    · exact enclosure j hj
    · simpa using he
  have hmax : score nearest ≤ score chosen := by
    simpa only [score,output,hout,ite_true] using hm
  refine ⟨chosen,hout,(E.support_record_event_iff H false k ω R chosen).mpr hevent,
    (grid_bound number score chosen nearest intercept q c err hq he hs hmax).1,?_⟩
  intro gap
  by_contra hne
  exact not_lt_of_ge (grid_bound number score chosen nearest intercept q c err hq he hs hmax).2
    (gap chosen hout hne)

/-- G5 through G7 on the original own-state-noise experiment. The comparison
profile is used only to enclose the actual complete targets and signed banks. -/
theorem calibrated_response {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0) (k : ℕ)
    (number : Fin N → ℝ) (nearest : Fin N) (ell : T → Fin n → ℝ)
    (χ a₀ b₀ old goal common dx dv bx : ℝ) (a b dT : ℝ → ℝ) :
    let G := E.supportHistory ω
    let R := readTime E ω H k
    let q₀ := Real.exp (-G.data.activity.ν*R)*b₀
    let q₁ := G.data.activity.ν * ∫ t in (0 : ℝ)..R,
      Real.exp (-G.data.activity.ν*(R-t))*b t
    let err := χ*(Real.exp (-G.data.activity.ν*R)*dx +
      G.data.activity.ν*(∫ t in (0 : ℝ)..R,
        Real.exp (-G.data.activity.ν*(R-t))*dT t)+4*bx)+dv
    let intercept := χ*(expConv G.data.activity.ν a₀ a R -
      q₀*q₁/(q₀+q₁)*(old-goal)^2)+common
    ∀ (_time_domain : R ∈ Icc 0 (H : ℝ)) (_output : E.mind.reads.outputs nearest = true)
      (_hχ : 0 < χ) (_h₀ : 0 < b₀) (_hb : ∀ t ∈ Icc 0 R, 0 ≤ b t)
      (_hx : 0 ≤ dx) (_hv : 0 ≤ dv) (_hn : 0 ≤ bx)
      (_herror : ∀ t ∈ Icc 0 R, 0 ≤ dT t)
      (_ha : IntervalIntegrable a volume 0 R) (_hcurv : IntervalIntegrable b volume 0 R)
      (_hdT : IntervalIntegrable dT volume 0 R)
      (_affine : ∀ (x : PhysicalState N n T Λ) j, G.reads.scores false x j =
        χ*mindActivity x.val j+∑ r, ∑ d, ell r d*mindValue x.val j d r)
      (_initial : ∀ j, E.mind.reads.outputs j = true →
        |G.x 0 j-(a₀-b₀*(number j-old)^2)| ≤ dx)
      (_target : ∀ t ∈ Icc 0 R, ∀ j, E.mind.reads.outputs j = true →
        |G.target j t-(a t-b t*(number j-goal)^2)| ≤ dT t)
      (_innovation : ∀ t ∈ Icc 0 R, ∀ j, E.mind.reads.outputs j = true →
        |G.driver t.toNNReal (.inr (.inl j))| ≤ bx)
      (_value : ∀ j, E.mind.reads.outputs j = true →
        |(∑ r, ∑ d, ell r d*G.v R j d r)-common| ≤ dv)
      (_clearance : E.mind.reads.actionBar+err <
        intercept-χ*(q₀+q₁)*(number nearest-center q₀ q₁ old goal)^2),
    0 ≤ weight q₀ q₁ ∧ weight q₀ q₁ < 1 ∧
    center q₀ q₁ old goal-old = weight q₀ q₁*(goal-old) ∧
    ∃ chosen : Fin N, E.mind.reads.outputs chosen = true ∧
      E.supportRecord H false k ω = (R,Sum.inl chosen) ∧
      |number chosen-center q₀ q₁ old goal| ≤
        Real.sqrt ((number nearest-center q₀ q₁ old goal)^2+2*err/(χ*(q₀+q₁))) ∧
      ((∀ j, E.mind.reads.outputs j = true → j ≠ nearest → 2*err < χ*(q₀+q₁)*
        ((number j-center q₀ q₁ old goal)^2-(number nearest-center q₀ q₁ old goal)^2)) →
        chosen = nearest) := by
  dsimp only
  intro domain output hχ h₀ hb hx hv hn herror ha hcurv hdT affine initial target innovation value clearance
  let G := E.supportHistory ω
  let R := readTime E ω H k
  let q₀ := Real.exp (-G.data.activity.ν*R)*b₀
  let q₁ := G.data.activity.ν * ∫ t in (0 : ℝ)..R,
    Real.exp (-G.data.activity.ν*(R-t))*b t
  have hq₀ : 0 < q₀ := mul_pos (Real.exp_pos _) h₀
  have hq₁ : 0 ≤ q₁ := mul_nonneg G.data.activity.ν_pos.le
    (intervalIntegral.integral_nonneg domain.1 (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hb t ht)))
  have hq : 0 < q₀+q₁ := add_pos_of_pos_of_nonneg hq₀ hq₁
  have herr : 0 ≤ χ*(Real.exp (-G.data.activity.ν*R)*dx+
      G.data.activity.ν*(∫ t in (0 : ℝ)..R,
        Real.exp (-G.data.activity.ν*(R-t))*dT t)+4*bx)+dv := by
    exact add_nonneg (mul_nonneg hχ.le (add_nonneg (add_nonneg
      (mul_nonneg (Real.exp_pos _).le hx) (mul_nonneg G.data.activity.ν_pos.le
        (intervalIntegral.integral_nonneg domain.1
          (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (herror t ht))))) (by positivity))) hv
  have he := actual_code_error G R domain.1 (fun j ↦ E.mind.reads.outputs j = true)
    number ell χ a₀ b₀ old goal common dx dv bx a b dT hχ.le hn ha hcurv hdT
    initial target innovation value
  have hs := weighted_shift hq₀ hq₁ old goal
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
  apply native_grid E ω H k number nearest
    (χ*(expConv G.data.activity.ν a₀ a R-q₀*q₁/(q₀+q₁)*(old-goal)^2)+common)
    (χ*(q₀+q₁)) (center q₀ q₁ old goal) _ (mul_pos hχ hq) herr domain output ?_ clearance
  intro j hj
  rw [affine]
  have hid := complete_square hq.ne' old goal (number j)
  have hh := he j hj
  change |χ*G.x R j+(∑ r, ∑ d, ell r d*G.v R j d r) -
    (χ*(expConv G.data.activity.ν a₀ a R-
      (q₀*(number j-old)^2+q₁*(number j-goal)^2))+common)| ≤ _ at hh
  rw [hid] at hh
  change |χ*G.x R j+(∑ r, ∑ d, ell r d*G.v R j d r)-
    (χ*(expConv G.data.activity.ν a₀ a R-q₀*q₁/(q₀+q₁)*(old-goal)^2)+common-
      χ*(q₀+q₁)*(number j-center q₀ q₁ old goal)^2)| ≤ _
  convert hh using 2; ring

end
end MindFormal.NumericalCode
