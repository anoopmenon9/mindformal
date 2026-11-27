import MindFormal.Run.FullReferenceEvent
import MindFormal.Chapters.Ch15.NativeWindows
import MindFormal.Tools.FiniteMargins
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
/-- VH5.8's complete H11 alternative, with arbitrary admitted response,
including mixed responses. The verified reference retains both relation terms,
all value elements, ramps, deliveries and changing focus/input/world. -/
theorem finite_value_witness_reference
    {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    {refData : MindDriftData (Fin N) n T Λ}
    (R : Ω → LearningReference refData H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) {d0 L delta clearance : ℝ}
    (h_allowance : ∀ c, 0 < allowance c)
    (h_stream : MeasurableSet stream) {failure : ℝ}
    (h_mass : 1-failure ≤ E.ground.μ.real stream)
    (h_start : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ d0)
    (h_d0 : 0 ≤ d0) (h_L : 0 ≤ L) (h_delta : 0 ≤ delta)
    (h_mismatch : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (h_budget : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∫ z in (0 : ℝ)..(t : ℝ), mismatch ω z) ≤ delta)
    (h_drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s -
        learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
        L*‖s-(R ω).path t‖+mismatch ω t)
    (h_loading : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s : MindState (Fin N) n T Λ, PhysicalMindState s →
      ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (h_clearance : 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance) :
    let D := 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H)
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
      (∀ t : HorizonTime (H : ℝ),
        ‖(E.supportHistory ω).state t-(R ω).path t‖ ≤ D ∧
        (∀ c, |(E.supportHistory ω).state t c-(R ω).path t c| ≤ D) ∧
        (∀ c d, |((E.supportHistory ω).state t c-(E.supportHistory ω).state t d)-
          ((R ω).path t c-(R ω).path t d)| ≤ 2*D) ∧
        (∀ (F : MindState (Fin N) n T Λ → ℝ) (A : ℝ), 0 ≤ A →
          (∀ s, PhysicalMindState s → ‖s-(R ω).path t‖ ≤ clearance →
            |F s-F ((R ω).path t)| ≤ A*‖s-(R ω).path t‖) →
          |F ((E.supportHistory ω).state t)-F ((R ω).path t)| ≤ A*D) ∧
        (∀ i, mindActivity ((R ω).path t) i+D < E.mind.reads.awarenessBar →
          (E.supportHistory ω).x t i < E.mind.reads.awarenessBar) ∧
        (∀ i, E.mind.reads.awarenessBar+D ≤ mindActivity ((R ω).path t) i →
          E.mind.reads.awarenessBar ≤ (E.supportHistory ω).x t i) ∧
        ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t)-
          learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
          L*D+mismatch ω t) ∧
      (∀ t : ℝ≥0, t ≤ H → ∀ c, |(E.supportHistory ω).driver t c| < allowance c) ∧
      (∀ (c : Bool) (K : ℕ) (guardMod scoreMod : Fin N → ℝ),
        (∀ j, 0 ≤ guardMod j) → (∀ j, 0 ≤ scoreMod j) →
        (∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
          ‖x.val-((R ω).realPath t).val‖ ≤ clearance → ∀ j,
          |(E.supportHistory ω).reads.guards c x j-
            (E.supportHistory ω).reads.guards c ((R ω).realPath t) j| ≤
            guardMod j*‖x.val-((R ω).realPath t).val‖) →
        (∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
          ‖x.val-((R ω).realPath t).val‖ ≤ clearance → ∀ j,
          |(E.supportHistory ω).reads.scores c x j-
            (E.supportHistory ω).reads.scores c ((R ω).realPath t) j| ≤
            scoreMod j*‖x.val-((R ω).realPath t).val‖) →
        ∀ (lo hi : ℕ → ℝ) (winner : ℕ → Fin N),
        (∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ H) →
        (∀ k ≤ K, Transactions.windowRelease hi ((E.supportHistory ω).pause c) k ≤ hi k) →
        (∀ k ≤ K, ∀ t ∈ Ico (Transactions.windowRelease lo ((E.supportHistory ω).pause c) k) (lo k), ∀ j,
          (E.supportHistory ω).reads.guards c ((R ω).realPath t) j+guardMod j*D < 0) →
        (∀ k ≤ K, guardMod (winner k)*D ≤
          (E.supportHistory ω).reads.guards c ((R ω).realPath (hi k)) (winner k)) →
        (∀ k ≤ K, ∀ t ∈ Icc (lo k) (hi k), ∀ j, j ≠ winner k →
          guardMod (winner k)*D ≤ (E.supportHistory ω).reads.guards c ((R ω).realPath t) (winner k) ∧
          (E.supportHistory ω).reads.scores c ((R ω).realPath t) j+scoreMod j*D <
            (E.supportHistory ω).reads.scores c ((R ω).realPath t) (winner k)-scoreMod (winner k)*D) →
        ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), E.supportRecord H c k ω=(t,Sum.inl (winner k))) ∧
      (∀ (c : Bool) (k : ℕ) (guardMod : Fin N → ℝ),
        0 ≤ ((E.supportHistory ω).native H c).release k →
        (∀ j, 0 ≤ guardMod j) →
        (∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
          ‖x.val-((R ω).realPath t).val‖ ≤ clearance → ∀ j,
          |(E.supportHistory ω).reads.guards c x j-
            (E.supportHistory ω).reads.guards c ((R ω).realPath t) j| ≤
            guardMod j*‖x.val-((R ω).realPath t).val‖) →
        (∀ t ∈ Icc (((E.supportHistory ω).native H c).release k) H, ∀ j,
          (E.supportHistory ω).reads.guards c ((R ω).realPath t) j+guardMod j*D < 0) →
        (((E.supportHistory ω).native H c).search k).event=none) ∧
      (∀ (i : Fin N) (l u : ℝ), 0 ≤ l → l ≤ u → u ≤ H →
        mindActivity ((R ω).realPath l).val i+D < E.mind.reads.awarenessBar →
        E.mind.reads.awarenessBar+D ≤ mindActivity ((R ω).realPath u).val i →
        ∃ t ∈ Icc l u, (E.supportHistory ω).x t i=E.mind.reads.awarenessBar) := by
  dsimp only
  obtain ⟨good,hm,hs,hp,hg⟩ := E.full_reference_event H hH R stream allowance loading mismatch h_allowance h_stream h_mass h_start h_d0 h_L h_delta h_mismatch h_budget h_drift h_loading h_clearance
  refine ⟨good,hm,hs,hp,?_⟩
  intro ω hω
  let D := 2*(d0+‖allowance‖+delta)*Real.exp (2*L*H)
  have coord (t : HorizonTime (H : ℝ)) (c : CoordinateIndex (Fin N) n T Λ) :
      |(E.supportHistory ω).state t c-(R ω).path t c| ≤ D := by
    have h := norm_le_pi_norm ((E.supportHistory ω).state t-(R ω).path t) c
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using h.trans ((hg ω hω).2.1 t).1
  have tube (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      ‖((E.supportHistory ω).realPath t).val-((R ω).realPath t).val‖ ≤ D := by
    change ‖(E.supportHistory ω).state t-(R ω).path.IccExtend H.coe_nonneg t‖ ≤ D
    have he : (R ω).path.IccExtend H.coe_nonneg t = (R ω).path ⟨t,ht⟩ :=
      Set.IccExtend_val H.coe_nonneg _ ⟨t,ht⟩
    rw [he]
    exact ((hg ω hω).2.1 ⟨t,ht⟩).1
  refine ⟨?_,(hg ω hω).2.2,?_,?_,?_⟩
  · intro t
    refine ⟨((hg ω hω).2.1 t).1,coord t,?_,?_,?_,?_,?_⟩
    · intro c d
      have h := abs_add_le ((E.supportHistory ω).state t c-(R ω).path t c)
        (-((E.supportHistory ω).state t d-(R ω).path t d))
      rw [abs_neg] at h
      have he : ((E.supportHistory ω).state t c-(R ω).path t c)+
          -((E.supportHistory ω).state t d-(R ω).path t d) =
          ((E.supportHistory ω).state t c-(E.supportHistory ω).state t d)-
          ((R ω).path t c-(R ω).path t d) := by ring
      rw [he] at h
      linarith [coord t c,coord t d]
    · intro F A hA localBound
      exact (localBound _ ((E.supportHistory ω).realPath t).property
        ((hg ω hω).2.1 t).2.le).trans
        (mul_le_mul_of_nonneg_left ((hg ω hω).2.1 t).1 hA)
    · intro i hi
      have h := (abs_le.mp (coord t (.inr (.inl i)))).2
      change (E.supportHistory ω).x t i < _
      change (E.supportHistory ω).x t i-mindActivity ((R ω).path t) i ≤ D at h
      linarith
    · intro i hi
      have h := (abs_le.mp (coord t (.inr (.inl i)))).1
      change -(D) ≤ (E.supportHistory ω).x t i-mindActivity ((R ω).path t) i at h
      linarith
    · have hd := h_drift ω (hs hω) t _ ((E.supportHistory ω).realPath t).property
        ((hg ω hω).2.1 t).2.le
      have hm := mul_le_mul_of_nonneg_left ((hg ω hω).2.1 t).1 h_L
      change ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) ((E.supportHistory ω).state t)-
          learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
          L*‖(E.supportHistory ω).state t-(R ω).path t‖+mismatch ω t at hd
      exact hd.trans (by linarith)
  · intro c K guardMod scoreMod hgm hsm guardLip scoreLip lo hi winner htimes hreleases
      before qualifies dominates k hk
    obtain ⟨t,ht,he⟩ := Transactions.reference_native_prefix (E.supportHistory ω) H
      (R ω).realPath c K guardMod scoreMod (by positivity) hgm hsm
      h_clearance tube guardLip scoreLip lo hi winner htimes hreleases before qualifies dominates k hk
    exact ⟨t,ht,(E.support_record_event_iff H c k ω t (winner k)).mpr he⟩
  · intro c k guardMod hr hgm guardLip quiet
    apply native_deferral_certificate
    intro t ht j
    have ht' : t ∈ Icc (0 : ℝ) H :=
      ⟨hr.trans ht.1,ht.2⟩
    have bound := (guardLip t ht' ((E.supportHistory ω).realPath t)
      ((tube t ht').trans h_clearance.le) j).trans
      (mul_le_mul_of_nonneg_left (tube t ht') (hgm j))
    have upper := (abs_le.mp bound).2
    have q := quiet t ht j
    change (E.supportHistory ω).reads.guards c ((E.supportHistory ω).realPath t) j < 0
    linarith
  · intro i l u hl hlu hu hlow hhigh
    have hcl : |(E.supportHistory ω).x l i-mindActivity ((R ω).realPath l).val i| ≤ D := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs,PhysicalGlobalData.x,
        PhysicalGlobalData.state,ContinuousMap.coe_mk,mindActivity] using
        (norm_le_pi_norm (((E.supportHistory ω).realPath l).val-((R ω).realPath l).val)
          (.inr (.inl i))).trans (tube l ⟨hl,hlu.trans hu⟩)
    have hcu : |(E.supportHistory ω).x u i-mindActivity ((R ω).realPath u).val i| ≤ D := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs,PhysicalGlobalData.x,
        PhysicalGlobalData.state,ContinuousMap.coe_mk,mindActivity] using
        (norm_le_pi_norm (((E.supportHistory ω).realPath u).val-((R ω).realPath u).val)
          (.inr (.inl i))).trans (tube u ⟨hl.trans hlu,hu⟩)
    have cl := (abs_le.mp hcl).2
    have cu := (abs_le.mp hcu).1
    change (E.supportHistory ω).x l i-mindActivity ((R ω).realPath l).val i ≤ D at cl
    change -D ≤ (E.supportHistory ω).x u i-mindActivity ((R ω).realPath u).val i at cu
    have hc : Continuous (fun t ↦ (E.supportHistory ω).x t i) := by
      change Continuous (fun t ↦ (E.supportHistory ω).state t (.inr (.inl i)))
      exact (continuous_apply (.inr (.inl i))).comp (E.supportHistory ω).state.continuous
    exact intermediate_value_Icc hlu hc.continuousOn ⟨by linarith,by linarith⟩

end
end MindFormal
