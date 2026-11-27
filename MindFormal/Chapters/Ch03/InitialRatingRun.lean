import MindFormal.Chapters.Ch03.MatchedSupport
import MindFormal.Run.PromptRangeClosure
import MindFormal.Run.SupportRecords
import MindFormal.Equations.ComparisonLoad
import MindFormal.Run.PhaseInputs
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A finite native event is the same uncensored global event. -/
theorem native_event_global (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0)
    (c : Bool) (k : ℕ) {t : ℝ} {i : Fin N}
    (he : ((G.native H c).search k).event=some (t,i)) : G.event c k=some (t,i) := by
  rw [physicalGlobal_native_event,physicalGlobal_event_eq] at he
  cases hg : G.event c k with
  | none => simpa only [hg,censorNativeEvent] using he
  | some p =>
    rw [hg] at he
    dsimp only [censorNativeEvent] at he
    split_ifs at he with ht
    exact he

/-- FR1--FR4 on the continuing own-noise path. Primitive complete-pool
support checks imply the initial native answer and its lead enclosure.
The entry's learned category-preservation premise then identifies the
actual recorded rating; it is not an identification assumed separately. -/
theorem StateExperiment.initial_rating_on_preparation
    (E : StateExperiment Ω N n T Λ J) {Ht : ℝ≥0} (B : OwnBox E Ht)
    (P : Set Ω) (p : Ω → ℝ≥0) (past : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hprep : ∀ ω ∈ P, E.own.data.toPhysicalNoiseData.Good ω ∧ ω ∈ B.stream ∧
      p ω ≤ Ht ∧ ∀ s ≤ p ω, ∀ c, |(E.supportHistory ω).driver s c| ≤ past c)
    (hpast : ∀ c, past c ≤ B.allowance c)
    (A : Fin N) (rivals : Finset (Fin N)) (hne : rivals.Nonempty)
    (Z d : Ω → Fin N → ℝ) (d0 dT e : Ω → ℝ) (h : ℝ)
    (hZ : ∀ ω ∈ P, ∀ i, 0 ≤ Z ω i)
    (hout : E.mind.reads.outputs A=true)
    (hparam : ∀ ω ∈ P, 0 ≤ d0 ω ∧ 0 ≤ dT ω ∧ 0 < e ω ∧ e ω < h ∧
      h+e ω < normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A)
    (htime : ∀ ω ∈ P, passageTime E.mind.activity.ν
      (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A) 0 (h+e ω) ≤ p ω)
    (hstart : ∀ ω ∈ P, ∀ s0 ∈ B.starts, ∀ i, |mindActivity s0.val i| ≤ d0 ω)
    (phaseInputs : Ω → Set (Fin N → ℝ))
    (hphaseInputs : ∀ ω ∈ P, ∀ hist, ChronologicalHistory hist →
      ∀ t ∈ Icc (0 : ℝ) (p ω), strictPastInput E.world.world t hist ω ∈ phaseInputs ω)
    (hcoeff : ∀ ω ∈ P, ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ phaseInputs ω →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs E.mind.drift u q s i-Z ω i| ≤ d ω i)
    (htargetBill : ∀ ω ∈ P, ∀ i,
      comparisonTargetError E.mind.activity.σ (Z ω) (d ω) i ≤ dT ω)
    (hbudget : ∀ ω ∈ P, ∀ i, d0 ω+dT ω+2*past (.inr (.inl i)) ≤ e ω)
    (hread : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val → ∀ i,
      0 ≤ E.mind.reads.guards false s i ↔
        E.mind.reads.outputs i=true ∧ h ≤ mindActivity s.val i)
    (hother : ∀ ω ∈ P, ∀ t ∈ Icc (0 : ℝ) (passageTime E.mind.activity.ν
      (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A) 0 (h+e ω)),
      ∀ j, j ≠ A → E.mind.reads.outputs j=true →
      referenceActivity E.mind.activity.ν
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) j) 0 t+e ω < h)
    (family : Ω → Bool) (label : Bool → Fin N) (ratingSlot : ℕ)
    (F : ℝ → ℝ) (hF : Monotone F) (lo hi : Bool → ℝ)
    (hcategory : ∀ ω ∈ P,
      let a := normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A
      let b := rivals.sup' hne (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω))
      lo (family ω) ≤ h*(1-b/a)-e ω*(1+b/a) ∧
        h*(1-b/a)+e ω*(1+b/a) ≤ hi (family ω))
    (hpreserve : ∀ ω ∈ P, ∀ t,
      (E.supportHistory ω).event false 0=some (t,A) →
      F (mindActivity ((E.supportHistory ω).state t) A-
        rivals.sup' hne (fun j ↦ mindActivity ((E.supportHistory ω).state t) j)) ∈
          Icc (F (lo (family ω))) (F (hi (family ω))) →
      ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label (family ω))) :
    ∀ ω ∈ P, ∃ t ∈ Icc (passageTime E.mind.activity.ν
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A) 0 (h-e ω))
      (passageTime E.mind.activity.ν
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A) 0 (h+e ω)),
      (E.supportHistory ω).event false 0=some (t,A) ∧
      mindActivity ((E.supportHistory ω).state t) A=h ∧
      |(mindActivity ((E.supportHistory ω).state t) A-
          rivals.sup' hne (fun j ↦ mindActivity ((E.supportHistory ω).state t) j))-
        h*(1-rivals.sup' hne (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω))/
          normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A)| ≤
        e ω*(1+rivals.sup' hne (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω))/
          normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A) ∧
      ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label (family ω)) := by
  intro ω hω
  let G := E.supportHistory ω
  let a := normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω)
  let U := passageTime E.mind.activity.ν (a A) 0 (h+e ω)
  have hp := hparam ω hω
  have ha0 : 0 < a A := by dsimp [a]; linarith [hp.2.2.2.1,hp.2.2.2.2,hp.2.2.1]
  have hU0 : 0 < U := passageTime_pos E.mind.activity.ν_pos (by linarith [hp.2.2.1,hp.2.2.2.1]) hp.2.2.2.2
  let H0 : ℝ≥0 := ⟨U,hU0.le⟩
  have hpr := hprep ω hω
  have hbox := E.prefix_box B hpr.1 hpr.2.1 hpr.2.2.1
    (fun s hs c ↦ (hpr.2.2.2 s hs c).trans (hpast c))
  have hUp : U ≤ (p ω : ℝ) := htime ω hω
  have htbox (t : ℝ) (ht : t ∈ Icc 0 U) := hbox t ⟨ht.1,ht.2.trans hUp⟩
  have htar (i : Fin N) (t : ℝ) (ht : t ∈ Icc 0 U) : |G.target i t-a i| ≤ dT ω := by
    have hh := hcoeff ω hω _ (B.start_mem ω hpr.2.1) _ (htbox t ht)
      (G.input t) (G.pulse t) (G.input_nonneg t)
      (E.input_mem_of_history_bound hpr.1 ht.1
        (fun hist hh ↦ hphaseInputs ω hω hist hh t ⟨ht.1,ht.2.trans hUp⟩))
      (G.pulse_mem t)
    exact (comparison_target_bound E.mind.activity.σ_pos (G.J t) (Z ω) (d ω)
      (fun i ↦ E.mind.drift.transform.nonneg _) (hZ ω hω) hh i).trans (htargetBill ω hω i)
  have hact (t : ℝ) (ht : t ∈ Icc 0 U) (i : Fin N) :
      |mindActivity (G.state t) i-referenceActivity E.mind.activity.ν (a i) 0 t| ≤ e ω := by
    have hb0 : 0 ≤ past (.inr (.inl i)) := by
      have hh := hpr.2.2.2 0 (bot_le) (.inr (.inl i))
      rw [G.driver_zero] at hh
      simpa only [Pi.zero_apply,abs_zero] using hh
    have hz : |mindActivity (G.state 0) i-0| ≤ d0 ω := by
      have hstart0 : G.state 0=(E.start.state ω).val := physicalGlobal_state_zero G
      rw [hstart0]
      simpa only [sub_zero] using hstart ω hω _ (B.start_mem ω hpr.2.1) i
    have hn (r : ℝ) (hr : r ∈ Icc 0 t) :
        |G.driver r.toNNReal (.inr (.inl i))-G.driver (0 : ℝ).toNNReal (.inr (.inl i))| ≤
          past (.inr (.inl i)) := by
      rw [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero]
      exact hpr.2.2.2 r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ((hr.2.trans ht.2).trans hUp)) _
    have hh := G.phase_activity_error i (a := 0) (z := 0) le_rfl ht.1 le_rfl
      (le_max_right _ _)
      hp.1 hp.2.1 hb0 hz (fun r hr ↦ htar i r ⟨hr.1.le,hr.2.trans ht.2⟩) hn
    simp only [sub_zero] at hh
    have he1 : Real.exp (-E.mind.activity.ν*t) ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith [E.mind.activity.ν_pos,ht.1])
    have he0 := Real.exp_pos (-E.mind.activity.ν*t)
    change |mindActivity (G.state t) i-referenceActivity E.mind.activity.ν (a i) 0 t| ≤
      d0 ω*Real.exp (-E.mind.activity.ν*t)+dT ω*(1-Real.exp (-E.mind.activity.ν*t))+
        2*past (.inr (.inl i)) at hh
    nlinarith [hbudget ω hω i,mul_nonneg hp.1 (sub_nonneg.mpr he1),mul_nonneg hp.2.1 he0.le]
  obtain ⟨t,ht,he,hcontact⟩ := initial_native_answer ((G.native H0 false).search 0)
    (fun t i ↦ mindActivity (G.state t) i) a E.mind.reads.outputs A E.mind.activity.ν_pos
    hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hout (by
      intro t ht i
      rw [(G.native H0 false).initial_release] at ht
      exact hread _ (B.start_mem ω hpr.2.1) (G.realPath t) (htbox t ht) i)
    (by unfold mindActivity; fun_prop)
    (by rw [(G.native H0 false).initial_release];
        exact passageTime_pos E.mind.activity.ν_pos (by linarith [hp.2.2.2.1]) (by linarith [hp.2.2.2.2,hp.2.2.1]))
    le_rfl (by intro t ht i; rw [(G.native H0 false).initial_release] at ht; exact hact t ht i)
    (by intro t ht j hj hjout; rw [(G.native H0 false).initial_release] at ht;
        exact hother ω hω t ht j hj hjout)
  have ht0 : 0 ≤ t := (passageTime_pos E.mind.activity.ν_pos
    (by linarith [hp.2.2.2.1]) (by linarith [hp.2.2.2.2,hp.2.2.1])).le.trans ht.1
  have hglob := native_event_global G H0 false 0 he
  let b := rivals.sup' hne a
  have hb : 0 ≤ b := by
    obtain ⟨j,hj⟩ := hne
    exact (le_max_right _ _).trans (Finset.le_sup' a hj)
  have herr := initial_lead_enclosure rivals hne
    (fun j ↦ mindActivity (G.state t) j) a (e := e ω) (h := h) (a := a A) (b := b)
    (c := 1-Real.exp (-E.mind.activity.ν*t)) ha0 hb
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [E.mind.activity.ν_pos])))
    (rfl : rivals.sup' hne a=b) (by
      intro j hj
      have hh := hact t ⟨ht0,ht.2⟩ j
      convert hh using 1 ; congr 1 ; dsimp [referenceActivity] ; ring)
    (by
      have hh := hact t ⟨ht0,ht.2⟩ A
      rw [hcontact] at hh
      rw [← abs_sub_comm] at hh
      convert hh using 1 ; congr 1 ; dsimp [referenceActivity] ; ring)
  have hcat := hcategory ω hω
  change lo (family ω) ≤ h*(1-b/a A)-e ω*(1+b/a A) ∧
    h*(1-b/a A)+e ω*(1+b/a A) ≤ hi (family ω) at hcat
  have hlead : h-rivals.sup' hne (fun j ↦ mindActivity (G.state t) j) ∈
      Icc (lo (family ω)) (hi (family ω)) := by
    constructor <;> linarith [(abs_le.mp herr).1,(abs_le.mp herr).2,hcat.1,hcat.2]
  refine ⟨t,ht,hglob,hcontact,?_,?_⟩
  · change |(mindActivity (G.state t) A-rivals.sup' hne
      (fun j ↦ mindActivity (G.state t) j))-h*(1-b/a A)| ≤ e ω*(1+b/a A)
    simpa only [hcontact] using herr
  · apply hpreserve ω hω t hglob
    rw [hcontact]
    exact ⟨hF hlead.1,hF hlead.2⟩

end
end MindFormal
