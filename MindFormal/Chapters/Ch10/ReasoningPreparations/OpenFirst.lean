import MindFormal.Chapters.Ch10.ReasoningPreparations.First
import MindFormal.Equations.NativeRaceCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- VN1.6: full-state local coefficients, the stopped innovation bill and
complete guard margins produce an actual completed native response. -/
theorem pending_first_open_event (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (hH : H ≤ E.horizon) {refData : MindDriftData (Fin N) n T Λ}
    (R : Ω → LearningReference refData H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : Ω → ℝ → ℝ) (failure e0 L delta clearance : ℝ)
    (ha : ∀ c, 0 < allowance c) (hm : MeasurableSet stream)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (hstart : ∀ ω ∈ stream, ‖(E.start.state ω).val-(R ω).start.val‖ ≤ e0)
    (he0 : 0 ≤ e0) (hL : 0 ≤ L) (hd : 0 ≤ delta)
    (hi_ : ∀ ω ∈ stream, IntervalIntegrable (mismatch ω) volume 0 H)
    (hb : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      pendingAt E H 0 ω t → (∫ s in (0 : ℝ)..(t : ℝ),mismatch ω s) ≤ delta)
    (drift : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), pendingAt E H 0 ω t →
      ∀ s, PhysicalMindState s → ‖s-(R ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s-
        learningForcing refData H.coe_nonneg (R ω).input (R ω).mode (R ω).path t‖ ≤
          L*‖s-(R ω).path t‖+mismatch ω t)
    (amplitude : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), pendingAt E H 0 ω t →
      ∀ s, PhysicalMindState s → ‖s-(R ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (hroom : 2*(e0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (modulus : Fin N → ℝ) (hmod : ∀ j, 0 ≤ modulus j)
    (reads : ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ), pendingAt E H 0 ω t →
      ∀ s, ∀ hs : PhysicalMindState s, ‖s-(R ω).path t‖ ≤ clearance → ∀ j,
      |E.mind.reads.guards false ⟨s,hs⟩ j-
        E.mind.reads.guards false ⟨(R ω).path t,(R ω).physical t⟩ j| ≤
          modulus j*‖s-(R ω).path t‖)
    (lo hi : ℝ) (w : Fin N) (hlo : 0 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ H)
    (before : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) lo, ∀ j,
      E.mind.reads.guards false ((R ω).realPath t) j+
        modulus j*(2*(e0+‖allowance‖+delta)*Real.exp (2*L*H)) < 0)
    (ready : ∀ ω ∈ stream,
      modulus w*(2*(e0+‖allowance‖+delta)*Real.exp (2*L*H)) <
        E.mind.reads.guards false ((R ω).realPath hi) w)
    (wrong : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) hi, ∀ j, j ≠ w →
      E.mind.reads.guards false ((R ω).realPath t) j+
        modulus j*(2*(e0+‖allowance‖+delta)*Real.exp (2*L*H)) < 0) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∃ t ∈ Ioo lo hi, E.supportRecord H false 0 ω=(t,Sum.inl w) := by
  obtain ⟨good,hgm,hsub,hp,hg⟩ := pending_event E H hH R
    (fun ω t ↦ pendingAt E H 0 ω t)
    (fun ω s t hst ht v i hv ↦ (show (s:ℝ) ≤ (t:ℝ) from hst).trans (ht v i hv))
    stream allowance loading mismatch failure e0 L delta clearance ha hm hmass
    hstart he0 hL hd hi_ hb drift amplitude hroom
  refine ⟨good,hgm,hsub,hp,?_⟩
  intro ω hω
  let S := ((E.supportHistory ω).native H false).search 0
  have err (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) (hpending : pendingAt E H 0 ω t) (j : Fin N) :
      |E.mind.reads.guards false ((E.supportHistory ω).realPath t) j-
        E.mind.reads.guards false ((R ω).realPath t) j| ≤
        modulus j*(2*(e0+‖allowance‖+delta)*Real.exp (2*L*H)) := by
    let tt : HorizonTime (H:ℝ) := ⟨t,ht⟩
    have hh := (hg ω hω).2 tt hpending
    have he := reads ω (hsub hω) tt hpending _
      ((E.supportHistory ω).realPath t).property hh.2.le j
    have hrp : (R ω).realPath t=⟨(R ω).path tt,(R ω).physical tt⟩ :=
      Subtype.ext (Set.IccExtend_val H.coe_nonneg (R ω).path tt)
    rw [hrp]
    exact he.trans (mul_le_mul_of_nonneg_left hh.1 (hmod j))
  have hr : ((E.supportHistory ω).native H false).release 0=0 := NativeSchedule.initial_release _
  obtain ⟨t,ht,hev⟩ := pending_first_window S w (by rw [hr]; exact hlo) hlh hhi
    (by
      intro t ht hpending j
      rw [hr] at ht
      have he := (abs_le.mp (err t ⟨ht.1,ht.2.le.trans (hlh.trans hhi)⟩ hpending j)).2
      have hh := before ω (hsub hω) t ⟨ht.1,ht.2.le⟩ j
      change E.mind.reads.guards false ((E.supportHistory ω).realPath t) j<0
      linarith)
    (by
      intro t ht hpending j hj
      rw [hr] at ht
      have he := (abs_le.mp (err t ⟨ht.1,ht.2.trans hhi⟩ hpending j)).2
      have hh := wrong ω (hsub hω) t ht j hj
      change E.mind.reads.guards false ((E.supportHistory ω).realPath t) j<0
      linarith)
    (by
      intro hpending
      have he := (abs_le.mp (err hi ⟨hlo.trans hlh,hhi⟩ hpending w)).1
      have hh := ready ω (hsub hω)
      change 0 ≤ E.mind.reads.guards false ((E.supportHistory ω).realPath hi) w
      linarith)
  have hpending : pendingAt E H 0 ω t := by
    intro s i hs
    have hp : (s,i)=(t,w) := Option.some.inj (hs.symm.trans hev)
    exact le_of_eq (congrArg Prod.fst hp).symm
  have hlt : lo<t := by
    by_contra hn
    have he := (abs_le.mp (err t ⟨hlo.trans ht.1,ht.2.trans hhi⟩ hpending w)).2
    have hh := before ω (hsub hω) t ⟨hlo.trans ht.1,le_of_not_gt hn⟩ w
    have hq := (S.attained t w hev).2.2
    change 0 ≤ E.mind.reads.guards false ((E.supportHistory ω).realPath t) w at hq
    linarith
  have htu : t<hi := by
    have hc := native_guard_contact S w hev (by
      intro j
      have hp0 : pendingAt E H 0 ω 0 := by
        intro s i hs
        have hh := (S.attained s i hs).1
        simpa only [hr] using hh
      have he := (abs_le.mp (err 0 ⟨le_rfl,hlo.trans (hlh.trans hhi)⟩ hp0 j)).2
      have hh := before ω (hsub hω) 0 ⟨le_rfl,hlo⟩ j
      rw [hr]
      change E.mind.reads.guards false ((E.supportHistory ω).realPath 0) j<0
      linarith)
    by_contra hn
    have heq : t=hi := le_antisymm ht.2 (le_of_not_gt hn)
    have he := (abs_le.mp (err t ⟨hlo.trans ht.1,ht.2.trans hhi⟩ hpending w)).1
    have hh := ready ω (hsub hω)
    have hcontact := hc.1
    change E.mind.reads.guards false ((E.supportHistory ω).realPath t) w=0 at hcontact
    rw [heq] at he hcontact
    linarith
  exact ⟨t,⟨hlt,htu⟩,(E.support_record_event_iff H false 0 ω t w).mpr hev⟩

end
end MindFormal.Logic.Reasoning
