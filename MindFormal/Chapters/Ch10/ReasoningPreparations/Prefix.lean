import MindFormal.Chapters.Ch10.ReasoningPreparations.First
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Logic.Reasoning
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- A time-bin predicate on the original support record. It introduces no
record object and changes neither the native search nor its clock. -/
def inWindow (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (lo hi : ℕ → ℝ) (label : ℕ → Fin N) (ω : Ω) (k : ℕ) : Prop :=
  ∃ t ∈ Icc (lo k) (hi k), E.supportRecord H false k ω=(t,Sum.inl (label k))

/-- GI1.4--6's complete pending-prefix certificate with one uniform
full-calendar bill. Each comparison retains prior returns and covers its
carried past. Coefficient tests are conditional only on the already completed
prefix and the next act still pending. First-failure selection in the proof
uses the same uniform innovation event; it supplies no future agreement. -/
theorem pending_record_event (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (hH : H ≤ E.horizon) {refData : MindDriftData (Fin N) n T Λ}
    (K : ℕ) (lo hi : ℕ → ℝ) (label : ℕ → Fin N)
    (R : ℕ → Ω → LearningReference refData H)
    (stream : Set Ω) (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (mismatch : ℕ → Ω → ℝ → ℝ) (failure e0 L delta clearance : ℝ)
    (ha : ∀ c, 0 < allowance c) (hm : MeasurableSet stream)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (hstart : ∀ k ≤ K, ∀ ω ∈ stream, ‖(E.start.state ω).val-(R k ω).start.val‖ ≤ e0)
    (he0 : 0 ≤ e0) (hL : 0 ≤ L) (hd : 0 ≤ delta)
    (hint : ∀ k ≤ K, ∀ ω ∈ stream, IntervalIntegrable (mismatch k ω) volume 0 H)
    (hb : ∀ k ≤ K, ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      (∀ j<k, inWindow E H lo hi label ω j) → pendingAt E H k ω t →
      (∫ s in (0 : ℝ)..(t : ℝ),mismatch k ω s) ≤ delta)
    (drift : ∀ k ≤ K, ∀ ω ∈ stream,
      (∀ j<k, inWindow E H lo hi label ω j) →
      ∀ t : HorizonTime (H : ℝ), pendingAt E H k ω t →
      ∀ s, PhysicalMindState s → ‖s-(R k ω).path t‖ ≤ clearance →
      ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
          ((E.supportHistory ω).pulse t) s-
        learningForcing refData H.coe_nonneg (R k ω).input (R k ω).mode (R k ω).path t‖ ≤
          L*‖s-(R k ω).path t‖+mismatch k ω t)
    (amplitude : ∀ k ≤ K, ∀ ω ∈ stream,
      (∀ j<k, inWindow E H lo hi label ω j) →
      ∀ t : HorizonTime (H : ℝ), pendingAt E H k ω t →
      ∀ s, PhysicalMindState s → ‖s-(R k ω).path t‖ ≤ clearance → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,
        (E.supportHistory ω).pulse t) c j)^2 ≤ loading c^2)
    (hroom : 2*(e0+‖allowance‖+delta)*Real.exp (2*L*H) < clearance)
    (modulus : Fin N → ℝ) (hmod : ∀ j, 0 ≤ modulus j)
    (reads : ∀ k ≤ K, ∀ ω ∈ stream, ∀ t : HorizonTime (H : ℝ),
      ∀ s, ∀ hs : PhysicalMindState s, ‖s-(R k ω).path t‖ ≤ clearance → ∀ j,
      |E.mind.reads.guards false ⟨s,hs⟩ j-
        E.mind.reads.guards false ⟨(R k ω).path t,(R k ω).physical t⟩ j| ≤
          modulus j*‖s-(R k ω).path t‖)
    (times : ∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ H)
    (releases : ∀ k ≤ K, Transactions.windowRelease hi (E.mind.pause false) k ≤ lo k)
    (before : ∀ k ≤ K, ∀ ω ∈ stream,
      ∀ t ∈ Ico (Transactions.windowRelease lo (E.mind.pause false) k) (lo k), ∀ j,
      E.mind.reads.guards false ((R k ω).realPath t) j+
        modulus j*(2*(e0+‖allowance‖+delta)*Real.exp (2*L*H)) < 0)
    (ready : ∀ k ≤ K, ∀ ω ∈ stream,
      modulus (label k)*(2*(e0+‖allowance‖+delta)*Real.exp (2*L*H)) ≤
        E.mind.reads.guards false ((R k ω).realPath (hi k)) (label k))
    (wrong : ∀ k ≤ K, ∀ ω ∈ stream,
      ∀ t ∈ Icc (Transactions.windowRelease lo (E.mind.pause false) k) (hi k),
      ∀ j, j ≠ label k → E.mind.reads.guards false ((R k ω).realPath t) j+
        modulus j*(2*(e0+‖allowance‖+delta)*Real.exp (2*L*H)) < 0) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k ≤ K, inWindow E H lo hi label ω k := by
  classical
  let bad (ω : Ω) := ∃ k, k≤K ∧ ¬inWindow E H lo hi label ω k
  let first (ω : Ω) : ℕ := if h:bad ω then Nat.find h else 0
  have hk (ω : Ω) : first ω ≤ K := by
    dsimp [first]
    split_ifs with h
    · exact (Nat.find_spec h).1
    · exact Nat.zero_le _
  let active (ω : Ω) (t : HorizonTime (H:ℝ)) :=
    (∀ j<first ω, inWindow E H lo hi label ω j) ∧ pendingAt E H (first ω) ω t
  obtain ⟨good,hgm,hsub,hp,hg⟩ := pending_event E H hH (fun ω ↦ R (first ω) ω)
    active (by
      intro ω s t hst ht
      exact ⟨ht.1,fun v i hv ↦ (show (s:ℝ)≤(t:ℝ) from hst).trans (ht.2 v i hv)⟩)
    stream allowance loading (fun ω ↦ mismatch (first ω) ω) failure e0 L delta clearance
    ha hm hmass (fun ω hω ↦ hstart _ (hk ω) ω hω) he0 hL hd
    (fun ω hω ↦ hint _ (hk ω) ω hω) (fun ω hω t ht ↦ hb _ (hk ω) ω hω t ht.1 ht.2)
    (fun ω hω t ht ↦ drift _ (hk ω) ω hω ht.1 t ht.2)
    (fun ω hω t ht ↦ amplitude _ (hk ω) ω hω ht.1 t ht.2) hroom
  refine ⟨good,hgm,hsub,hp,?_⟩
  intro ω hω
  by_contra hfail
  have hbad : bad ω := by
    push Not at hfail
    exact hfail
  have hfirst : first ω=Nat.find hbad := dite_eq_left hbad
  have hprev : ∀ j<first ω, inWindow E H lo hi label ω j := by
    intro j hj
    rw [hfirst] at hj
    have hn := Nat.find_min hbad hj
    by_contra hh
    exact hn ⟨(hj.le.trans (Nat.find_spec hbad).1),hh⟩
  let k := first ω
  let S := (E.supportHistory ω).native H false
  have hr : S.release k ∈ Icc (Transactions.windowRelease lo (E.mind.pause false) k)
      (Transactions.windowRelease hi (E.mind.pause false) k) := by
    cases he:k with
    | zero => simp [S.initial_release,Transactions.windowRelease]
    | succ j =>
      obtain ⟨t,ht,hh⟩ := hprev j (by change j<k; rw [he]; omega)
      have hv := (E.support_record_event_iff H false j ω t (label j)).mp hh
      rw [S.next_release j t (label j) hv]
      change lo j+E.mind.pause false ≤ t+E.mind.pause false ∧
        t+E.mind.pause false ≤ hi j+E.mind.pause false
      constructor <;> linarith [ht.1,ht.2]
  have hr0 : 0 ≤ S.release k := by
    have hz : 0 ≤ Transactions.windowRelease lo (E.mind.pause false) k := by
      cases he:k with
      | zero => exact le_rfl
      | succ j =>
        exact add_nonneg (times j (by have := hk ω; change k≤K at this; omega)).1
          (E.admission.pause_positive false).le
    exact hz.trans hr.1
  have err (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) (hpending : pendingAt E H k ω t) (j : Fin N) :
      |E.mind.reads.guards false ((E.supportHistory ω).realPath t) j-
        E.mind.reads.guards false ((R k ω).realPath t) j| ≤
        modulus j*(2*(e0+‖allowance‖+delta)*Real.exp (2*L*H)) := by
    let tt : HorizonTime (H:ℝ) := ⟨t,ht⟩
    have hh := (hg ω hω).2 tt ⟨hprev,hpending⟩
    have he := reads k (hk ω) ω (hsub hω) tt _
      ((E.supportHistory ω).realPath t).property hh.2.le j
    have hrp : (R k ω).realPath t=⟨(R k ω).path tt,(R k ω).physical tt⟩ :=
      Subtype.ext (Set.IccExtend_val H.coe_nonneg (R k ω).path tt)
    rw [hrp]
    exact he.trans (mul_le_mul_of_nonneg_left hh.1 (hmod j))
  obtain ⟨t,ht,hev⟩ := pending_first_window (S.search k) (label k)
    (hr.2.trans (releases k (hk ω))) (times k (hk ω)).2.1 (times k (hk ω)).2.2
    (by
      intro t ht hpending j
      have he := (abs_le.mp (err t ⟨hr0.trans ht.1,
        ht.2.le.trans ((times k (hk ω)).2.1.trans (times k (hk ω)).2.2)⟩ hpending j)).2
      have hh := before k (hk ω) ω (hsub hω) t ⟨hr.1.trans ht.1,ht.2⟩ j
      change E.mind.reads.guards false ((E.supportHistory ω).realPath t) j<0
      linarith)
    (by
      intro t ht hpending j hj
      have he := (abs_le.mp (err t ⟨hr0.trans ht.1,ht.2.trans (times k (hk ω)).2.2⟩ hpending j)).2
      have hh := wrong k (hk ω) ω (hsub hω) t ⟨hr.1.trans ht.1,ht.2⟩ j hj
      change E.mind.reads.guards false ((E.supportHistory ω).realPath t) j<0
      linarith)
    (by
      intro hpending
      have he := (abs_le.mp (err (hi k)
        ⟨(times k (hk ω)).1.trans (times k (hk ω)).2.1,(times k (hk ω)).2.2⟩ hpending (label k))).1
      have hh := ready k (hk ω) ω (hsub hω)
      change 0 ≤ E.mind.reads.guards false ((E.supportHistory ω).realPath (hi k)) (label k)
      linarith)
  have hhit : inWindow E H lo hi label ω (first ω) :=
    ⟨t,ht,(E.support_record_event_iff H false k ω t (label k)).mpr hev⟩
  exact (Nat.find_spec hbad).2 (hfirst ▸ hhit)

end
end MindFormal.Logic.Reasoning
