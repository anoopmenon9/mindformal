import MindFormal.Chapters.Ch12.ReachableReports
import MindFormal.Chapters.Ch12.Judgment
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The numerical band can contain several eligible reports. This lemma
uses the original first search, retaining its actual release and priority. -/
theorem report_band_of_score_bounds
    (G : PhysicalGlobalData N n T Λ) (H : ℝ≥0) (k : ℕ)
    (score error : ℝ → Fin N → ℝ) (band : Set (Fin N)) (w : Fin N)
    {L U : ℝ} (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H)
    (release : (G.native H false).release k ∈ Icc (0 : ℝ) U)
    (reads : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
      |G.reads.scores false (G.realPath t) j-score t j| ≤ error t j)
    (before : ∀ t ∈ Ico (0 : ℝ) L, (G.native H false).release k ≤ t →
      ∀ j, G.reads.outputs j=true → score t j+error t j < G.reads.actionBar)
    (hw : G.reads.outputs w=true)
    (qualifies : G.reads.actionBar ≤ score U w-error U w)
    (outside : ∀ t ∈ Icc L U, ∀ j, G.reads.outputs j=true → j ∉ band →
      score t j+error t j < G.reads.actionBar ∨
      ∃ i ∈ band, G.reads.outputs i=true ∧ score t j+error t j < score t i-error t i) :
    ∃ t ∈ Icc L U, ∃ j ∈ band, ((G.native H false).search k).event=some (t,j) := by
  let S := (G.native H false).search k
  have guard (t) (j) : G.reads.guards false (G.realPath t) j =
      if G.reads.outputs j then G.reads.scores false (G.realPath t) j-G.reads.actionBar else -1 := rfl
  have qualified : 0 ≤ G.reads.guards false (G.realPath U) w := by
    rw [guard,ite_eq_left hw]
    linarith [(abs_le.mp (reads U ⟨hL.trans hLU,hU⟩ w)).1]
  cases he : S.event with
  | none => exact False.elim ((not_lt_of_ge qualified) (S.deferred he U ⟨release.2,hU⟩ w))
  | some e =>
    obtain ⟨hr,hh,hq⟩ := S.attained e.1 e.2 he
    have lower : L ≤ e.1 := by
      by_contra h
      have hb := before e.1 ⟨release.1.trans hr,not_le.mp h⟩ hr e.2
      rw [guard] at hq
      split_ifs at hq with hj
      · linarith [hb hj,(abs_le.mp (reads e.1 ⟨release.1.trans hr,hh⟩ e.2)).2]
      · norm_num at hq
    have upper : e.1 ≤ U := by
      by_contra h
      exact (not_lt_of_ge qualified) (S.earliest e.1 e.2 he U release.2 (not_le.mp h) w)
    have output : G.reads.outputs e.2=true := by
      rw [guard] at hq
      split_ifs at hq with hj
      · exact hj
      · norm_num at hq
    have member : e.2 ∈ band := by
      by_contra hn
      have hscore := (abs_le.mp (reads e.1 ⟨release.1.trans hr,hh⟩ e.2)).2
      rw [guard,ite_eq_left output] at hq
      rcases outside e.1 ⟨lower,upper⟩ e.2 output hn with h | ⟨i,_,hi,hs⟩
      · linarith
      · have hiscore := (abs_le.mp (reads e.1 ⟨release.1.trans hr,hh⟩ i)).1
        have hqi : 0 ≤ G.reads.guards false (G.realPath e.1) i := by
          rw [guard,ite_eq_left hi]; linarith
        linarith [S.maximal e.1 e.2 he i hqi]
    exact ⟨e.1,⟨lower,upper⟩,e.2,member,rfl⟩


/-- PF1.7 native report, derived from complete moving reachable-history
coefficient and load controls with independently paid cardinal/timing conditions. -/
theorem reachable_report_transfer
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (stream : Set Ω) (hstream : MeasurableSet stream) (failure : ℝ)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (X Xr rw rv KW Kv bx bW bv lam : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b a, allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv)
    (htrace : X ≤ Xr)
    (htrace0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hrate : ∀ l, E.mind.drift.rate l ≤ lam) (hKW : 0 ≤ KW) (hKv : 0 ≤ Kv)
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw) (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (cells : ℕ) (cut : ℕ → ℝ) (ordered : Monotone cut) (first : cut 0=0) (last : cut cells=H)
    (load loadError : ℕ → Fin N → ℝ) (hload : ∀ k i, 0 ≤ load k i)
    (start startError : Fin N → ℝ)
    (hinitial : ∀ ω ∈ stream, ∀ i, |mindActivity (E.start.state ω).val i-start i| ≤ startError i)
    (support : ∀ ω ∈ stream, ∀ k < cells, ∀ t ∈ Ioo (cut k) (cut (k+1)),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-load k i| ≤ loadError k i)
    (slot : Ω → ℕ) (on w : Fin N) (band : Set (Fin N)) (ell : Fin N → ℝ)
    (score scoreError : ℝ → Fin N → ℝ) (L U χ d low high π : ℝ)
    (hχ : 0 < χ) (hL : 0 ≤ L) (hLU : L ≤ U) (hU : U ≤ H)
    (read : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s : PhysicalState N n T Λ,
      InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ j,
      |E.mind.reads.output (physicalReadState j s)-score t j| ≤ scoreError t j)
    (release : ∀ ω ∈ stream, ((E.supportHistory ω).native H false).release (slot ω) ∈ Icc (0 : ℝ) U)
    (before : ∀ ω ∈ stream, ∀ t ∈ Ico (0 : ℝ) L,
      ((E.supportHistory ω).native H false).release (slot ω) ≤ t → ∀ j,
      E.mind.reads.outputs j=true → score t j+scoreError t j < E.mind.reads.actionBar)
    (hw : E.mind.reads.outputs w=true)
    (qualifies : E.mind.reads.actionBar ≤ score U w-scoreError U w)
    (outside : ∀ t ∈ Icc L U, ∀ j, E.mind.reads.outputs j=true → j ∉ band →
      score t j+scoreError t j < E.mind.reads.actionBar ∨
      ∃ i ∈ band, E.mind.reads.outputs i=true ∧ score t j+scoreError t j < score t i-scoreError t i)
    (bridge : ∀ ω ∈ stream, ∀ t ∈ Icc L U, ∀ j ∈ band,
      E.supportRecord H false (slot ω) ω=(t,Sum.inl j) →
      |ell j-(E.supportHistory ω).x t on/χ| ≤ d)
    (low_bound : ∀ t ∈ Icc L U, low ≤
      (piecewiseComparison E.mind.activity.ν (start on) cut
        (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on) cells t -
       (Real.exp (-E.mind.activity.ν*t)*startError on+
        ∑ k ∈ Finset.range cells, comparisonWeight E.mind.activity.ν t (cut k) (cut (k+1))*
          comparisonTargetError E.mind.activity.σ (load k) (loadError k) on+
        2*allowance (.inr (.inl on))))/χ)
    (high_bound : ∀ t ∈ Icc L U,
      (piecewiseComparison E.mind.activity.ν (start on) cut
        (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on) cells t +
       (Real.exp (-E.mind.activity.ν*t)*startError on+
        ∑ k ∈ Finset.range cells, comparisonWeight E.mind.activity.ν t (cut k) (cut (k+1))*
          comparisonTargetError E.mind.activity.σ (load k) (loadError k) on+
        2*allowance (.inr (.inl on))))/χ ≤ high)
    (labels : ∀ j ∈ band, ell j ∈ Icc (0 : ℝ) 1) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
      (∀ t ∈ Icc (0 : ℝ) H,
        |(E.supportHistory ω).x t on-piecewiseComparison E.mind.activity.ν (start on) cut
          (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on) cells t| ≤
        Real.exp (-E.mind.activity.ν*t)*startError on+
          (∑ k ∈ Finset.range cells, comparisonWeight E.mind.activity.ν t (cut k) (cut (k+1))*
            comparisonTargetError E.mind.activity.σ (load k) (loadError k) on)+
          2*allowance (.inr (.inl on))) ∧
      ∃ t ∈ Icc L U, ∃ j ∈ band,
        E.supportRecord H false (slot ω) ω=(t,Sum.inl j) ∧
        max 0 (low-d) ≤ ell j ∧ ell j ≤ min 1 (high+d) ∧
        (π < max 0 (low-d) → π < ell j) ∧
        (min 1 (high+d) < π → ell j < π) := by
  obtain ⟨good,hm,hs,hp,hbox⟩ := reachable_report_box E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex
  refine ⟨good,hm,hs,hp,?_⟩
  intro ω hω
  let G := E.supportHistory ω
  have hcell (k : ℕ) (hk : k < cells) (t : ℝ) (ht : t ∈ Ioo (cut k) (cut (k+1))) :
      |G.target on t-normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on| ≤
      comparisonTargetError E.mind.activity.σ (load k) (loadError k) on := by
    have htH : t ∈ Icc (0 : ℝ) H :=
      ⟨(first ▸ ordered (Nat.zero_le k)).trans ht.1.le,
        ht.2.le.trans (last ▸ ordered (Nat.succ_le_of_lt hk))⟩
    apply comparison_target_bound E.mind.activity.σ_pos _ (load k) (loadError k)
      (fun _ ↦ G.data.transform.nonneg _) (hload k)
    exact support ω (hs hω) k hk t ht _ (hbox ω hω t htH).1 _ (G.pulse_mem t)
  have activity (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      |G.x t on-piecewiseComparison E.mind.activity.ν (start on) cut
        (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on) cells t| ≤
      Real.exp (-E.mind.activity.ν*t)*startError on+
        (∑ k ∈ Finset.range cells, comparisonWeight E.mind.activity.ν t (cut k) (cut (k+1))*
          comparisonTargetError E.mind.activity.σ (load k) (loadError k) on)+
        2*allowance (.inr (.inl on)) := by
    have hinit : |mindActivity (G.state 0) on-start on| ≤ startError on := by
      rw [physicalGlobal_state_zero]; exact hinitial ω (hs hω) on
    have hc := piecewiseComparison_error E.mind.activity.ν_pos ht cut cells ordered first last
      (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on)
      (fun k ↦ comparisonTargetError E.mind.activity.σ (load k) (loadError k) on)
      (G.target_integrable on H.coe_nonneg)
      hinit hcell
    have hn := G.activity_near_targetConv on
      (fun s hst ↦ (hbox ω hω s hst).2 (.inr (.inl on))) t ht
    have triangle := (abs_sub_le (G.x t on) (G.targetConv on t)
      (piecewiseComparison E.mind.activity.ν (start on) cut
        (fun k ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (load k) on) cells t)).trans
      (add_le_add hn hc)
    linarith
  refine ⟨activity,?_⟩
  obtain ⟨t,ht,j,hj,he⟩ := report_band_of_score_bounds G H (slot ω) score scoreError band w
    hL hLU hU (release ω (hs hω))
    (fun t hst j ↦ read ω (hs hω) t hst (G.realPath t) (hbox ω hω t hst).1 j)
    (before ω (hs hω)) hw qualifies outside
  have record := (E.support_record_event_iff H false (slot ω) ω t j).mpr he
  have interval := Judgment.read_of_enclosure hχ (activity t ⟨hL.trans ht.1,ht.2.trans hU⟩)
  have lower := low_bound t ht
  have upper := high_bound t ht
  rw [sub_div] at lower
  rw [add_div] at upper
  have report := abs_le.mp (bridge ω (hs hω) t ht j hj record)
  have bounds := abs_le.mp interval
  have hl : max 0 (low-d) ≤ ell j := max_le (labels j hj).1 (by linarith)
  have hu : ell j ≤ min 1 (high+d) := le_min (labels j hj).2 (by linarith)
  exact ⟨t,ht,j,hj,record,hl,hu,fun h ↦ h.trans_le hl,fun h ↦ hu.trans_lt h⟩

end
end MindFormal
