import MindFormal.Chapters.Ch15.ContractCompletion.Comparison
import MindFormal.Run.ContractCompletion.ReflectedError
import MindFormal.Run.ComparisonRace
import MindFormal.Chapters.Ch11.ReachablePassage.Prefix
import MindFormal.Tools.ContractCompletion.Probability

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.ContractCompletion
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0}

/-- Full V, including a tie against an earlier-priority rival. Since this
is an actual release, the before-release search interval is empty. -/
theorem qualified_release_iff (ω : Ω) (k : ℕ) (r : ℝ) (w : Fin N)
    (hr : ((E.supportHistory ω).native H false).release k = r) (hrH : r ≤ H) :
    E.supportRecord H false k ω = (r,Sum.inl w) ↔
      E.mind.reads.outputs w = true ∧
      E.mind.reads.actionBar ≤ (E.supportHistory ω).reads.scores false
        ((E.supportHistory ω).realPath r) w ∧
      (∀ j, E.mind.reads.outputs j = true →
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) j ≤
          (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) w) ∧
      (∀ j, E.mind.reads.outputs j = true →
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) j =
          (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) w → w ≤ j) := by
  let R := E.supportHistory ω
  let S := (R.native H false).search k
  have guard (j : Fin N) : R.reads.guards false (R.realPath r) j =
      if E.mind.reads.outputs j then R.reads.scores false (R.realPath r) j-E.mind.reads.actionBar else -1 := rfl
  rw [E.support_record_event_iff]
  constructor
  · intro he
    have hq := (S.attained r w he).2.2
    rw [guard] at hq
    have hw : E.mind.reads.outputs w = true := by
      split_ifs at hq with h
      · exact h
      · norm_num at hq
    rw [ite_eq_left hw] at hq
    refine ⟨hw,by linarith,?_,?_⟩
    · intro j hj
      by_cases hbar : E.mind.reads.actionBar ≤ R.reads.scores false (R.realPath r) j
      · exact S.maximal r w he j (by rw [guard,ite_eq_left hj]; linarith)
      · linarith
    · intro j hj heq
      exact S.priority r w he j (by rw [guard,ite_eq_left hj,heq]; linarith) heq
  · rintro ⟨hw,hq,hm,hp⟩
    apply (native_event_iff S w).mpr
    refine ⟨hr.le,hrH,by rw [guard,ite_eq_left hw]; linarith,?_,?_,?_⟩
    · intro s hs hsr j
      rw [hr] at hs
      linarith
    · intro j hj
      rw [guard] at hj
      have hout : E.mind.reads.outputs j = true := by
        split_ifs at hj with h
        · exact h
        · norm_num at hj
      exact hm j hout
    · intro j hj heq
      rw [guard] at hj
      have hout : E.mind.reads.outputs j = true := by
        split_ifs at hj with h
        · exact h
        · norm_num at hj
      exact hp j hout heq

variable {B : OwnBox E H} {C : LoadComparison B} (R : OutputComparison C)

/-- Primitive reference margins for every earlier action, in whole first-hit
windows. No field asserts a native act or a release. The box quantifies over
all focus modes and all chronological return histories. -/
structure OutputPrefix (K : ℕ) where
  (lo hi : Ω → ℕ → ℝ)
  winner : Ω → ℕ → Fin N
  times : ∀ ω ∈ B.stream, ∀ k < K, 0 ≤ lo ω k ∧ lo ω k ≤ hi ω k ∧ hi ω k ≤ H
  fits : ∀ ω ∈ B.stream, ∀ k < K,
    Transactions.windowRelease (hi ω) (E.mind.pause false) k ≤ hi ω k
  outputs : ∀ ω ∈ B.stream, ∀ k < K, E.mind.reads.outputs (winner ω k) = true
  before : ∀ ω ∈ B.stream, ∀ k < K,
    ∀ t ∈ Ico (Transactions.windowRelease (lo ω) (E.mind.pause false) k) (lo ω k),
      ∀ j, E.mind.reads.outputs j = true → R.score t j+R.error t j < E.mind.reads.actionBar
  qualifies : ∀ ω ∈ B.stream, ∀ k < K,
    E.mind.reads.actionBar ≤ R.score (hi ω k) (winner ω k)-R.error (hi ω k) (winner ω k)
  dominates : ∀ ω ∈ B.stream, ∀ k < K, ∀ t ∈ Icc (lo ω k) (hi ω k),
    ∀ j, j ≠ winner ω k → E.mind.reads.outputs j = true →
      R.score t j+R.error t j < R.score t (winner ω k)-R.error t (winner ω k)

namespace OutputPrefix
variable {R} {K : ℕ} (P : OutputPrefix R K)

def restrict {L : ℕ} (hLK : L ≤ K) : OutputPrefix R L where
  lo := P.lo
  hi := P.hi
  winner := P.winner
  times := fun ω hω k hk ↦ P.times ω hω k (lt_of_lt_of_le hk hLK)
  fits := fun ω hω k hk ↦ P.fits ω hω k (lt_of_lt_of_le hk hLK)
  outputs := fun ω hω k hk ↦ P.outputs ω hω k (lt_of_lt_of_le hk hLK)
  before := fun ω hω k hk ↦ P.before ω hω k (lt_of_lt_of_le hk hLK)
  qualifies := fun ω hω k hk ↦ P.qualifies ω hω k (lt_of_lt_of_le hk hLK)
  dominates := fun ω hω k hk ↦ P.dominates ω hω k (lt_of_lt_of_le hk hLK)

theorem release_bounds (ω : Ω) (hω : ω ∈ B.stream)
    (he : ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      |(E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) i-
        R.score t i| ≤ R.error t i) :
    ((E.supportHistory ω).native H false).release K ∈
      Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
        (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K) := by
  let S := (E.supportHistory ω).native H false
  have hprefix : ∀ k ≤ K, S.release k ∈
      Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) k)
        (Transactions.windowRelease (P.hi ω) (E.mind.pause false) k) := by
    intro k
    induction k with
    | zero => intro _; simp [S,S.initial_release,Transactions.windowRelease]
    | succ k ih =>
      intro hk
      have hkK : k<K := by omega
      have hr := ih (by omega)
      have ht := P.times ω hω k hkK
      have hd : 0 ≤ Transactions.windowRelease (P.lo ω) (E.mind.pause false) k := by
        cases k with
        | zero => exact le_rfl
        | succ j =>
          exact add_nonneg (P.times ω hω j (by omega)).1
            (E.admission.pause_positive false).le
      obtain ⟨t,htime,hrecord⟩ := R.window (P.winner ω k) he ht.1 ht.2.1
        (hd.trans hr.1) (hr.2.trans (P.fits ω hω k hkK)) ht.2.2
        (P.outputs ω hω k hkK)
        (fun s _ hrs hsL j hj ↦ P.before ω hω k hkK s ⟨hr.1.trans hrs,hsL⟩ j hj)
        (P.qualifies ω hω k hkK)
        (fun s hs _ j hj hout ↦ P.dominates ω hω k hkK s hs j hj hout)
      have hn := (E.support_record_event_iff H false k ω t (P.winner ω k)).mp hrecord
      rw [S.next_release k t (P.winner ω k) hn]
      exact ⟨add_le_add htime.1 le_rfl,add_le_add htime.2 le_rfl⟩
  exact hprefix K le_rfl

end OutputPrefix

/-- The continuous-search alternative retains the whole first-event window,
including the final test, on the same coefficient event and failure bill. -/
theorem prefix_event (hH : H ≤ E.horizon) (K : ℕ) (P : OutputPrefix R (K+1)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (P.lo ω k) (P.hi ω k),
        E.supportRecord H false k ω = (t,Sum.inl (P.winner ω k)) := by
  obtain ⟨good,hgm,hsub,hmass,he⟩ := R.event hH
  refine ⟨good,hgm,hsub,hmass,?_⟩
  intro ω hω k hk
  have hkK : k<K+1 := by omega
  have hr := (P.restrict (show k ≤ K+1 by omega)).release_bounds ω (hsub hω) (he ω hω)
  have ht := P.times ω (hsub hω) k hkK
  have hd : 0 ≤ Transactions.windowRelease (P.lo ω) (E.mind.pause false) k := by
    cases k with
    | zero => exact le_rfl
    | succ j =>
      exact add_nonneg (P.times ω (hsub hω) j (by omega)).1
        (E.admission.pause_positive false).le
  exact R.window (P.winner ω k) (he ω hω) ht.1 ht.2.1 (hd.trans hr.1)
    (hr.2.trans (P.fits ω (hsub hω) k hkK)) ht.2.2 (P.outputs ω (hsub hω) k hkK)
    (fun s _ hrs hsL j hj ↦ P.before ω (hsub hω) k hkK s ⟨hr.1.trans hrs,hsL⟩ j hj)
    (P.qualifies ω (hsub hω) k hkK)
    (fun s hs _ j hj hout ↦ P.dominates ω (hsub hω) k hkK s hs j hj hout)

/-- Native two-sided probability transfer at the recursively derived release.
Dbar can be random. Its matching condition is imposed over the certified
release bracket; the tested range and branches belong to the comparison.
The one box bill includes input/preparation failure and every noisy coordinate.
All qualifications and rivals are checked on that same event. -/
theorem native_probability (hH : H ≤ E.horizon) (K : ℕ) (P : OutputPrefix R K)
    (a d : Fin N) (_had : a ≠ d) (ha : E.mind.reads.outputs a = true)
    (hd : E.mind.reads.outputs d = true)
    (Dbar : Ω → ℝ) (hD : Measurable Dbar) (ED : ℝ)
    (range : ∀ ω ∈ B.stream, ∀ r ∈
      Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
        (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K), r ∈ Icc (0:ℝ) H)
    (matched : ∀ ω ∈ B.stream, ∀ r ∈
      Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
        (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
      Dbar ω = R.score r a-R.score r d)
    (error : ∀ ω ∈ B.stream, ∀ r ∈
      Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
        (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
      R.error r a+R.error r d ≤ ED)
    (qualifies : ∀ ω ∈ B.stream, ∀ r ∈
      Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
        (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
      E.mind.reads.actionBar ≤ max (R.score r a-R.error r a) (R.score r d-R.error r d))
    (rivals : ∀ ω ∈ B.stream, ∀ r ∈
      Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
        (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
      ∀ j, j ≠ a → j ≠ d → E.mind.reads.outputs j = true →
        R.score r j+R.error r j < max (R.score r a-R.error r a) (R.score r d-R.error r d)) :
    max 0 (E.ground.μ.real {ω | ED < Dbar ω}-B.errorProbability) ≤
        E.ground.μ.real {ω | (E.supportRecord H false K ω).2 = Sum.inl a} ∧
      E.ground.μ.real {ω | (E.supportRecord H false K ω).2 = Sum.inl a} ≤
        min 1 (E.ground.μ.real {ω | -ED ≤ Dbar ω}+B.errorProbability) := by
  let := E.ground.probability
  obtain ⟨good,hgm,hsub,hmass,he⟩ := R.event hH
  have hactual : MeasurableSet {ω | (E.supportRecord H false K ω).2 = Sum.inl a} :=
    (E.support_record_measurable H false K).snd (measurableSet_singleton _)
  apply clipped_probability E.ground.μ good {ω | ED < Dbar ω}
    {ω | (E.supportRecord H false K ω).2 = Sum.inl a} {ω | -ED ≤ Dbar ω}
    hgm (measurableSet_lt measurable_const hD) hactual
    (measurableSet_le measurable_const hD) B.errorProbability hmass
  · rintro ω ⟨hω,hpos⟩
    change ED < Dbar ω at hpos
    let r := ((E.supportHistory ω).native H false).release K
    have hr := P.release_bounds ω (hsub hω) (he ω hω)
    have ht := range ω (hsub hω) r hr
    have hmatch := matched ω (hsub hω) r hr
    have herr := error ω (hsub hω) r hr
    have hq := qualifies ω (hsub hω) r hr
    have herrors := he ω hω r ht
    have hlead : (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) d <
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) a := by
      linarith [(abs_le.mp (herrors a)).1,(abs_le.mp (herrors d)).2]
    have hqa : E.mind.reads.actionBar ≤ (E.supportHistory ω).reads.scores false
        ((E.supportHistory ω).realPath r) a := by
      rcases le_max_iff.mp hq with hqa | hqd
      · linarith [(abs_le.mp (herrors a)).1]
      · linarith [(abs_le.mp (herrors d)).1]
    have hmax : max (R.score r a-R.error r a) (R.score r d-R.error r d) ≤
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) a := by
      apply max_le <;> linarith [(abs_le.mp (herrors a)).1,(abs_le.mp (herrors d)).1]
    have hrecord : E.supportRecord H false K ω = (r,Sum.inl a) := by
      apply (qualified_release_iff ω K r a rfl ht.2).mpr
      refine ⟨ha,hqa,?_,?_⟩
      · intro j hj
        by_cases hja : j=a
        · subst j; exact le_rfl
        by_cases hjd : j=d
        · subst j; exact hlead.le
        have hrv := rivals ω (hsub hω) r hr j hja hjd hj
        linarith [(abs_le.mp (herrors j)).2]
      · intro j hj heq
        by_contra hn
        have hja : j ≠ a := by intro h; subst j; exact hn le_rfl
        by_cases hjd : j=d
        · subst j; linarith
        have hrv := rivals ω (hsub hω) r hr j hja hjd hj
        linarith [(abs_le.mp (herrors j)).2]
    exact congrArg Prod.snd hrecord
  · rintro ω ⟨hω,haccept⟩
    let r := ((E.supportHistory ω).native H false).release K
    let S := ((E.supportHistory ω).native H false).search K
    have hr := P.release_bounds ω (hsub hω) (he ω hω)
    have ht := range ω (hsub hω) r hr
    have hq := qualifies ω (hsub hω) r hr
    have herrors := he ω hω r ht
    have hguard (i : Fin N) (hi : E.mind.reads.outputs i = true)
        (hq : E.mind.reads.actionBar ≤ R.score r i-R.error r i) :
        0 ≤ (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath r) i := by
      change 0 ≤ if E.mind.reads.outputs i then _ else -1
      rw [ite_eq_left hi]
      change 0 ≤ (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) i-
        E.mind.reads.actionBar
      linarith [(abs_le.mp (herrors i)).1]
    have hex : ∃ i : Fin N, 0 ≤ (E.supportHistory ω).reads.guards false
        ((E.supportHistory ω).realPath r) i := by
      rcases le_max_iff.mp hq with hqa | hqd
      · exact ⟨a,hguard a ha hqa⟩
      · exact ⟨d,hguard d hd hqd⟩
    obtain ⟨i,hi⟩ := hex
    obtain ⟨t,j,hh,htt⟩ := native_qualified_by S ⟨le_rfl,ht.2⟩ i hi
    have htime : t=r := le_antisymm htt (S.attained t j hh).1
    subst t
    have hrec := (E.support_record_event_iff H false K ω r j).mpr hh
    have hja : j=a := Sum.inl.inj ((congrArg Prod.snd hrec).symm.trans haccept)
    subst j
    have hmax : (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) d ≤
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) a := by
      by_cases hdq : 0 ≤ (E.supportHistory ω).reads.guards false
          ((E.supportHistory ω).realPath r) d
      · exact S.maximal r a hh d hdq
      · have haq := (S.attained r a hh).2.2
        change ¬0 ≤ (if E.mind.reads.outputs d then
          (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) d-
            E.mind.reads.actionBar else -1) at hdq
        change 0 ≤ (if E.mind.reads.outputs a then
          (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) a-
            E.mind.reads.actionBar else -1) at haq
        rw [ite_eq_left hd] at hdq
        rw [ite_eq_left ha] at haq
        linarith
    have hmatch := matched ω (hsub hω) r hr
    have herr := error ω (hsub hω) r hr
    change -ED ≤ Dbar ω
    linarith [(abs_le.mp (herrors a)).2,(abs_le.mp (herrors d)).1]

end
end MindFormal.ContractCompletion
