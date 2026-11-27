import MindFormal.Chapters.Ch07.ActRace
import MindFormal.Chapters.Ch07Concepts.FiniteProtocols
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Complete native opportunities and selected elapsed-time reads for LI1--LI4.
All searches below are the existing physical run's searches, including their
actual release and return records. No new event or certificate interface. -/
namespace MindFormal.PracticeSequence
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def score (G : PhysicalGlobalData N n T Λ) (t : ℝ) (i : Fin N) : ℝ :=
  G.reads.scores false (G.realPath t) i

def wait (G : PhysicalGlobalData N n T Λ) (H : ℝ) (k : ℕ) : ℝ :=
  (((G.native H false).search k).event.map Prod.fst).getD 0 - (G.native H false).release k

theorem guard_eq (G : PhysicalGlobalData N n T Λ) (t : ℝ) (j : Fin N) :
    G.reads.guards false (G.realPath t) j =
      if G.reads.outputs j then score G t j-G.reads.actionBar else -1 := by
  simp only [PhysicalNativeReads.guards,PhysicalNativeReads.scores,ContinuousMap.coe_mk,
    Bool.false_eq_true,ite_false,score]

theorem by_budget (G : PhysicalGlobalData N n T Λ) (H : ℝ) (k : ℕ) (i : Fin N)
    {b : ℝ} (hb : 0 ≤ b) (hH : (G.native H false).release k+b ≤ H)
    (hout : G.reads.outputs i=true)
    (qualify : G.reads.actionBar ≤ score G ((G.native H false).release k+b) i)
    (rivals : ∀ t ∈ Icc ((G.native H false).release k)
      ((G.native H false).release k+b), ∀ j, j ≠ i → G.reads.outputs j=true →
      score G t j < score G t i) :
    (∃ t, ((G.native H false).search k).event=some (t,i) ∧
      t ∈ Icc ((G.native H false).release k) ((G.native H false).release k+b)) ∧
    wait G H k ≤ b := by
  let S := (G.native H false).search k
  have hq : 0 ≤ G.reads.guards false (G.realPath ((G.native H false).release k+b)) i := by
    rw [guard_eq,ite_eq_left hout]; linarith
  obtain ⟨t,j,he,ht⟩ := native_qualified_by S ⟨by linarith,hH⟩ i hq
  have ha := S.attained t j he
  have hj : j=i := by
    by_contra hn
    have houtj : G.reads.outputs j=true := by
      by_contra hn
      have := ha.2.2
      rw [guard_eq,ite_eq_right hn] at this
      norm_num at this
    have hsj : G.reads.actionBar ≤ score G t j := by
      have := ha.2.2
      rw [guard_eq,ite_eq_left houtj] at this
      linarith
    have hlt := rivals t ⟨ha.1,ht⟩ j hn houtj
    have hqi : 0 ≤ G.reads.guards false (G.realPath t) i := by
      rw [guard_eq,ite_eq_left hout]; linarith
    have hmax := S.maximal t j he i hqi
    change score G t i ≤ score G t j at hmax
    linarith
  subst j
  refine ⟨⟨t,he,ha.1,ht⟩,?_⟩
  change ((S.event.map Prod.fst).getD 0)-_ ≤ b
  rw [he]
  simpa using (sub_le_iff_le_add.mpr (by linarith : t ≤ b+(G.native H false).release k))

theorem exact_wait (G : PhysicalGlobalData N n T Λ) (H : ℝ) (k : ℕ) (i : Fin N)
    {d : ℝ} (hd : 0 ≤ d) (hH : (G.native H false).release k+d ≤ H)
    (hout : G.reads.outputs i=true)
    (qualify : G.reads.actionBar ≤ score G ((G.native H false).release k+d) i)
    (before : ∀ t ∈ Ico ((G.native H false).release k)
      ((G.native H false).release k+d), ∀ j, G.reads.outputs j=true → score G t j<G.reads.actionBar)
    (rivals : ∀ j, j ≠ i → G.reads.outputs j=true →
      score G ((G.native H false).release k+d) j < score G ((G.native H false).release k+d) i) :
    ((G.native H false).search k).event=some ((G.native H false).release k+d,i) ∧
    wait G H k=d := by
  have he : ((G.native H false).search k).event=some ((G.native H false).release k+d,i) := by
    apply (native_event_iff _ i).mpr
    refine ⟨by linarith,hH,?_,?_,?_,?_⟩
    · rw [guard_eq,ite_eq_left hout]; linarith
    · intro t ht htd j
      rw [guard_eq]
      split_ifs with hj
      · linarith [before t ⟨ht,htd⟩ j hj]
      · norm_num
    · intro j hj
      by_cases hji : j=i
      · subst j; exact le_rfl
      have ho : G.reads.outputs j=true := by
        by_contra hn
        rw [guard_eq,ite_eq_right hn] at hj
        norm_num at hj
      exact (rivals j hji ho).le
    · intro j hj heq
      by_cases hji : j=i
      · subst j; exact le_rfl
      have ho : G.reads.outputs j=true := by
        by_contra hn
        rw [guard_eq,ite_eq_right hn] at hj
        norm_num at hj
      exact False.elim ((rivals j hji ho).ne heq)
  refine ⟨he,?_⟩
  simp [wait,he]

/-- Each counted interval is its own actual eligible wait. Different release
records are retained, and every competitor is compared on that arm's interval. -/
theorem comparison {K : ℕ} (slow fast : PhysicalGlobalData N n T Λ) (H : ℝ)
    (slot : Fin K → ℕ) (label : Fin K → Fin N) (weight d b : Fin K → ℝ)
    (hw : ∀ q, 0 ≤ weight q) (hb : ∀ q, 0 ≤ b q) (hbd : ∀ q, b q ≤ d q)
    (hHs : ∀ q, (slow.native H false).release (slot q)+d q ≤ H)
    (hHf : ∀ q, (fast.native H false).release (slot q)+b q ≤ H)
    (hos : ∀ q, slow.reads.outputs (label q)=true)
    (hof : ∀ q, fast.reads.outputs (label q)=true)
    (qs : ∀ q, slow.reads.actionBar ≤ score slow ((slow.native H false).release (slot q)+d q) (label q))
    (qf : ∀ q, fast.reads.actionBar ≤ score fast ((fast.native H false).release (slot q)+b q) (label q))
    (before : ∀ q, ∀ t ∈ Ico ((slow.native H false).release (slot q))
      ((slow.native H false).release (slot q)+d q), ∀ j,
      slow.reads.outputs j=true → score slow t j<slow.reads.actionBar)
    (rs : ∀ q j, j ≠ label q → slow.reads.outputs j=true →
      score slow ((slow.native H false).release (slot q)+d q) j <
      score slow ((slow.native H false).release (slot q)+d q) (label q))
    (rf : ∀ q, ∀ t ∈ Icc ((fast.native H false).release (slot q))
      ((fast.native H false).release (slot q)+b q), ∀ j, j ≠ label q → fast.reads.outputs j=true →
      score fast t j<score fast t (label q)) :
    (∀ q, ((slow.native H false).search (slot q)).event=
      some ((slow.native H false).release (slot q)+d q,label q)) ∧
    (∀ q, ∃ t, ((fast.native H false).search (slot q)).event=some (t,label q) ∧
      t ∈ Icc ((fast.native H false).release (slot q)) ((fast.native H false).release (slot q)+b q)) ∧
    (∑ q, weight q*wait fast H (slot q)) ≤ ∑ q, weight q*wait slow H (slot q) ∧
    ((∑ q, weight q*b q)<∑ q, weight q*d q →
      (∑ q, weight q*wait fast H (slot q))<∑ q, weight q*wait slow H (slot q)) := by
  have hs q := exact_wait slow H (slot q) (label q) ((hb q).trans (hbd q))
    (hHs q) (hos q) (qs q) (before q) (rs q)
  have hf q := by_budget fast H (slot q) (label q) (hb q) (hHf q) (hof q) (qf q) (rf q)
  have hfbound : (∑ q, weight q*wait fast H (slot q)) ≤ ∑ q, weight q*b q :=
    Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hf q).2 (hw q)
  have hslow : (∑ q, weight q*wait slow H (slot q)) = ∑ q, weight q*d q := by
    simp only [(hs _).2]
  refine ⟨fun q ↦ (hs q).1,fun q ↦ (hf q).1,?_,?_⟩
  · rw [hslow]
    exact hfbound.trans (Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hbd q) (hw q))
  · intro h; rw [hslow]; exact hfbound.trans_lt h

/-- Source windows on any actual physical run. The complete output scores,
not a stored relation or a prescribed event, enter the test. -/
theorem windows (G : PhysicalGlobalData N n T Λ) (H : ℝ) {K : ℕ}
    (label : Fin K → Fin N) (center radius phase : Fin K → ℝ)
    (hr : ∀ q, 0 ≤ radius q)
    (hl : ∀ q, 0 ≤ center q-radius q) (hH : ∀ q, center q+radius q ≤ H)
    (hout : ∀ q, G.reads.outputs (label q)=true)
    (before : ∀ q t, phase q ≤ t → t < center q-radius q →
      ∀ j, G.reads.outputs j=true → score G t j < G.reads.actionBar)
    (winner : ∀ q, G.reads.actionBar ≤ score G (center q+radius q) (label q))
    (rivals : ∀ q, ∀ t ∈ Icc (center q-radius q) (center q+radius q), ∀ j,
      j ≠ label q → G.reads.outputs j=true → G.reads.actionBar ≤ score G t j →
      score G t j ≤ score G t (label q) ∧ (score G t j=score G t (label q) → label q ≤ j))
    (initial : ∀ h : 0<K, phase ⟨0,h⟩ ≤ 0)
    (next : ∀ (q : Fin K) (h : q.val+1<K),
      phase ⟨q.val+1,h⟩ ≤ center q-radius q+G.pause false ∧
      center q+radius q+G.pause false ≤ center ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩) :
    ∀ q, ∃ t, ((G.native H false).search q.val).event=some (t,label q) ∧
      |t-center q| ≤ radius q := by
  let S := G.native H false
  have step (q : Fin K) (hrel : phase q ≤ S.release q.val ∧ S.release q.val ≤ center q+radius q) :
      ∃ t, (S.search q.val).event=some (t,label q) ∧
        t ∈ Icc (center q-radius q) (center q+radius q) := by
    have hq : 0 ≤ G.reads.guards false (G.realPath (center q+radius q)) (label q) := by
      rw [guard_eq,ite_eq_left (hout q)]; linarith [winner q]
    obtain ⟨t,j,he,htu⟩ := native_qualified_by (S.search q.val) ⟨hrel.2,hH q⟩ (label q) hq
    have ha := (S.search q.val).attained t j he
    have hoj : G.reads.outputs j=true := by
      by_contra hn
      have h := ha.2.2
      rw [guard_eq,ite_eq_right hn] at h
      norm_num at h
    have hjq : G.reads.actionBar ≤ score G t j := by
      have h := ha.2.2
      rw [guard_eq,ite_eq_left hoj] at h
      linarith
    have htl : center q-radius q ≤ t := by
      by_contra hn
      linarith [before q t (hrel.1.trans ha.1) (lt_of_not_ge hn) j hoj]
    have hj : j=label q := by
      by_contra hn
      have hs := rivals q t ⟨htl,htu⟩ j hn hoj hjq
      have hiq : 0 ≤ G.reads.guards false (G.realPath t) (label q) := by
        rw [guard_eq,ite_eq_left (hout q)]; linarith
      have hm := (S.search q.val).maximal t j he (label q) hiq
      change score G t (label q) ≤ score G t j at hm
      have heq : score G t (label q)=score G t j := le_antisymm hm hs.1
      have hp := (S.search q.val).priority t j he (label q) hiq heq
      exact hn (le_antisymm hp (hs.2 heq.symm))
    exact ⟨t,hj ▸ he,htl,htu⟩
  have rel : ∀ k (hk : k<K), phase ⟨k,hk⟩ ≤ S.release k ∧
      S.release k ≤ center ⟨k,hk⟩+radius ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [S.initial_release]
      exact ⟨initial hk,by linarith [hl ⟨0,hk⟩,hr ⟨0,hk⟩]⟩
    | succ k ih =>
      intro hk
      have hk' : k<K := by omega
      obtain ⟨t,he,ht⟩ := step ⟨k,hk'⟩ (ih hk')
      rw [S.next_release k t (label ⟨k,hk'⟩) he]
      have hn := next ⟨k,hk'⟩ hk
      constructor <;> linarith [ht.1,ht.2,hn.1,hn.2]
  intro q
  obtain ⟨t,he,ht⟩ := step q (rel q.val q.isLt)
  exact ⟨t,he,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*}
  [Fintype J]

/-- Raw full-score windows construct the existing margins. All releases after
the first are derived from preceding actual acts and V's refractory rule. -/
theorem records (C : StateLearning Ω N n T Λ J) (hC : C.Contained) (hu : C.control.εu=0)
    {K : ℕ} (label : Ω → Fin K → Fin N) (center : Ω → Fin K → ℝ)
    (radius phase : Fin K → ℝ) (hr : ∀ q, 0 ≤ radius q) (hp : ∀ q, 0 ≤ phase q)
    (hl : ∀ z q, 0 ≤ center z q-radius q)
    (hH : ∀ z q, center z q+radius q ≤ C.horizon)
    (hout : ∀ z q, C.run.data.reads.outputs (label z q)=true)
    (before : ∀ z ∈ C.run.good, ∀ q j, C.run.data.reads.outputs j=true →
      ∀ t ∈ Ico (phase q) (center z q-radius q), C.run.score z j t+C.run.error<C.run.data.reads.actionBar)
    (winner : ∀ z ∈ C.run.good, ∀ q, C.run.data.reads.actionBar+C.run.error ≤
      C.run.score z (label z q) (center z q+radius q))
    (rivals : ∀ z ∈ C.run.good, ∀ q j, j ≠ label z q → C.run.data.reads.outputs j=true →
      ∀ t ∈ Icc (center z q-radius q) (center z q+radius q),
      C.run.score z j t+C.run.error<C.run.score z (label z q) t-C.run.error)
    (initial : ∀ h : 0<K, phase ⟨0,h⟩ ≤ 0)
    (next : ∀ z (q : Fin K) (h : q.val+1<K),
      phase ⟨q.val+1,h⟩ ≤ center z q-radius q+C.run.data.pause false ∧
      center z q+radius q+C.run.data.pause false ≤ center z ⟨q.val+1,h⟩+radius ⟨q.val+1,h⟩) :
    MeasurableSet C.run.good ∧ 1-C.run.control.failure ≤ C.run.data.μ.real C.run.good ∧
    (∀ᵐ z ∂C.run.data.μ, z ∈ C.run.good → C.experiment.OnOwnNoise z C.horizon) ∧
    ∀ z ∈ C.run.good, ∀ q,
      (C.run.record q.val z).2=Sum.inl (label z q) ∧
      |(C.run.record q.val z).1-center z q| ≤ radius q := by
  let w : ∀ z ∈ C.run.good, ∀ q, LearningDominanceMargins C.run z (label z q)
      (center z q-radius q) (center z q+radius q) := fun z hz q ↦
    { phase := phase q
      phase_nonneg := hp q
      lower_nonneg := hl z q
      ordered := by linarith [hr q]
      within := hH z q
      output := hout z q
      winner := by linarith [winner z hz q]
      before := before z hz q
      dominance := rivals z hz q }
  obtain ⟨hm,hprob,ho,_⟩ := C.own_tube hC hu
  refine ⟨hm,hprob,ho,fun z hz q ↦ ?_⟩
  have releases : ∀ k (hk : k<K), phase ⟨k,hk⟩ ≤ (C.run.schedule z).release k ∧
      (C.run.schedule z).release k ≤ center z ⟨k,hk⟩+radius ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [(C.run.schedule z).initial_release]
      exact ⟨initial hk,by linarith [hl z ⟨0,hk⟩,hr ⟨0,hk⟩]⟩
    | succ k ih =>
      intro hk
      have hk' : k<K := by omega
      have act := learningRun_dominance_at C.run z hz k (label z ⟨k,hk'⟩)
        (w z hz ⟨k,hk'⟩) (ih hk')
      obtain ⟨t,he,ht⟩ := (learningRun_act_iff C.run k (label z ⟨k,hk'⟩) _ _ z).mp act
      rw [(C.run.schedule z).next_release k t (label z ⟨k,hk'⟩) he]
      have hn := next z ⟨k,hk'⟩ hk
      change phase ⟨k+1,hk⟩ ≤ t+C.run.data.pause false ∧
        t+C.run.data.pause false ≤ center z ⟨k+1,hk⟩+radius ⟨k+1,hk⟩
      constructor <;> linarith [hn.1,hn.2,ht.1,ht.2]
  have act := learningRun_dominance_at C.run z hz q.val (label z q)
    (w z hz q) (releases q.val q.isLt)
  obtain ⟨t,he,ht⟩ := (learningRun_act_iff C.run q.val (label z q) _ _ z).mp act
  have hrw : C.run.record q.val z=(t,Sum.inl (label z q)) := by
    rw [learningRun_record_eq,he]
    rfl
  rw [hrw]
  exact ⟨rfl,abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

end
end MindFormal.PracticeSequence
