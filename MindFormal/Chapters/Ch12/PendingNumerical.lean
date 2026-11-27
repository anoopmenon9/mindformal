import MindFormal.Chapters.Ch12.NumericalSearch
import MindFormal.Run.PendingComparison
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def numericalStop (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (numbers : Set (Fin N)) (after : ℝ) (ω : Ω) : ℝ≥0 :=
  (numberCut ((E.supportHistory ω).native H false) numbers after).toNNReal

theorem numericalStop_coe (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (numbers : Set (Fin N)) (after : ℝ) (ω : Ω) :
    (numericalStop E H numbers after ω : ℝ)=numberCut ((E.supportHistory ω).native H false) numbers after :=
  Real.coe_toNNReal _ (numberCut_mem _ _ after H.coe_nonneg).1

theorem numericalStop_le (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (numbers : Set (Fin N)) (after : ℝ) (ω : Ω) : numericalStop E H numbers after ω ≤ H :=
  Real.toNNReal_le_iff_le_coe.mpr (numberCut_mem _ _ after H.coe_nonneg).2

/-- AN7--AN9 on the original first numerical search, including earlier
nonnumerical acts. All full coefficient and read inequalities are restricted
to the pending prefix, and its probability is derived from own loading. -/
theorem pending_numerical_transfer
    (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0) (hH : H ≤ E.horizon)
    (numbers : Set (Fin N)) (after : ℝ)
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
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (numericalStop E H numbers after ω), ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (numericalStop E H numbers after ω), ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) (numericalStop E H numbers after ω), ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw) (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (start startError : Fin N → ℝ)
    (initial : ∀ ω ∈ stream, ∀ i,
      |mindActivity (E.start.state ω).val i-start i| ≤ startError i)
    (Z d : ℝ → Fin N → ℝ) (hZ : ∀ t ∈ Icc (0:ℝ) H, ∀ i, 0 ≤ Z t i)
    (reference_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z t) i) volume 0 H)
    (error_integrable : ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError E.mind.activity.σ (Z t) (d t) i) volume 0 H)
    (support : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) (numericalStop E H numbers after ω),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-Z t i| ≤ d t i)
    (vstart valueError : Fin N → Fin n → T → ℝ)
    (initial_value : ∀ ω ∈ stream, ∀ i b a,
      |mindValue (E.start.state ω).val i b a-vstart i b a| ≤ valueError i b a)
    (Lx : Fin N → ℝ) (Lv : Fin N → Fin n → T → ℝ)
    (hLx : ∀ i, 0 ≤ Lx i) (hLv : ∀ i b a, 0 ≤ Lv i b a)
    (score : ℝ → Fin N → ℝ)
    (read : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) (numericalStop E H numbers after ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ i,
      |E.mind.reads.output (physicalReadState i s)-score t i| ≤
        Lx i*|mindActivity s.val i-pendingReference E start Z i t|+
          ∑ b, ∑ a, Lv i b a*|mindValue s.val i b a-vstart i b a|)
    (w : Fin N) (hw : w ∈ numbers)
    (outputs : ∀ j ∈ numbers, E.mind.reads.outputs j=true)
    (release : ∀ ω ∈ stream,
      ((E.supportHistory ω).native H false).release
        (firstNumberIndex ((E.supportHistory ω).native H false) numbers after) ≤ H)
    (qualifies : E.mind.reads.actionBar < score H w-
      pendingScoreBill E startError Z d allowance valueError Kv Lx Lv w H)
    (rivals : ∀ t ∈ Icc after H, ∀ j ∈ numbers, j ≠ w →
      score t j+pendingScoreBill E startError Z d allowance valueError Kv Lx Lv j t <
        E.mind.reads.actionBar) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good,
        (∀ t ∈ Icc (0:ℝ) (numericalStop E H numbers after ω), ∀ i,
          |(E.supportHistory ω).x t i-pendingReference E start Z i t| ≤
            pendingActivityBill E startError Z d allowance i t) ∧
        ∃ t ∈ Icc (0:ℝ) H, after ≤ t ∧
          E.supportRecord H false
            (firstNumberIndex ((E.supportHistory ω).native H false) numbers after) ω=(t,Sum.inl w) ∧
          ∀ k < firstNumberIndex ((E.supportHistory ω).native H false) numbers after,
            ∃ s j, E.supportRecord H false k ω=(s,Sum.inl j) ∧ (j ∉ numbers ∨ s < after) := by
  obtain ⟨good,hm,hs,hp,hg⟩ := pending_score_transfer E H hH (numericalStop E H numbers after) (fun ω ↦ numericalStop_le E H numbers after ω) stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex start startError initial Z d hZ reference_integrable error_integrable support vstart valueError initial_value Lx Lv hLx hLv score read
  refine ⟨good,hm,hs,hp,?_⟩
  intro ω hω
  let G := E.supportHistory ω
  refine ⟨(hg ω hω).1,?_⟩
  obtain ⟨t,ht,ha,hit,prior⟩ := first_number_of_pending_scores (G.native H false) numbers after w
    E.mind.reads.actionBar H.coe_nonneg hw E.mind.reads.outputs outputs (fun _ _ ↦ rfl)
    score (fun t i ↦ pendingScoreBill E startError Z d allowance valueError Kv Lx Lv i t)
    (by intro t ht i; apply (hg ω hω).2 t _ i; rw [numericalStop_coe]; exact ht)
    (release ω (hs hω)) qualifies rivals
  refine ⟨t,ht,ha,(E.support_record_event_iff H false _ ω t w).mpr hit,?_⟩
  intro k hk
  obtain ⟨s,j,he,hj⟩ := prior k hk
  exact ⟨s,j,(E.support_record_event_iff H false k ω s j).mpr he,hj⟩

end
end MindFormal.Judgment
