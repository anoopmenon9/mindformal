import MindFormal.Chapters.Ch20.ConflictingAim
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Capture
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- CA1--CA5's conditional displacement. The learned value enters the actual
output through its verified lower response bound, while the complete competing
aim output is excluded by its support/innovation/window margin. Both original
native marks and the whole-record consequence comparison are then derived. -/
theorem credited_read_aim_loss
    (E : Fin 2 → StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0)
    (p : Fin 2 → Fin N) (k : Fin 2 → ℕ) (t : Fin 2 → ℝ)
    (ht : ∀ q, t q ∈ Icc (0 : ℝ) H)
    (b : Fin n) (a : T) (allowance baseline rate : ℝ)
    (hrate : 0 < rate) (hbase : baseline ≤ (E 0).mind.reads.actionBar)
    (hcredit : allowance+((E 0).mind.reads.actionBar-baseline)/rate <
      creditIntegral (E 0) ω (t 0) (p 0) b a)
    (hinnovation : |((E 0).supportHistory ω).driver (t 0).toNNReal
      (.inr (.inr (.inl (p 0,b,a))))| ≤ allowance)
    (route : ∀ z ∈ Icc (((E 0).supportHistory ω).v 0 (p 0) b a)
      (((E 0).supportHistory ω).v 0 (p 0) b a+
        creditIntegral (E 0) ω (t 0) (p 0) b a+allowance),
      baseline+rate*(z-((E 0).supportHistory ω).v 0 (p 0) b a) ≤
      (E 0).mind.reads.output
        ⟨(((E 0).supportHistory ω).x (t 0) (p 0),fun b' a' ↦
          if b'=b ∧ a'=a then z else ((E 0).supportHistory ω).v (t 0) (p 0) b' a'),
          (((E 0).supportHistory ω).realPath (t 0)).property.1 (p 0)⟩)
    (paidOutput : (E 0).mind.reads.outputs (p 0)=true)
    (lo hi bx L U weight offset : ℝ) (hb : 0 ≤ bx) (hweight : 0 ≤ weight)
    (hL : 0 ≤ L) (hU : U ≤ H) (hwindow : t 0 ∈ Icc L U)
    (support : ∀ s ∈ Icc (0 : ℝ) H,
      lo ≤ ((E 0).supportHistory ω).target (p 1) s ∧
        ((E 0).supportHistory ω).target (p 1) s ≤ hi)
    (noise : ∀ s : ℝ≥0, s ≤ H →
      |((E 0).supportHistory ω).driver s (.inr (.inl (p 1)))| ≤ bx)
    (aimRead : ∀ s ∈ Icc L U,
      (E 0).mind.reads.output (physicalReadState (p 1) (((E 0).supportHistory ω).realPath s)) ≤
        weight*((E 0).supportHistory ω).x s (p 1)+offset)
    (lossMargin : ∀ s ∈ Icc L U,
      weight*(hi+(((E 0).supportHistory ω).x 0 (p 1)-hi)*
        Real.exp (-(E 0).mind.activity.ν*s)+2*bx)+offset < (E 0).mind.reads.actionBar)
    (clock : ∀ q, (((E q).supportHistory ω).native H false).release (k q) ≤ t q)
    (controlGuard : 0 ≤ ((E 1).supportHistory ω).reads.guards false
      (((E 1).supportHistory ω).realPath (t 1)) (p 1))
    (before : ∀ q s, (((E q).supportHistory ω).native H false).release (k q) ≤ s → s < t q →
      ∀ j, ((E q).supportHistory ω).reads.guards false (((E q).supportHistory ω).realPath s) j < 0)
    (maximal : ∀ q j, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) j →
      ((E q).supportHistory ω).reads.scores false (((E q).supportHistory ω).realPath (t q)) j ≤
        ((E q).supportHistory ω).reads.scores false (((E q).supportHistory ω).realPath (t q)) (p q))
    (priority : ∀ q j, 0 ≤ ((E q).supportHistory ω).reads.guards false
      (((E q).supportHistory ω).realPath (t q)) j →
      ((E q).supportHistory ω).reads.scores false (((E q).supportHistory ω).realPath (t q)) j =
        ((E q).supportHistory ω).reads.scores false (((E q).supportHistory ω).realPath (t q)) (p q) → p q ≤ j)
    (paidStat aim : PhysicalGlobalData N n T Λ → ℝ)
    (calibration : ∀ ω',
      (E 0).supportRecord H false (k 0) ω'=(t 0,Sum.inl (p 0)) →
      (E 1).supportRecord H false (k 1) ω'=(t 1,Sum.inl (p 1)) →
      paidStat ((E 1).supportHistory ω') < paidStat ((E 0).supportHistory ω') ∧
      aim ((E 0).supportHistory ω') < aim ((E 1).supportHistory ω')) :
    ((E 0).supportHistory ω).v 0 (p 0) b a < ((E 0).supportHistory ω).v (t 0) (p 0) b a ∧
    baseline+rate*(((E 0).supportHistory ω).v (t 0) (p 0) b a-
      ((E 0).supportHistory ω).v 0 (p 0) b a) ≤
      (E 0).mind.reads.output (physicalReadState (p 0) (((E 0).supportHistory ω).realPath (t 0))) ∧
    (∀ s ∈ Icc L U,
      (E 0).mind.reads.output (physicalReadState (p 1) (((E 0).supportHistory ω).realPath s)) <
        (E 0).mind.reads.actionBar ∧
      ((E 0).supportHistory ω).reads.guards false (((E 0).supportHistory ω).realPath s) (p 1) < 0) ∧
    ((E 0).supportHistory ω).reads.guards false
      (((E 0).supportHistory ω).realPath (t 0)) (p 1) < 0 ∧ p 0 ≠ p 1 ∧
    (∀ q, (E q).supportRecord H false (k q) ω=(t q,Sum.inl (p q))) ∧
    paidStat ((E 1).supportHistory ω) < paidStat ((E 0).supportHistory ω) ∧
    aim ((E 0).supportHistory ω) < aim ((E 1).supportHistory ω) := by
  let G := (E 0).supportHistory ω
  have account := actual_value_accounting G (t 0) (ht 0).1 (p 0) b a
  change G.v (t 0) (p 0) b a-G.v 0 (p 0) b a =
    creditIntegral (E 0) ω (t 0) (p 0) b a+_ at account
  have lower := (abs_le.mp hinnovation).1
  have budget : ((E 0).mind.reads.actionBar-baseline)/rate <
      G.v (t 0) (p 0) b a-G.v 0 (p 0) b a := by linarith
  have rise : G.v 0 (p 0) b a < G.v (t 0) (p 0) b a := by
    have hn := div_nonneg (sub_nonneg.mpr hbase) hrate.le
    linarith
  have bank : (fun b' a' ↦ if b'=b ∧ a'=a then G.v (t 0) (p 0) b a
      else G.v (t 0) (p 0) b' a') = G.v (t 0) (p 0) := by
    funext b' a'
    split_ifs with h
    · rcases h with ⟨rfl,rfl⟩; rfl
    · rfl
  have upper : G.v (t 0) (p 0) b a ≤ G.v 0 (p 0) b a+
      creditIntegral (E 0) ω (t 0) (p 0) b a+allowance := by
    linarith [(abs_le.mp hinnovation).2]
  have routed := route (G.v (t 0) (p 0) b a) ⟨rise.le,upper⟩
  change _ ≤ (E 0).mind.reads.output ⟨(G.x (t 0) (p 0),_),_⟩ at routed
  rw [bank] at routed
  have qpaid : 0 ≤ G.reads.guards false (G.realPath (t 0)) (p 0) := by
    change 0 ≤ if (E 0).mind.reads.outputs (p 0) then
      (E 0).mind.reads.output (physicalReadState (p 0) (G.realPath (t 0)))-(E 0).mind.reads.actionBar else -1
    rw [ite_eq_left paidOutput]
    have h := (div_lt_iff₀ hrate).mp budget
    change _ ≤ (E 0).mind.reads.output (physicalReadState (p 0) (G.realPath (t 0))) at routed
    nlinarith
  have loss (s : ℝ) (hs : s ∈ Icc L U) :
      (E 0).mind.reads.output (physicalReadState (p 1) (G.realPath s)) < (E 0).mind.reads.actionBar ∧
      G.reads.guards false (G.realPath s) (p 1) < 0 := by
    have envelope := (activity_envelope_own (E 0) ω H (p 1) hb support noise s
      ⟨hL.trans hs.1,hs.2.trans hU⟩).2
    have score : (E 0).mind.reads.output (physicalReadState (p 1) (G.realPath s)) ≤
        weight*(hi+(G.x 0 (p 1)-hi)*Real.exp (-(E 0).mind.activity.ν*s)+2*bx)+offset := by
      linarith [aimRead s hs,mul_le_mul_of_nonneg_left envelope hweight]
    have strictScore := score.trans_lt (lossMargin s hs)
    refine ⟨strictScore,?_⟩
    change (if (E 0).mind.reads.outputs (p 1) then
      (E 0).mind.reads.output (physicalReadState (p 1) (G.realPath s))-(E 0).mind.reads.actionBar else -1) < 0
    split_ifs <;> linarith
  have marks (q : Fin 2) : (E q).supportRecord H false (k q) ω=(t q,Sum.inl (p q)) := by
    apply ((E q).support_record_event_iff H false (k q) ω (t q) (p q)).mpr
    apply (native_selection_iff (E q) ω H false (k q) (t q) (p q)).mpr
    refine ⟨clock q,(ht q).2,?_,before q,maximal q,priority q⟩
    fin_cases q
    · exact qpaid
    · exact controlGuard
  have different : p 0 ≠ p 1 := by
    intro same
    have failed := (loss (t 0) hwindow).2
    rw [← same] at failed
    exact (not_lt_of_ge qpaid) failed
  exact ⟨rise,routed,loss,(loss (t 0) hwindow).2,different,marks,(calibration ω (marks 0) (marks 1)).1,
    (calibration ω (marks 0) (marks 1)).2⟩

end
end MindFormal.Capture
