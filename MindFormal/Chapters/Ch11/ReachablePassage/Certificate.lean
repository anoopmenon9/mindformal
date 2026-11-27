import MindFormal.Chapters.Ch11.ReachablePassage.Prefix
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.Page
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- PG1.20: the complete reachable-mode certificate and its entire passage
consequence, on one event. Every scalar read and both native clocks use the
full evolving reference state. The first-action alternative needs only wrong
score exclusion and qualification by the ready time. General sequences use
reference windows, derived native releases and dominance only over possible
qualifiers. See L61.md for the exhaustive P/E/source inventory. -/
theorem reachable_complete_certificate (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0) (hH : H ≤ E.horizon) (R : LearningReference E.mind.drift H)
    (B : Set (MindState (Fin N) n T Λ))
    (modes : Ω → ℝ → Set ((Fin N → ℝ) × (Fin N → ℝ)))
    (L δ b A r : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hb : 0 < b) (hA : 0 ≤ A)
    (hroom : completeError H L δ b A < r)
    (hbox : ∀ t, ∀ s, PhysicalMindState s → ‖s-R.path t‖ ≤ r → s ∈ B)
    (Gd : CoordinateIndex (Fin N) n T Λ → ℝ)
    (stream : Set Ω) (εstream εinit : ℝ)
    (hstreamMass : E.ground.μ.real streamᶜ ≤ εstream)
    (hinitMass : E.ground.μ.real {ω | δ < ‖(E.start.state ω).val-R.start.val‖} ≤ εinit)
    (attained : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H,
      ((E.supportHistory ω).input t,(E.supportHistory ω).pulse t) ∈ modes ω t)
    (lip : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B, PhysicalMindState s → ∀ z ∈ B, PhysicalMindState z →
      ‖assembledDrift E.mind.drift uq.1 uq.2 s-
        assembledDrift E.mind.drift uq.1 uq.2 z‖ ≤ L*‖s-z‖)
    (loading : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ uq ∈ modes ω t,
      ∀ s ∈ B, PhysicalMindState s → ∀ c,
      (∃ i l, c = .inr (.inr (.inr (i,l)))) ∨
        ∑ j, (E.mind.amplitude (s,uq.1,uq.2) c j)^2 ≤ Gd c^2)
    (budget : ∀ ω ∈ stream, (∫⁻ t in Ioc (0 : ℝ) H, ⨆ s : B,
      ENNReal.ofReal ‖assembledDrift E.mind.drift ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s.val-
        assembledDrift E.mind.drift (R.input t) (R.mode t) s.val‖) ≤ ENNReal.ofReal A) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-completeFailure H b Gd-εstream-εinit ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, E.own.data.toPhysicalNoiseData.Good ω ∧
        (∀ t ∈ Icc (0 : ℝ) H,
          ‖(E.supportHistory ω).state t-R.path.IccExtend H.coe_nonneg t‖ ≤
            completeError H L δ b A ∧
          ‖(E.supportHistory ω).state t-R.path.IccExtend H.coe_nonneg t‖ < r ∧
          (E.supportHistory ω).state t ∈ B) ∧
        (∀ f : PhysicalState N n T Λ → ℝ, ∀ Lread : ℝ, 0 ≤ Lread →
          (∀ s : PhysicalState N n T Λ, s.val ∈ B →
            ∀ z : PhysicalState N n T Λ, z.val ∈ B →
              |f s-f z| ≤ Lread*‖s.val-z.val‖) →
          ∀ t ∈ Icc (0 : ℝ) H,
            |f ((E.supportHistory ω).realPath t)-f (R.realPath t)| ≤
              Lread*completeError H L δ b A ∧
            ∀ a, (a+Lread*completeError H L δ b A < f (R.realPath t) →
              a < f ((E.supportHistory ω).realPath t)) ∧
              (f (R.realPath t) < a-Lread*completeError H L δ b A →
                f ((E.supportHistory ω).realPath t) < a)) ∧
        (∀ LO : ℝ, 0 ≤ LO →
          (∀ i, E.mind.reads.outputs i = true →
            ∀ s : PhysicalState N n T Λ, s.val ∈ B →
            ∀ z : PhysicalState N n T Λ, z.val ∈ B →
              |E.mind.reads.scores false s i-E.mind.reads.scores false z i| ≤ LO*‖s.val-z.val‖) →
          ∀ w, E.mind.reads.outputs w = true → ∀ ready, ready ∈ Icc (0 : ℝ) H →
          (∀ t ∈ Icc (0 : ℝ) H, ∀ i, E.mind.reads.outputs i = true → i ≠ w →
            E.mind.reads.scores false (R.realPath t) i <
              E.mind.reads.actionBar-LO*completeError H L δ b A) →
          E.mind.reads.actionBar+LO*completeError H L δ b A <
            E.mind.reads.scores false (R.realPath ready) w →
          ∃ t ∈ Icc 0 ready, E.supportRecord H false 0 ω = (t,Sum.inl w)) ∧
        (∀ c (gm : Fin N → ℝ), (∀ j, 0 ≤ gm j) →
          (∀ s : PhysicalState N n T Λ, s.val ∈ B →
            ∀ z : PhysicalState N n T Λ, z.val ∈ B → ∀ j,
              |E.mind.reads.guards c s j-E.mind.reads.guards c z j| ≤ gm j*‖s.val-z.val‖) →
          ∀ K (lo hi : ℕ → ℝ) (winner : ℕ → Fin N),
          (∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ H) →
          (∀ k ≤ K, Transactions.windowRelease hi (E.mind.pause c) k ≤ hi k) →
          (∀ k ≤ K, ∀ t ∈ Ico (Transactions.windowRelease lo (E.mind.pause c) k) (lo k),
            ∀ j, E.mind.reads.guards c (R.realPath t) j+gm j*completeError H L δ b A < 0) →
          (∀ k ≤ K, gm (winner k)*completeError H L δ b A ≤
            E.mind.reads.guards c (R.realPath (hi k)) (winner k)) →
          (∀ k ≤ K, ∀ t ∈ Icc (lo k) (hi k), ∀ j, j ≠ winner k →
            E.mind.reads.guards c (R.realPath t) j+gm j*completeError H L δ b A < 0) →
          ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), E.supportRecord H c k ω = (t,Sum.inl (winner k))) ∧
        (∀ c (gm sm : Fin N → ℝ), (∀ j, 0 ≤ gm j) → (∀ j, 0 ≤ sm j) →
          (∀ s : PhysicalState N n T Λ, s.val ∈ B →
            ∀ z : PhysicalState N n T Λ, z.val ∈ B → ∀ j,
              |E.mind.reads.guards c s j-E.mind.reads.guards c z j| ≤ gm j*‖s.val-z.val‖) →
          (∀ s : PhysicalState N n T Λ, s.val ∈ B →
            ∀ z : PhysicalState N n T Λ, z.val ∈ B → ∀ j,
              |E.mind.reads.scores c s j-E.mind.reads.scores c z j| ≤ sm j*‖s.val-z.val‖) →
          (∀ t ∈ Icc (0 : ℝ) H, ∀ j,
            |E.mind.reads.guards c ((E.supportHistory ω).realPath t) j-
              E.mind.reads.guards c (R.realPath t) j| ≤ gm j*completeError H L δ b A ∧
            |E.mind.reads.scores c ((E.supportHistory ω).realPath t) j-
              E.mind.reads.scores c (R.realPath t) j| ≤ sm j*completeError H L δ b A) ∧
          ∀ K (lo hi : ℕ → ℝ) (winner : ℕ → Fin N),
          (∀ k ≤ K, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ H) →
          (∀ k ≤ K, Transactions.windowRelease hi (E.mind.pause c) k ≤ hi k) →
          (∀ k ≤ K, ∀ t ∈ Ico (Transactions.windowRelease lo (E.mind.pause c) k) (lo k),
            ∀ j, E.mind.reads.guards c (R.realPath t) j+gm j*completeError H L δ b A < 0) →
          (∀ k ≤ K, gm (winner k)*completeError H L δ b A ≤
            E.mind.reads.guards c (R.realPath (hi k)) (winner k)) →
          (∀ k ≤ K, ∀ t ∈ Icc (lo k) (hi k), ∀ j, j ≠ winner k →
            0 ≤ E.mind.reads.guards c (R.realPath t) j+gm j*completeError H L δ b A →
            gm (winner k)*completeError H L δ b A ≤ E.mind.reads.guards c (R.realPath t) (winner k) ∧
            E.mind.reads.scores c (R.realPath t) j+sm j*completeError H L δ b A <
              E.mind.reads.scores c (R.realPath t) (winner k)-sm (winner k)*completeError H L δ b A) →
          ∀ k ≤ K, ∃ t ∈ Icc (lo k) (hi k), E.supportRecord H c k ω = (t,Sum.inl (winner k))) := by
  obtain ⟨good,hgm,hsub,hp,hg⟩ := reachable_complete_event E H hH R B modes L δ b A r
    hL hδ hb hA hroom hbox Gd stream εstream εinit hstreamMass hinitMass attained lip loading budget
  have he0 : 0 ≤ completeError H L δ b A := by unfold completeError; positivity
  have href : ∀ t, R.path t ∈ B := fun t ↦
    hbox t _ (R.physical t) (by simpa using he0.trans hroom.le)
  refine ⟨good,hgm,hsub,hp,fun ω hω ↦ ⟨(hg ω hω).1,(hg ω hω).2,?_,?_,?_,?_⟩⟩
  · intro f Lread hread hlip t ht
    have he := (hlip ((E.supportHistory ω).realPath t) ((hg ω hω).2 t ht).2.2
      (R.realPath t) (href _)).trans
      (mul_le_mul_of_nonneg_left ((hg ω hω).2 t ht).1 hread)
    exact ⟨he,fun a ↦ complete_terminal_read E H R ω B _
      (fun t ht ↦ ⟨((hg ω hω).2 t ht).1,((hg ω hω).2 t ht).2.2⟩)
      href f Lread hread hlip t a ht⟩
  · intro LO hLO hscore w hw ready hready hwrong hcorrect
    obtain ⟨t,ht,he⟩ := complete_first_action E H R ω B _
      (fun t ht ↦ ⟨((hg ω hω).2 t ht).1,((hg ω hω).2 t ht).2.2⟩)
      href LO hLO hscore w hw ready hready hwrong hcorrect
    exact ⟨t,ht,(E.support_record_event_iff H false 0 ω t w).mpr he⟩
  · intro c gm hgm hglip
    apply reachable_exclusion_prefix E H ω R.realPath c (fun j ↦ gm j*completeError H L δ b A)
    intro t ht j
    exact (hglip _ ((hg ω hω).2 t ht).2.2 _ (href _) j).trans
      (mul_le_mul_of_nonneg_left ((hg ω hω).2 t ht).1 (hgm j))
  · intro c gm sm hgm hsm hglip hslip
    have enc : ∀ t ∈ Icc (0 : ℝ) H, ∀ j,
        |E.mind.reads.guards c ((E.supportHistory ω).realPath t) j-
          E.mind.reads.guards c (R.realPath t) j| ≤ gm j*completeError H L δ b A ∧
        |E.mind.reads.scores c ((E.supportHistory ω).realPath t) j-
          E.mind.reads.scores c (R.realPath t) j| ≤ sm j*completeError H L δ b A := by
      intro t ht j
      exact ⟨(hglip _ ((hg ω hω).2 t ht).2.2 _ (href _) j).trans
        (mul_le_mul_of_nonneg_left ((hg ω hω).2 t ht).1 (hgm j)),
        (hslip _ ((hg ω hω).2 t ht).2.2 _ (href _) j).trans
        (mul_le_mul_of_nonneg_left ((hg ω hω).2 t ht).1 (hsm j))⟩
    refine ⟨enc,?_⟩
    exact reachable_native_prefix E H ω R.realPath c
      (fun j ↦ gm j*completeError H L δ b A) (fun j ↦ sm j*completeError H L δ b A)
      (fun t ht j ↦ (enc t ht j).1) (fun t ht j ↦ (enc t ht j).2)

end
end MindFormal.Page
