import MindFormal.Example.A705SupportChoices.FivePhase

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: a stretch of constant received input as a list of checked phases. The kernel
decides the whole list (`pieceB`); soundness carries the bands from the stretch's start to
its end and gives every phase's in-phase facts with its entering bands. -/

namespace MindFormal.A705SupportChoices
noncomputable section
open Set MeasureTheory CountableContinuationRepair FiveBands
open scoped NNReal BigOperators

/-- The decidable check of a stretch with constant input `u`. -/
def pieceB (u : Fin 3 → ℚ) : Bands → List (Phase × Bands) → Bool
  | _, [] => true
  | S, (P, S') :: L => decide (∀ i, P.u i = u i) && decide (P.Check S S') &&
      (match L with | [] => true | (Q, _) :: _ => decide (Q.a = P.b)) && pieceB u S' L

/-- Each phase with its entering and leaving bands. -/
def triples : Bands → List (Phase × Bands) → List (Phase × Bands × Bands)
  | _, [] => []
  | S, (P, S') :: L => (P, S, S') :: triples S' L

/-- The bands at the end of a stretch. -/
def lastB : Bands → List (Phase × Bands) → Bands
  | S, [] => S
  | _, (_, S') :: L => lastB S' L

/-- The stretch's start and end. -/
def startT (a : ℚ) : List (Phase × Bands) → ℚ
  | [] => a
  | (P, _) :: _ => P.a
def endT (a : ℚ) : List (Phase × Bands) → ℚ
  | [] => a
  | (P, _) :: L => endT P.b L

/-- The in-phase facts of one phase. -/
def PhaseFacts (G : SharpPath 3 2 Unit Unit) (S : Bands) (P : Phase) : Prop :=
  BandsAt G S P.a ∧
  (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i, ((P.X0 S i : ℚ) : ℝ) ≤ xA G i t ∧ xA G i t ≤ P.XH S i) ∧
  (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i, ((P.VL i : ℚ) : ℝ) < vV G i t ∧ vV G i t < P.VH i) ∧
  (∀ t ∈ Icc (P.a : ℝ) P.b, ∀ i,
    Real.exp (-10 * (t - P.a)) * S.ml i + (1 - Real.exp (-10 * (t - P.a))) * P.Tl i ≤ G.targetConv i t ∧
    G.targetConv i t ≤ Real.exp (-10 * (t - P.a)) * S.mh i + (1 - Real.exp (-10 * (t - P.a))) * P.Th i)

variable {G : SharpPath 3 2 Unit Unit} {H : ℝ}

theorem pieceB_cons {u : Fin 3 → ℚ} {S S' : Bands} {P : Phase} {L : List (Phase × Bands)}
    (h : pieceB u S ((P, S') :: L) = true) :
    (∀ i, P.u i = u i) ∧ P.Check S S' ∧ (startT P.b L = P.b) ∧ pieceB u S' L = true := by
  simp only [pieceB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, h4⟩
  cases L with
  | nil => rfl
  | cons p L => simp only at h3; simp only [startT]; exact of_decide_eq_true h3

theorem endT_ge {a : ℚ} (L : List (Phase × Bands)) {u : Fin 3 → ℚ} {S : Bands} (h : pieceB u S L = true)
    (ha : startT a L = a) : a ≤ endT a L := by
  induction L generalizing a S with
  | nil => exact le_rfl
  | cons p L ih =>
    obtain ⟨P, S'⟩ := p
    obtain ⟨-, hc, hs, hL⟩ := pieceB_cons h
    simp only [startT] at ha
    simp only [endT]
    have := ih hL hs
    have hab : P.a ≤ P.b := hc.2.1
    rw [← ha]; exact hab.trans this

/-- SOUNDNESS OF A CHECKED STRETCH. -/
theorem piece_sound (hg : Good G H) {u : Fin 3 → ℚ} :
    ∀ (L : List (Phase × Bands)) (S : Bands) (a : ℚ), pieceB u S L = true → startT a L = a →
      (endT a L : ℝ) ≤ H → (∀ s ∈ Ico (a : ℝ) (endT a L), ∀ i, G.input s i = u i) → BandsAt G S a →
      BandsAt G (lastB S L) (endT a L) ∧ ∀ p ∈ triples S L, PhaseFacts G p.2.1 p.1 ∧ BandsAt G p.2.2 p.1.b := by
  intro L
  induction L with
  | nil => intro S a _ _ _ _ hS; exact ⟨hS, fun p hp ↦ absurd hp (List.not_mem_nil)⟩
  | cons p L ih =>
    intro S a hB ha hH hu hS
    obtain ⟨P, S'⟩ := p
    obtain ⟨hPu, hc, hs, hL⟩ := pieceB_cons hB
    simp only [startT] at ha
    subst ha
    have hend : (P.b : ℝ) ≤ endT P.b L := by exact_mod_cast endT_ge L hL hs
    simp only [endT] at hH hu ⊢
    have hbH : (P.b : ℝ) ≤ H := hend.trans hH
    have hu1 : ∀ s ∈ Ico (P.a : ℝ) P.b, ∀ i, G.input s i = P.u i := fun s hs' i ↦ by
      rw [hu s ⟨hs'.1, hs'.2.trans_le hend⟩ i, hPu i]
    obtain ⟨hS', hx, hv, hm⟩ := phase_sound hg hc hbH hu1 hS
    have hu2 : ∀ s ∈ Ico (P.b : ℝ) (endT P.b L), ∀ i, G.input s i = u i := fun s hs' i ↦
      hu s ⟨(check_ab hc).trans hs'.1, hs'.2⟩ i
    obtain ⟨hlast, hfacts⟩ := ih S' P.b hL hs hH hu2 hS'
    refine ⟨hlast, fun q hq ↦ ?_⟩
    simp only [triples, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨⟨hS, hx, hv, hm⟩, hS'⟩
    · exact hfacts q hq

/-- Every phase of a checked stretch lies inside the stretch. -/
theorem triples_window {u : Fin 3 → ℚ} :
    ∀ (L : List (Phase × Bands)) (S : Bands) (a : ℚ), pieceB u S L = true → startT a L = a →
      ∀ p ∈ triples S L, a ≤ p.1.a ∧ p.1.a ≤ p.1.b ∧ p.1.b ≤ endT a L := by
  intro L
  induction L with
  | nil => intro S a _ _ p hp; exact absurd hp List.not_mem_nil
  | cons p L ih =>
    intro S a hB ha q hq
    obtain ⟨P, S'⟩ := p
    obtain ⟨-, hc, hs, hL⟩ := pieceB_cons hB
    simp only [startT] at ha
    subst ha
    simp only [triples, List.mem_cons] at hq
    simp only [endT]
    rcases hq with rfl | hq
    · exact ⟨le_rfl, hc.2.1, endT_ge L hL hs⟩
    · obtain ⟨h1, h2, h3⟩ := ih S' P.b hL hs q hq
      exact ⟨hc.2.1.trans h1, h2, h3⟩

/-- Every time of a stretch lies in one of its phases. -/
theorem triples_cover {u : Fin 3 → ℚ} :
    ∀ (L : List (Phase × Bands)) (S : Bands) (a : ℚ), pieceB u S L = true → startT a L = a →
      ∀ t ∈ Icc (a : ℝ) (endT a L), L ≠ [] → ∃ p ∈ triples S L, t ∈ Icc (p.1.a : ℝ) p.1.b := by
  intro L
  induction L with
  | nil => intro S a _ _ t _ h; exact absurd rfl h
  | cons p L ih =>
    intro S a hB ha t ht _
    obtain ⟨P, S'⟩ := p
    obtain ⟨-, hc, hs, hL⟩ := pieceB_cons hB
    simp only [startT] at ha
    subst ha
    simp only [endT] at ht
    by_cases htb : t ≤ P.b
    · exact ⟨(P, S, S'), by simp [triples], ht.1, htb⟩
    · cases L with
      | nil => simp only [endT] at ht; exact absurd ht.2 htb
      | cons q L =>
        obtain ⟨p', hp', hmem⟩ := ih S' P.b hL hs t ⟨(not_le.mp htb).le, ht.2⟩ (List.cons_ne_nil _ _)
        exact ⟨p', List.mem_cons_of_mem _ hp', hmem⟩

end
end MindFormal.A705SupportChoices
