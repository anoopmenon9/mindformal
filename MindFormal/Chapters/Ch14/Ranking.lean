import MindFormal.Tools.FiniteOrder
import MindFormal.Chapters.Ch13.HeldRace
set_option linter.style.header false

/-! 08.28 §4: exact finite ordinal reduction of the held ratio object,
its common cutoff, and the weaker observed-winner test. Held timing and
qualification remain the already proved RP1.6 comparison (`held_first_iff`,
`held_deferral_iff`, `held_table_iff`); no moving noisy run is frozen here. -/
namespace MindFormal.RevealedChoice
noncomputable section
open Set
attribute [local instance] Classical.propDecidable Classical.decEq
variable {I M : Type*}

/-- The held support/requirement ratio, infinite at a zero target. -/
def heldRatio (need target : ℝ) : WithTop ℝ :=
  if target = 0 then ⊤ else ((need / target : ℝ) : WithTop ℝ)

/-- A declared ratio tie in any tested co-occurrence. -/
def ratioTie (menu : M → Finset I) (ρ : M → I → WithTop ℝ) (i j : I) : Prop :=
  ∃ m, i ∈ menu m ∧ j ∈ menu m ∧ ρ m i = ρ m j

/-- A strict smaller-ratio comparison in any tested co-occurrence. -/
def ratioBetter (menu : M → Finset I) (ρ : M → I → WithTop ℝ) (i j : I) : Prop :=
  ∃ m, i ∈ menu m ∧ j ∈ menu m ∧ ρ m i < ρ m j

/-- The complete ratio ordering has one ranking exactly when no strict
comparison lies within a tie class and the graph on tie classes is acyclic.
The ratios can be infinite; no unreachable-option distinction is dropped. -/
theorem ratio_ranking_iff [Finite I] (menu : M → Finset I) (ρ : M → I → WithTop ℝ) :
    (∃ u : I → ℝ, ∀ m i, i ∈ menu m → ∀ j, j ∈ menu m →
      (ρ m i = ρ m j → u i = u j) ∧ (ρ m i < ρ m j → u j < u i)) ↔
      FiniteOrder.TieTest (ratioTie menu ρ) (ratioBetter menu ρ) := by
  rw [← FiniteOrder.ties_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_, ?_⟩
    · rintro i j ⟨m, hi, hj, he⟩
      exact (hu m i hi j hj).1 he
    · rintro i j ⟨m, hi, hj, he⟩
      exact (hu m i hi j hj).2 he
  · rintro ⟨u, ht, hs⟩
    exact ⟨u, fun m i hi j hj ↦ ⟨fun he ↦ ht i j ⟨m, hi, hj, he⟩,
      fun he ↦ hs i j ⟨m, hi, hj, he⟩⟩⟩

/-- The stated tie and strict requirements preserve the entire weak ratio
order in both directions, rather than only the observed winner. -/
theorem ratio_order_iff (menu : M → Finset I) (ρ : M → I → WithTop ℝ) (u : I → ℝ)
    (hu : ∀ m i, i ∈ menu m → ∀ j, j ∈ menu m →
      (ρ m i = ρ m j → u i = u j) ∧ (ρ m i < ρ m j → u j < u i))
    (m : M) (i j : I) (hi : i ∈ menu m) (hj : j ∈ menu m) :
    ρ m i ≤ ρ m j ↔ u j ≤ u i := by
  constructor
  · intro h
    rcases h.eq_or_lt with he | hs
    · exact (hu m i hi j hj).1 he |>.symm.le
    · exact ((hu m i hi j hj).2 hs).le
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) ((hu m j hj i hi).2 (lt_of_not_ge hn))

/-- The weak graph with the outside alternative adjoined: ratio ties
and qualification edges. Qualification is weak, so equality at the deadline
qualifies and is not silently made a strict comparison. -/
def outsideWeak {N : ℕ} (menu : M → Finset (Fin N))
    (ρ : M → Fin N → WithTop ℝ) (χ : M → WithTop ℝ) (i j : Fin (N + 1)) : Prop :=
  (∃ a b, ratioTie menu ρ a b ∧ i = a.castSucc ∧ j = b.castSucc) ∨
    ∃ m a, a ∈ menu m ∧ ρ m a ≤ χ m ∧ i = a.castSucc ∧ j = Fin.last N

/-- The strict graph adds outside-to-option edges exactly for failures of
qualification, and retains every strict ratio comparison. -/
def outsideStrict {N : ℕ} (menu : M → Finset (Fin N))
    (ρ : M → Fin N → WithTop ℝ) (χ : M → WithTop ℝ) (i j : Fin (N + 1)) : Prop :=
  (∃ a b, ratioBetter menu ρ a b ∧ i = a.castSucc ∧ j = b.castSucc) ∨
    ∃ m a, a ∈ menu m ∧ χ m < ρ m a ∧ i = Fin.last N ∧ j = a.castSucc

/-- One ranking and one outside cutoff represent all ratio orders and all
qualification tests exactly when the same weak/strict cycle test passes
with the outside adjoined. Its index is last, so an option at the cutoff
precedes deferral in the fixed priority. Both implications include ties. -/
theorem outside_cutoff_iff {N : ℕ} (menu : M → Finset (Fin N))
    (ρ : M → Fin N → WithTop ℝ) (χ : M → WithTop ℝ) :
    (∃ u : Fin (N + 1) → ℝ,
      (∀ m i, i ∈ menu m → ∀ j, j ∈ menu m →
        (ρ m i = ρ m j → u i.castSucc = u j.castSucc) ∧
        (ρ m i < ρ m j → u j.castSucc < u i.castSucc)) ∧
      (∀ m i, i ∈ menu m → (ρ m i ≤ χ m ↔ u (Fin.last N) ≤ u i.castSucc))) ↔
      FiniteOrder.NoStrictCycle (outsideWeak menu ρ χ) (outsideStrict menu ρ χ) := by
  rw [← FiniteOrder.feasible_iff]
  constructor
  · rintro ⟨u, ho, hc⟩
    refine ⟨u, ?_, ?_⟩
    · rintro i j (⟨a, b, ⟨m, ha, hb, he⟩, rfl, rfl⟩ | ⟨m, a, ha, he, rfl, rfl⟩)
      · exact ((ho m a ha b hb).1 he).symm.le
      · exact (hc m a ha).mp he
    · rintro i j (⟨a, b, ⟨m, ha, hb, he⟩, rfl, rfl⟩ | ⟨m, a, ha, he, rfl, rfl⟩)
      · exact (ho m a ha b hb).2 he
      · exact lt_of_not_ge (fun h ↦ (not_le_of_gt he) ((hc m a ha).mpr h))
  · rintro ⟨u, hw, hs⟩
    refine ⟨u, ?_, ?_⟩
    · intro m i hi j hj
      constructor
      · intro he
        exact le_antisymm (hw _ _ (Or.inl ⟨j, i, ⟨m, hj, hi, he.symm⟩, rfl, rfl⟩))
          (hw _ _ (Or.inl ⟨i, j, ⟨m, hi, hj, he⟩, rfl, rfl⟩))
      · intro he
        exact hs _ _ (Or.inl ⟨i, j, ⟨m, hi, hj, he⟩, rfl, rfl⟩)
    · intro m i hi
      constructor
      · intro he
        exact hw _ _ (Or.inr ⟨m, i, hi, he, rfl, rfl⟩)
      · intro he
        by_contra hn
        exact (not_lt_of_ge he) (hs _ _ (Or.inr ⟨m, i, hi, lt_of_not_ge hn, rfl, rfl⟩))

/-- The outside alternative is last under the actual finite priority. -/
theorem outside_last {N : ℕ} (i : Fin N) : i.castSucc < Fin.last N := Fin.castSucc_lt_last i

/-- Every observed winner weakly dominates every offered option. An
outside alternative can be included in the menus with its last priority. -/
def winnerWeak (menu : M → Finset I) (winner : M → I) (i j : I) : Prop :=
  ∃ m, winner m = i ∧ j ∈ menu m

/-- An earlier-priority rival requires strict dominance by the winner. -/
def winnerStrict [LT I] (menu : M → Finset I) (winner : M → I) (i j : I) : Prop :=
  winnerWeak menu winner i j ∧ j < i

/-- RP1.7: actual evaluation under the fixed tie rule reproduces every
winner, including the outside/deferral label, exactly under the finite
no-strict-cycle test. Menu membership is the recorded choice's well-formedness. -/
theorem winners_iff [Finite I] [LinearOrder I] (menu : M → Finset I) (winner : M → I)
    (hw : ∀ m, winner m ∈ menu m) :
    (∃ u : I → ℝ, ∀ m,
      letI : Nonempty {i // i ∈ menu m} := ⟨⟨winner m, hw m⟩⟩
      Quantal.winner (fun i : {i // i ∈ menu m} ↦ u i.val) = ⟨winner m, hw m⟩) ↔
      FiniteOrder.NoStrictCycle (winnerWeak menu winner) (winnerStrict menu winner) := by
  rw [← FiniteOrder.feasible_iff]
  constructor
  · rintro ⟨u, hu⟩
    have h m := (FiniteOrder.winner_iff (menu m) (winner m) (hw m) u).mp (hu m)
    refine ⟨u, ?_, ?_⟩
    · rintro i j ⟨m, rfl, hj⟩
      exact (h m).1 j hj
    · rintro i j ⟨⟨m, rfl, hj⟩, hji⟩
      exact (h m).2 j hj hji
  · rintro ⟨u, hweak, hstrict⟩
    refine ⟨u, fun m ↦ (FiniteOrder.winner_iff (menu m) (winner m) (hw m) u).mpr ?_⟩
    exact ⟨fun j hj ↦ hweak _ _ ⟨m, rfl, hj⟩,
      fun j hj hji ↦ hstrict _ _ ⟨⟨m, rfl, hj⟩, hji⟩⟩

/-- The finite menu includes deferral as its last-priority alternative. -/
def menuWithOutside {N : ℕ} (menu : Finset (Fin N)) : Finset (Fin (N + 1)) :=
  insert (Fin.last N) (menu.image Fin.castSucc)

/-- A reported option keeps its index; deferral has the last index. -/
def reportCode {N : ℕ} (report : Option (Fin N)) : Fin (N + 1) :=
  report.elim (Fin.last N) Fin.castSucc

/-- Every well-formed recorded choice or deferral belongs to its augmented menu. -/
theorem report_mem {N : ℕ} (menu : Finset (Fin N)) (report : Option (Fin N))
    (h : ∀ i, report = some i → i ∈ menu) : reportCode report ∈ menuWithOutside menu := by
  cases report with
  | none => simp [reportCode, menuWithOutside]
  | some i => simp [reportCode, menuWithOutside, h i rfl]

/-- RP1.7 explicitly for option reports and deferrals. Evaluation occurs
on the offered menu plus the outside, with that outside last in priority;
the exact same finite no-strict-cycle condition is necessary and sufficient. -/
theorem reported_choices_iff {N : ℕ} (menu : M → Finset (Fin N))
    (report : M → Option (Fin N)) (valid : ∀ m i, report m = some i → i ∈ menu m) :
    (∃ u : Fin (N + 1) → ℝ, ∀ m,
      letI : Nonempty {i // i ∈ menuWithOutside (menu m)} :=
        ⟨⟨reportCode (report m), report_mem (menu m) (report m) (valid m)⟩⟩
      Quantal.winner (fun i : {i // i ∈ menuWithOutside (menu m)} ↦ u i.val) =
        ⟨reportCode (report m), report_mem (menu m) (report m) (valid m)⟩) ↔
      FiniteOrder.NoStrictCycle
        (winnerWeak (fun m ↦ menuWithOutside (menu m)) (fun m ↦ reportCode (report m)))
        (winnerStrict (fun m ↦ menuWithOutside (menu m)) (fun m ↦ reportCode (report m))) :=
  winners_iff (fun m ↦ menuWithOutside (menu m)) (fun m ↦ reportCode (report m))
    (fun m ↦ report_mem (menu m) (report m) (valid m))

/-- Requiring unique maxima makes every winner-to-other-option edge
strict; the finite criterion is then exactly ordinary acyclicity. -/
theorem unique_winners_iff [Finite I] (menu : M → Finset I) (winner : M → I) :
    (∃ u : I → ℝ, ∀ m j, j ∈ menu m → j ≠ winner m → u j < u (winner m)) ↔
      ∀ i, ¬ Relation.TransGen (fun a b ↦ winnerWeak menu winner a b ∧ b ≠ a) i i := by
  rw [← FiniteOrder.strict_iff_acyclic]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rintro i j ⟨⟨m, rfl, hj⟩, hji⟩
    exact hu m j hj hji
  · rintro ⟨u, hu⟩
    exact ⟨u, fun m j hj hji ↦ hu _ _ ⟨⟨m, rfl, hj⟩, hji⟩⟩
end
end MindFormal.RevealedChoice
