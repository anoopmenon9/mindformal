import MindFormal.Run.GivenCompleteHistory.Native
import MindFormal.Chapters.Ch10.WriterBudget
import MindTag
set_option linter.style.header false

namespace MindFormal.GivenHistoryDynamics
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter GivenCompleteHistory GroupsWorld Logic
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

/-- 06.17.1. P: E is the supplied complete experiment on its literal original
ground, with arbitrary J; a,t,i,j range over members, times and the full row.
H: only admission and the native physical path, already carried by E.
C: the full II writer is F-KW and its K is nonnegative, covering both old
tagged companions. Drive reads the actual input, focus and entire value bank;
F keeps all other predictors and K both binding and prediction terms.
This is an instantaneous coefficient identity, not a path displacement.
Normal pushes, all innovations and native causal returns remain in E. -/
@[clause "06.17" 1]
theorem result_06_17_1_L575 :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0) (i j : Fin (N a)),
    let d := (E.observed.member a).drift
    let u := E.observed.input t ω a
    let q := E.observed.rawMode t ω a
    let s := E.observed.path a t ω
    writer E a ω t (.inl (i,j)) =
      linkForcing d u q s i j - linkDamping d u s i j * mindRelation s i j ∧
    0 ≤ linkDamping d u s i j := by
  filter_upwards [E.observed.physical] with ω hp a t i j
  dsimp only
  refine ⟨writer_coefficients _ _ _ _ _ _, ?_⟩
  apply link_damping_nonneg
  · exact ((E.admitted a).gain_positive _ (fun _ _ ↦ abs_nonneg _)).le
  · exact (E.admitted a).binding_positive.le
  · exact (E.admitted a).binding_lt_one.le
  · exact (E.admitted a).presence_nonnegative _ ((hp a t).2 j)
  · exact (hp a t).1 i
  · exact (hp a t).1 j

/-- 06.17.3. P: E, a, original sample ω, time t, content i and level α.
H: hα is the source's positive threshold; the pool is positive by the
admitted sigma and the nonnegative transform. C: the strict and nonstrict
tests retain self support, every competitor and the positive pool floor;
equality is included.
No input, focus, value, gain, noise or reflected path is held. J is arbitrary. -/
@[clause "06.17" 3]
theorem result_06_17_3_L575
    (a : A) (ω : Ω) (t : ℝ≥0) (α : ℝ) (i : Fin (N a)) (hα : 0 < α) :
    (α < target E.observed a t ω i ↔
      0 < support E.observed a t ω i - ((E.observed.member a).activity.g + α) *
        pool (E.observed.member a).activity.σ (support E.observed a t ω)) ∧
    (α ≤ target E.observed a t ω i ↔
      0 ≤ support E.observed a t ω i - ((E.observed.member a).activity.g + α) *
        pool (E.observed.member a).activity.σ (support E.observed a t ω)) := by
  apply target_margin_iff _ _ ?_ hα
  exact pool_pos _ _ (E.observed.member a).activity.σ_pos
    (fun _ ↦ (E.observed.member a).transform.nonneg _)

/-- 06.18.10. P: E, a, original sample ω, time t, content i and level α.
H: hα is the source's positive threshold; the pool is positive by the
admitted sigma and the nonnegative transform. C: the complete battery
member's strict and nonstrict tests use every physical competitor.
No input, focus, value, gain, noise or reflected path is held. J is arbitrary. -/
@[clause "06.18" 10]
theorem result_06_18_10_L575
    (a : A) (ω : Ω) (t : ℝ≥0) (α : ℝ) (i : Fin (N a)) (hα : 0 < α) :
    (α < target E.observed a t ω i ↔
      0 < support E.observed a t ω i - ((E.observed.member a).activity.g + α) *
        pool (E.observed.member a).activity.σ (support E.observed a t ω)) ∧
    (α ≤ target E.observed a t ω i ↔
      0 ≤ support E.observed a t ω i - ((E.observed.member a).activity.g + α) *
        pool (E.observed.member a).activity.σ (support E.observed a t ω)) := by
  apply target_margin_iff _ _ ?_ hα
  exact pool_pos _ _ (E.observed.member a).activity.σ_pos
    (fun _ ↦ (E.observed.member a).transform.nonneg _)

/-- 06.21.1. P: E is the declared token/report experiment, a its card
member, ω its original sample, t its actual time, i,j card contents.
H: hα is the positive recruitment level; no completed-report outcome is
assumed. C: both strict/nonstrict whole-pool competitive budgets and the
complete mentioned-card F-KW writer hold together, covering both old tags.
The learned token/report interpretation remains the declared annotation;
all other cards, vector values, native acts and causal receipts remain live.
This statement alone supplies no completed D/3 report or omission of 7. -/
@[clause "06.21" 1]
theorem result_06_21_1_L575
    (a : A) (ω : Ω) (t : ℝ≥0) (α : ℝ) (i j : Fin (N a)) (hα : 0 < α) :
    ((α < target E.observed a t ω i ↔
      0 < support E.observed a t ω i - ((E.observed.member a).activity.g + α) *
        pool (E.observed.member a).activity.σ (support E.observed a t ω)) ∧
    (α ≤ target E.observed a t ω i ↔
      0 ≤ support E.observed a t ω i - ((E.observed.member a).activity.g + α) *
        pool (E.observed.member a).activity.σ (support E.observed a t ω))) ∧
    (let d := (E.observed.member a).drift
     let u := E.observed.input t ω a
     let q := E.observed.rawMode t ω a
     let s := E.observed.path a t ω
     writer E a ω t (.inl (i,j)) =
       linkForcing d u q s i j - linkDamping d u s i j * mindRelation s i j) := by
  exact ⟨result_06_17_3_L575 E a ω t α i hα, writer_coefficients _ _ _ _ _ _⟩

/-- 06.22.2. P: E, member a, original ω, time t and receiver i.
H: each implication states exactly its instantaneous zero-presence,
zero-activity or zero-row/drive condition. C: all three old tagged assertions:
the untraced binding writer, the inactive receiver's full prediction writer,
and the zero row/drive writer. Zero/equality cases are retained.
J is arbitrary. No invariant absent state or silent Brownian path follows;
normal pushes are separate from these coefficients in the actual equation. -/
@[clause "06.22" 2]
theorem result_06_22_2_L575 (a : A) (ω : Ω) (t : ℝ≥0) (i : Fin (N a)) :
    let d := (E.observed.member a).drift
    let u := E.observed.input t ω a
    let q := E.observed.rawMode t ω a
    let s := E.observed.path a t ω
    (∀ j, d.presence (mindTrace s j) = 0 →
      writer E a ω t (.inl (i,j)) =
        -currentGain d u s * d.β * mindActivity s i * mindRelation s i j) ∧
    (mindActivity s i = 0 → ∀ j,
      writer E a ω t (.inl (i,j)) = currentGain d u s * (1-d.β) *
        d.presence (mindTrace s j) *
          (d.drive (u i) (q i) (mindValue s i) -
            ∑ l, mindRelation s i l * mindActivity s l)) ∧
    (mindActivity s i = 0 → d.drive (u i) (q i) (mindValue s i) = 0 →
      (∀ j, mindRelation s i j = 0) → ∀ j, writer E a ω t (.inl (i,j)) = 0) := by
  exact ⟨fun j hC ↦ untraced_writer _ _ _ _ _ _ hC,
    fun hx j ↦ inactive_writer _ _ _ _ _ _ hx,
    fun hx he hW ↦ zero_row_writer _ _ _ _ _ hx he hW⟩

/-- 06.22.3. P: E and its literal original history, every member/time/link.
H: admitted physical activities, traces, gain and beta, carried by E.
C: the complete F-KW identity AND nonnegative damping, covering both
old companions. Full drive, every other predictor, self links and both II
writers remain. J is unrestricted; this is not a negative displacement or
a semantic interpretation of inhibition. -/
@[clause "06.22" 3]
theorem result_06_22_3_L575 :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0) (i j : Fin (N a)),
    let d := (E.observed.member a).drift
    let u := E.observed.input t ω a
    let q := E.observed.rawMode t ω a
    let s := E.observed.path a t ω
    writer E a ω t (.inl (i,j)) =
      linkForcing d u q s i j - linkDamping d u s i j * mindRelation s i j ∧
    0 ≤ linkDamping d u s i j :=
  result_06_17_1_L575 E

/-- 06.22.4. P: E, original sample, member/time and directed link.
H: only zero actual link is tested; positive gain, nonnegative presence and
beta<1 are derived from admission and the physical path. C: negative
instantaneous writer iff predictor presence is positive and the exact
other-prediction surplus exceeds beta*x_i/(1-beta), including all equality
and zero-presence cases. All live values/focus/receipts remain; this makes
no claim about noisy reflected displacement or a negative report route. -/
@[clause "06.22" 4]
theorem result_06_22_4_L575 :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0) (i j : Fin (N a)),
    let d := (E.observed.member a).drift
    let u := E.observed.input t ω a
    let q := E.observed.rawMode t ω a
    let s := E.observed.path a t ω
    mindRelation s i j = 0 →
      (writer E a ω t (.inl (i,j)) < 0 ↔
        0 < d.presence (mindTrace s j) ∧
          d.β * mindActivity s i / (1-d.β) <
            otherPrediction s i j - d.drive (u i) (q i) (mindValue s i)) := by
  filter_upwards [E.observed.physical] with ω hp a t i j
  dsimp only
  intro hW
  apply zero_link_negative_iff _ _ _ _ _ _ ?_ ?_ (E.admitted a).binding_lt_one hW
  · exact (E.admitted a).gain_positive _ (fun _ _ ↦ abs_nonneg _)
  · exact (E.admitted a).presence_nonnegative _ ((hp a t).2 j)

end
end MindFormal.GivenHistoryDynamics

