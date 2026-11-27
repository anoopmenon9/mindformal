import MindFormal.Run.GivenCompleteHistory.Projection
import MindFormal.Chapters.Ch12.Writers
import MindTag
set_option linter.style.header false

namespace MindFormal.GivenHistoryRepair
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators
variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

def relationWriter (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  let d := (E.observed.member a).drift
  let s := state E.observed a ω t
  let u := E.observed.input t.toNNReal ω a
  let q := E.observed.rawMode t.toNNReal ω a
  currentGain d u s * (d.presence (mindTrace s j) *
    ((1 - d.β) * d.drive (u i) (q i) (mindValue s i) + d.β * mindActivity s i) -
    ((1 - d.β) * d.presence (mindTrace s j) *
      (∑ l, mindActivity s l * mindRelation s i l) +
      d.β * mindActivity s i * mindRelation s i j))

theorem relation_writer (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) :
    writer E a ω t.toNNReal (.inl (i,j)) = relationWriter E a ω i j t :=
  Judgment.row_rank_one _ _ _ _ _ _

/-- 15.9.2 (J1), L563 scope repair. P: arbitrary supplied complete native
history E on its original ground, any finite horizon H and every actual
member/receiver/sender/time in it; J is unrestricted. H: E's installed
stopping windows exhaust H; no stationary, tail, quiet-writer or frozen-gain
hold is added. C: the actual relation increment integrates relationWriter,
the full rank-one II row with complete vector-value drive, all senders
(including self), competition and binding, current surprise gain INSIDE the
integral, native attention and causal returned inputs. The original rowCont
innovation and actual normal push are both retained. The window index is
only the original localization witness, never a finite noise approximation. -/
@[clause "15.9" 2]
theorem result_15_9_2_L563 : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ k : ℕ,
    H ≤ (E.equations.window k).time ω ∧ ∀ a (i j : Fin (N a)) (t : ℝ≥0), t ≤ H →
      mindRelation (E.observed.path a t ω) i j - mindRelation (E.observed.path a 0 ω) i j =
        (∫ s in (0 : ℝ)..(t : ℝ), relationWriter E a ω i j s) +
          E.observed.push a t ω (.inl (i,j)) + innovation E k a (.inl (i,j)) ω t := by
  filter_upwards [coordinate_dynamics E, E.equations.coverage] with ω he hc H
  obtain ⟨k, hk⟩ := hc H
  refine ⟨k, hk, ?_⟩
  intro a i j t ht
  have hh := (he k a H hk (.inl (i,j))).2 t ht
  have hi : (∫ s in (0 : ℝ)..(t : ℝ), writer E a ω s.toNNReal (.inl (i,j))) =
      ∫ s in (0 : ℝ)..(t : ℝ), relationWriter E a ω i j s := by
    apply intervalIntegral.integral_congr
    intro s _
    exact relation_writer E a ω i j s
  rw [hi] at hh
  change E.observed.path a t ω (.inl (i,j)) - E.observed.path a 0 ω (.inl (i,j)) = _
  linarith only [hh]

def contrast {D : ℕ} (j l : Fin D) (c : Fin D) : ℝ :=
  (if c = j then 1 else 0) - (if c = l then 1 else 0)

theorem contrast_row (a : A) (ω : Ω) (i j l : Fin (N a)) (t : ℝ) :
    row E a ω i (contrast j l) t =
      mindRelation (state E.observed a ω t) i j -
        mindRelation (state E.observed a ω t) i l := by
  classical
  simp [row, contrast, sub_mul, Finset.sum_sub_distrib]

/-- 24.17.5 (CA7), L563 scope repair. P: the same complete original native
history E, each finite H, receiver i and fixed signed calibrated contrast j-l.
H: only E's actual native equations and their covering stopping window.
C: signed contrast is retained entering contrast plus discounted ACTUAL
forcing and by-parts original innovation. loss is β times current gain times
receiver activity, and forcing retains full prediction error, every sender,
vector values, presence, attention and returned input. projectedNoise is
literally the corresponding sum of original rowCont rows, with no new scalar
driver; any D14 normal push is shown as its own by-parts term (zero when
those relation boundaries are absent). No solved path, desired identity,
mean, independent regressor or additional global bound is assumed. -/
@[clause "24.17" 5]
theorem result_24_17_5_L563 : ∀ᵐ ω ∂μ, ∀ H : ℝ≥0, ∃ k : ℕ,
    H ≤ (E.equations.window k).time ω ∧ ∀ a (i j l : Fin (N a)),
      mindRelation (E.observed.path a H ω) i j - mindRelation (E.observed.path a H ω) i l =
        doseRetention (loss E a ω i) H *
          (mindRelation (E.observed.path a 0 ω) i j -
            mindRelation (E.observed.path a 0 ω) i l) +
        forcingDose E a ω i (contrast j l) H +
        byParts E a ω i (projectedNoise E k a ω i (contrast j l)) H +
        byParts E a ω i (projectedPush E a ω i (contrast j l)) H := by
  filter_upwards [projection_history E, E.equations.coverage] with ω he hc H
  obtain ⟨k, hk⟩ := hc H
  refine ⟨k, hk, ?_⟩
  intro a i j l
  have hh := he k a H hk i (contrast j l)
  simpa only [contrast_row, state, Real.toNNReal_coe, Real.toNNReal_zero] using hh

end
end MindFormal.GivenHistoryRepair
