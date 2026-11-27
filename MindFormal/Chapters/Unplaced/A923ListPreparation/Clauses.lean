import MindFormal.Example.A923ListPreparation.PrintedList
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A923ListPreparation
noncomputable section
open MeasureTheory GroupsWorld A897RecallCompletion
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- 05.24.2, ORDER L923. P: every complete admitted native experiment
(finitely many original Brownian sources, activity reflected only at zero,
signed uncapped links and values, the full self-including pool, II/III/D4,
both carried clocks), any mind `a` and twelve distinct list words.
H: the world is the literal procedure — word `j` with its assigned numeral
for one second each, the lexical drive value-free and on supports disjoint
from the numerals, then the unchanged twenty-second free prompt, plus the
actual causal consequences of earlier answers; `O = x`, `k(δ) = δ`; balanced
assignment independent of each `Z_j`, with CDF `F_j` and density bound `L_j`;
a common good event of conditional probability at least `1 - ε` under every
assignment; and on it, at every position, the printed preparation
(`PrintedPhase`): (24.1)'s III credit at rate `η c_w a_n υ p` from a value
within `e_v` of `v₀`, with `r_v`, `B_v`, `b_v` and `v₀ + A ≥ 0` (implied by
the printed `v₀ + A - E_v > 0`), so `K = d₁ A`; (24.2)'s `ψ = [·]₊`, attended drive `d₀ + d₁|v|`, remaining input
within `e_R` of `B_j - d₀ - d₁v₀`, every other content's numerator bounds and
the range `[L_i, U_i]` of full targets within `d_T` of the comparison; IV
attention `q = 1` on `[s, stop)` by actual selections while aware, qualified
and ahead of every other content at a permitted focus time; the V pause at
phase onset at most `θ < h_j`; the initial-activity and activity-noise
bounds; every other output below `ω` during the possible answer; the word
below `ω` at every eligible V time of the test outside its phase.
C: the input identity; (24.4) `F_j(Kp - Δ_j) - ε ≤ Pr(word j recalled | p) ≤
F_j(Kp + Δ_j) + ε`; `|R(p) - R̄(p)| ≤ E = ε + Σ_j L_j Δ_j / 12`; and
`R̄(q) - R̄(p) > 2E ⇒ R(p) < R(q)`, where `R(p)` is the expected number of
distinct correct spoken words of value `p` in the complete native V record of
the test and `R̄(p) = Σ_j F_j(Kp) / 12`. The target comparison ends at the
first spoken word of any label or the phase end and needs attention only
before it, so a phase of length `ρ` beginning at an actual IV event is
covered. Supplied proof steps: none. -/
@[clause "05.24" 2]
theorem result_05_24_2_L923 (floor : A674GeneralNoise.FloorOnly E) (a : A)
    (word : Fin 12 → Fin (N a)) (P : PrintedListPreparation E a word) (m : ℕ)
    (hm : ⌊(32 : ℝ) / (E.observed.member a).pause false⌋₊ + 1 ≤ m) :
    PrintedListResult E a word P m :=
  native_printed_list E floor a word P m hm

end
end MindFormal.A923ListPreparation
