import MindFormal.Run.A630MenuSearch.Calibration
import MindFormal.Tools.A630MenuSearch.DeclaredMenu
import MindTag
set_option linter.style.header false
namespace MindFormal.A630MenuSearch
noncomputable section
open Set
open scoped BigOperators
/-- 03.21.8, expressly held comparison. P: common affine read, duration
factor, inherited start, compact declared value range and full target map.
H: positive read slope, duration factor at most one, continuous monotone
complete targets. C: a unique straddling cutoff with the exact acceptance
classifier, and the all/none branches; endpoint equality accepts. Sequential
agreement additionally uses the outside-turn condition in the path theorem. -/
@[clause "03.21" 8]
theorem result_03_21_8_L634 {γ θ start a b bar : ℝ} (target : ℝ → ℝ)
    (hab : a ≤ b) (hγ : 0 < γ) (hθ : θ ≤ 1)
    (hT : MonotoneOn target (Icc a b)) (hc : ContinuousOn target (Icc a b)) :
    let F := terminalScore γ θ start target
    (F a ≤ bar → bar ≤ F b →
      ∃! cut ∈ Icc a b, F cut = bar ∧
        ∀ U ∈ Icc a b, bar ≤ F U ↔ cut ≤ U) ∧
    (bar < F a → ∀ U ∈ Icc a b, bar ≤ F U) ∧
    (F b < bar → ∀ U ∈ Icc a b, F U < bar) :=
  inspection_calibration target hab hγ hθ hT hc
/-- 03.21.9 / SF1.6. The offered support and remaining pool are computed from the complete
native coefficient data, including signed relations, values, residues and the current mode. The
exact held terminal classifier is the displayed value aspiration. -/
@[clause "03.21" 9]
theorem result_03_21_9_L634 {N n : ℕ} {T Λ : Type*}
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (bar γ θ start U : ℝ) :
    let J := assembledInputs d u q s
    let P := d.activity.σ + ∑ j ∈ Finset.univ.erase i, J j
    0 < P ∧
      (bar ≤ U + γ * (θ * start + (1 - θ) *
          normalizedTarget d.activity.σ d.activity.g J i) ↔
        aspiration bar γ θ start (J i) P d.activity.g ≤ U) :=
  assembled_matched_classifier d u q s i bar γ θ start U
/-- 03.21.16. P: matched duration/read/start and the complete competing
pool. H: positive slope, finite rising inspection, positive own/competing
support, increased own support, and the initial positive-target branch.
C: the exact SF1.6 aspiration strictly falls. No noisy path monotonicity. -/
@[clause "03.21" 16]
theorem result_03_21_16_L634 {bar γ θ start J₀ J₁ P g : ℝ}
    (hγ : 0 < γ) (hθ : θ < 1) (hP : 0 < P) (hJ : 0 < J₀)
    (hinc : J₀ < J₁) (ht : g ≤ J₀ / (P + J₀)) :
    aspiration bar γ θ start J₁ P g < aspiration bar γ θ start J₀ P g :=
  own_support_lowers hγ hθ hP hJ hinc ht
/-- 03.21.17. H: the same matched inspection, increased complete competing
support, and both comparisons on the positive-target branch. C: the value
aspiration strictly rises; all other displayed arguments are held. -/
@[clause "03.21" 17]
theorem result_03_21_17_L634 {bar γ θ start J P₀ P₁ g : ℝ}
    (hγ : 0 < γ) (hθ : θ < 1) (hP : 0 < P₀) (hJ : 0 < J)
    (hinc : P₀ < P₁) (ht : g ≤ J / (P₁ + J)) :
    aspiration bar γ θ start J P₀ g < aspiration bar γ θ start J P₁ g :=
  competing_support_raises hγ hθ hP hJ hinc ht
/-- 03.21.18. P: the two complete inspection score-minus-bar functions
before/after the competing-context experience. H: both stated zeros exist
in the compared range and the new calibration is strictly increasing.
C: easier success raises the standard exactly under paragraph 5's negative
score-change dominance at the old cutoff. Candidate support, inherited start
and every other changed contributor remain inside the two full functions;
the frequency of success alone is not a dominance premise. -/
@[clause "03.21" 18]
theorem result_03_21_18_L634 {a b cut₀ cut₁ : ℝ} (F₀ F₁ : ℝ → ℝ)
    (h₀ : cut₀ ∈ Icc a b) (h₁ : cut₁ ∈ Icc a b)
    (mono : StrictMonoOn F₁ (Icc a b)) (zero₀ : F₀ cut₀ = 0)
    (zero₁ : F₁ cut₁ = 0) :
    cut₀ < cut₁ ↔ F₁ cut₀ - F₀ cut₀ < 0 :=
  (zero_dominance F₀ F₁ h₀ h₁ mono zero₀ zero₁).1
/-- 03.21.19. P/H: the same two complete calibrations and unique zeros.
C: difficulty lowers the standard exactly under reversed positive
score-change dominance, with all changing support and start terms retained. -/
@[clause "03.21" 19]
theorem result_03_21_19_L634 {a b cut₀ cut₁ : ℝ} (F₀ F₁ : ℝ → ℝ)
    (h₀ : cut₀ ∈ Icc a b) (h₁ : cut₁ ∈ Icc a b)
    (mono : StrictMonoOn F₁ (Icc a b)) (zero₀ : F₀ cut₀ = 0)
    (zero₁ : F₁ cut₁ = 0) :
    cut₁ < cut₀ ↔ 0 < F₁ cut₀ - F₀ cut₀ :=
  (zero_dominance F₀ F₁ h₀ h₁ mono zero₀ zero₁).2
/-- 03.21.22. The order, preparation values and aspirations are declared
independently. H: m is acceptable and every earlier option is below its
declared aspiration. C: the constructed satisficer optimizes exactly when
that first acceptable label maximizes the same value on the whole menu.
The optimizer allows its printed maximizer set rather than inventing a tie. -/
@[clause "03.21" 22]
theorem result_03_21_22_L634 {N : ℕ} (D : DeclaredMenu N) (m : Fin N)
    (hm : D.aspiration m ≤ D.value (D.order m))
    (earlier : ∀ k < m, D.value (D.order k) < D.aspiration k) :
    D.Optimizes D.first ↔ ∀ j, D.value j ≤ D.value (D.order m) :=
  benchmark_agreement D m hm earlier
/-- 03.21.23. H: an acceptable first label and a later strictly higher
declared value. C: the independently constructed satisficer chooses the
earlier label and fails the optimizer's same-menu maximization criterion. -/
@[clause "03.21" 23]
theorem result_03_21_23_L634 {N : ℕ} (D : DeclaredMenu N) (m k : Fin N)
    (hm : D.aspiration m ≤ D.value (D.order m))
    (earlier : ∀ j < m, D.value (D.order j) < D.aspiration j)
    (later : m < k) (better : D.value (D.order m) < D.value (D.order k)) :
    D.first = some (D.order m) ∧ ¬D.Optimizes D.first ∧ m ≠ k :=
  benchmark_difference D m k hm earlier later better
end
end MindFormal.A630MenuSearch
