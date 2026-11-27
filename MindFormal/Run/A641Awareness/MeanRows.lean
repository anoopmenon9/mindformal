import MindFormal.Run.GivenCompleteHistory.Projection
import MindFormal.Tools.A641Awareness.Averages

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A641Awareness
noncomputable section
open MeasureTheory ProbabilityTheory Set GroupsWorld GivenCompleteHistory
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : History (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))

def meanPresence (a : A) (ω : Ω) (j : Fin (N a)) (t : ℝ) : ℝ :=
  (E.observed.member a).presence (mindTrace (state E.observed a ω t) j)

def meanWeight (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) : ℝ :=
  mindRelation (state E.observed a ω t) i j

/-- F_i keeps the entire prediction error, actual gain, all values,
native focus and returned input; gamma_i is the receiving exposure. -/
def meanForce (a : A) (ω : Ω) (i : Fin (N a)) (t : ℝ) : ℝ :=
  let d := (E.observed.member a).drift
  let s := state E.observed a ω t
  let u := E.observed.input t.toNNReal ω a
  let q := E.observed.rawMode t.toNNReal ω a
  rowGain d u s*((1-d.β)*(d.drive (u i) (q i) (mindValue s i)-
    ∑ j,mindRelation s i j*mindActivity s j)+d.β*mindActivity s i)

theorem mean_writer (a : A) (ω : Ω) (i j : Fin (N a)) (t : ℝ) :
    writer E a ω t.toNNReal (.inl (i,j)) =
      meanForce E a ω i t*meanPresence E a ω j t-
        loss E a ω i t*meanWeight E a ω i j t := by
  simp only [writer,assembledDrift,Sum.elim_inl,meanForce,meanPresence,
    meanWeight,loss,rowGain,state,EquationInstance.drift]
  ring

/-- Exact finite-history row identity with the actual original stopped
innovation and the physical absence of relation regulators. Every finite
horizon is covered by an installed original window, on the same sample. -/
theorem finite_mean_rows
    (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none) :
    ∀ᵐ ω ∂μ,∀ H : ℝ≥0,0 < H → ∃ k : ℕ,
      H ≤ (E.equations.window k).time ω ∧ ∀ a (i : Fin (N a)),
      0 < timeMean H (loss E a ω i) →
      (∀ j,IntervalIntegrable (fun t ↦ meanForce E a ω i t*meanPresence E a ω j t)
        volume 0 H) →
      (∀ j,IntervalIntegrable (fun t ↦ loss E a ω i t*meanWeight E a ω i j t)
        volume 0 H) → ∀ j,
      timeMean H (meanWeight E a ω i j)=
        timeMean H (meanForce E a ω i)/timeMean H (loss E a ω i)*
          timeMean H (meanPresence E a ω j)+
        (timeCov H (meanForce E a ω i) (meanPresence E a ω j)-
          timeCov H (loss E a ω i) (meanWeight E a ω i j)-
          (meanWeight E a ω i j H-meanWeight E a ω i j 0)/H+
          (innovation E k a (.inl (i,j)) ω H-innovation E k a (.inl (i,j)) ω 0)/H)/
            timeMean H (loss E a ω i) := by
  filter_upwards [coordinate_dynamics E,E.equations.coverage,E.normal.net,
    E.normal.lower_absent,E.normal.upper_absent] with ω he hc hn hl hu H hH
  obtain ⟨k,hk⟩ := hc H
  refine ⟨k,hk,?_⟩
  intro a i hγ hFC hγW j
  have hp (t : ℝ≥0) : E.observed.push a t ω (.inl (i,j))=0 := by
    rw [hn a t,Pi.sub_apply,hl a _ (lower a i j),hu a _ (upper a i j),sub_self]
  have hh := (he k a H hk (.inl (i,j))).2 H le_rfl
  rw [hp,add_zero] at hh
  have hi : (∫ s in (0:ℝ)..(H:ℝ),writer E a ω s.toNNReal (.inl (i,j))) =
      (∫ s in (0:ℝ)..(H:ℝ),meanForce E a ω i s*meanPresence E a ω j s)-
        (∫ s in (0:ℝ)..(H:ℝ),loss E a ω i s*meanWeight E a ω i j s) := by
    simp_rw [mean_writer]
    exact intervalIntegral.integral_sub (hFC j) (hγW j)
  rw [hi] at hh
  have hN0 : innovation E k a (.inl (i,j)) ω 0=0 := by
    simp only [innovation,Real.toNNReal_zero,GroupsWorld.rowCont_zero]
  have hH' : (H : ℝ) ≠ 0 := ne_of_gt (show (0:ℝ) < H from hH)
  apply mean_row_rearrange hH' hγ.ne'
  unfold timeMean
  rw [hN0]
  change _ = _ at hh
  simp only [meanWeight,state,mindRelation,Real.toNNReal_coe,Real.toNNReal_zero] at hh ⊢
  field_simp
  nlinarith only [hh]

end
end MindFormal.A641Awareness
