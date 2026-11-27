import MindFormal.Example.A640ImaginedGoal.Parameters
import MindFormal.Example.A640ImaginedGoal.Jets
import MindFormal.Tools.A595Carried.SmallNoise
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal BigOperators ENNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem source_counts : Fintype.card Coord = 21 ∧
    Fintype.card (A595Finite.Innovation 3 2 Unit) = 18 := by decide +kernel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  {access : Bool} {ε strength h : ℝ} {hε : 0 < ε} {hs : 0 < strength}
  {hh : 0 < h} {hh1 : h ≤ 1} {r : Native access hε hs hh hh1 hB}

theorem failure_bound (L : r.Regulator) (hs3 : strength ≤ 3) (H : ℝ≥0)
    (hH : (H : ℝ) ≤ 1 / 1000) (hH0 : 0 < H)
    (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1 / 1000) :
    (noise L hs3 H hH b hb.le hb1).failure ≤
      36 * Real.exp (-(b ^ 2 / (2 * ε ^ 2 * H))) := by
  apply (min_le_right _ _).trans
  have hcap : ε ^ 2 * (H : ℝ) ≠ 0 := ne_of_gt (by positivity)
  norm_num [A595Finite.Noise.failure, noise, parameters, rowPrice, hcap, hb.ne',
    A595Finite.Innovation, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_succ, mul_assoc]
  ring_nf
  all_goals exact le_rfl

/-- Reuse of F1 at its actual contract: the full native state, its original
innovations and the strict artificial no-exit conclusion on one event.
No desired awareness, winner or action belongs to the event's premises. -/
theorem pair_event
    (r : (k : Fin 2) → Native access hε (arm_bounds k).1 hh hh1 hB)
    (L : (k : Fin 2) → (r k).Regulator)
    (H : ℝ≥0) (hH : (H : ℝ) ≤ 1 / 1000) (hH0 : 0 < H)
    (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1 / 1000)
    {p : ℝ} (hprice : 72 * Real.exp (-(b ^ 2 / (2 * ε ^ 2 * H))) < p) :
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - p ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin 2,
        (r k).path () 0 ω = initial access h ∧
        ∃ R : SharpRealization (complete (L k)) () ω,
          (H : WithTop ℝ≥0) < (parameters (L k) (arm_bounds k).2 H hH b hb.le hb1).stop ω ∧
          (∀ t ≤ H, (complete (L k)).observed.path () t ω ∈ box) ∧
          ∀ c (t : ℝ≥0), t ≤ H → |R.path.driver t c| ≤ b := by
  let Q (k : Fin 2) := noise (L k) (arm_bounds k).2 H hH b hb.le hb1
  choose good hm hsub hmass hcert using fun k ↦ (Q k).event
  obtain ⟨hmg, hmassg⟩ := JudgmentMargins.intersection_mass μ good
    (fun k ↦ (Q k).failure) hm hmass
  have hsum : (∑ k : Fin 2, (Q k).failure) ≤
      72 * Real.exp (-(b ^ 2 / (2 * ε ^ 2 * H))) := by
    calc
      _ ≤ ∑ _k : Fin 2, (36 * Real.exp (-(b ^ 2 / (2 * ε ^ 2 * H)))) :=
        Finset.sum_le_sum (fun k _ ↦ failure_bound (L k) (arm_bounds k).2 H hH hH0 b hb hb1)
      _ = _ := by simp; ring
  refine ⟨⋂ k, good k, hmg, ?_, ?_⟩
  · have hc : 1 - p ≤ 1 - min 1 (∑ k : Fin 2, (Q k).failure) := by
      linarith [min_le_right (1 : ℝ) (∑ k : Fin 2, (Q k).failure)]
    exact hc.trans hmassg
  · intro ω hω k
    have hk := (mem_iInter.mp hω) k
    exact ⟨hsub k hk, hcert k ω hk⟩

/-- Every positive finite corridor and positive requested failure budget
admits a strictly positive amplitude in every original noisy coordinate.
The coefficient 72 is the union price for eighteen rows in each of two minds. -/
theorem choose_noise {H b p : ℝ} (hH : 0 < H) (hb : 0 < b) (hp : 0 < p) :
    ∃ ε : ℝ, 0 < ε ∧ 72 * Real.exp (-(b ^ 2 / (2 * ε ^ 2 * H))) < p :=
  A595Carried.exists_positive_noise (by norm_num) hb hH hp

end
end MindFormal.A640ImaginedGoal
