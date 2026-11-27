import MindFormal.Example.A640ImaginedGoal.SourceEvents
import MindFormal.Example.A640ImaginedGoal.Probability
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640ImaginedGoal
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair
open scoped NNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : Coord → ℝ≥0 → Ω → ℝ}

/-- A pair on one original Brownian family and one causal world program.
Only the pulse coefficient differs. All eighteen noisy rows have a strictly
positive amplitude; the three D4 rows remain deterministic. -/
structure SourcePair (access : Bool) (hB : BrownianFiltration μ ℱ B) where
  h : ℝ
  h_positive : 0 < h
  h_small : h ≤ 1 / 20000
  h_one : h ≤ 1
  ε : ℝ
  ε_positive : 0 < ε
  native : (k : Fin 2) → Native access ε_positive (arm_bounds k).1 h_positive h_one hB
  regulator : (k : Fin 2) → (native k).Regulator

namespace SourcePair

variable {access : Bool} {hB : BrownianFiltration μ ℱ B}

def horizon (P : SourcePair access hB) : ℝ≥0 :=
  ⟨(if access then 2 else 1) * P.h, by
    have hh := P.h_positive
    split_ifs <;> positivity⟩

theorem horizon_eq (P : SourcePair access hB) :
    (P.horizon : ℝ) = (if access then 2 else 1) * P.h := rfl

theorem horizon_small (P : SourcePair access hB) : (P.horizon : ℝ) ≤ 1 / 10000 := by
  rw [horizon_eq]
  split_ifs <;> linarith [P.h_small]

theorem horizon_positive (P : SourcePair access hB) : 0 < P.horizon := by
  have hh := P.h_positive
  change (0 : ℝ) < (if access then 2 else 1) * P.h
  split_ifs <;> positivity

def FullEvent (P : SourcePair access hB) (ω : Ω)
    (R : (k : Fin 2) → SharpRealization (complete (P.regulator k)) () ω) : Prop :=
  (∀ k, (P.native k).path () 0 ω = initial access P.h) ∧
  (∀ k, (P.horizon : WithTop ℝ≥0) <
    (parameters (P.regulator k) (arm_bounds k).2 P.horizon
      (P.horizon_small.trans (by norm_num)) (P.h / 10000)
      (div_nonneg P.h_positive.le (by norm_num)) (by linarith [P.h_small])).stop ω) ∧
  (∀ k t, t ≤ P.horizon → (complete (P.regulator k)).observed.path () t ω ∈ box) ∧
  (∀ k c (t : ℝ≥0), t ≤ P.horizon → |(R k).path.driver t c| ≤ P.h / 10000)

end SourcePair

variable [ℱ.IsRightContinuous]

/-- The installed F1 event is paid before any native success assertion.
The full tube follows from the complete equations, including the ordinary
activity floor, both relation writers, every value coordinate and D4. -/
theorem build_source_pair (access : Bool) (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p) :
    ∃ P : SourcePair access hB, ∃ good : Set Ω,
      MeasurableSet good ∧ 1 - p ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ R : (k : Fin 2) →
          SharpRealization (complete (P.regulator k)) () ω,
        P.FullEvent ω R ∧
        ∀ k t, t ∈ Icc 0 (P.horizon : ℝ) →
          ‖(R k).path.state t - initial access 0‖ < δ := by
  obtain ⟨h, hh, hsmall, hgap⟩ := choose_window hδ
  have hh1 : h ≤ 1 := by linarith
  let H : ℝ≥0 := ⟨(if access then 2 else 1) * h, by split_ifs <;> positivity⟩
  have hH0 : 0 < H := by
    change (0 : ℝ) < (if access then 2 else 1) * h
    split_ifs <;> positivity
  have hH : (H : ℝ) ≤ 1 / 10000 := by
    change (if access then 2 else 1) * h ≤ _
    split_ifs <;> linarith
  have hb : 0 < h / 10000 := by positivity
  have hb1 : h / 10000 ≤ 1 / 10000 := by linarith
  obtain ⟨ε, hε, hprice⟩ := choose_noise (show 0 < (H : ℝ) from hH0) hb hp
  let r (k : Fin 2) : Native access hε (arm_bounds k).1 hh hh1 hB :=
    Classical.choice ((primitive access hε (arm_bounds k).1 hh hh1).exists_native_continuation
      hB hnull)
  let L (k : Fin 2) : (r k).Regulator := Classical.choice ((r k).exists_regulator hnull)
  let P : SourcePair access hB := ⟨h, hh, hsmall, hh1, ε, hε, r, L⟩
  obtain ⟨good, hm, hmass, hg⟩ := pair_event r L H (hH.trans (by norm_num)) hH0
    (h / 10000) hb (hb1.trans (by norm_num)) hprice
  refine ⟨P, good, hm, hmass, ?_⟩
  intro ω hω
  choose he R hstop hbox hn using hg ω hω
  refine ⟨R, ⟨he, hstop, hbox, hn⟩, ?_⟩
  intro k t ht
  have htube := source_tube (L k) (R k) (arm_bounds k).2 (he k) H hH
    (h / 10000) hb.le hb1 (hbox k) (hn k) ht
  have hH2 : (H : ℝ) ≤ 2 * h := by
    change (if access then 2 else 1) * h ≤ _
    split_ifs <;> linarith
  exact lt_of_le_of_lt htube (by linarith)

/-- MS5.3: access, actual selection, holding and a second actual return,
with the initial real output and its sensed consequence in the same run. -/
theorem source_access (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {p : ℝ} (hp : 0 < p) :
    ∃ P : SourcePair true hB, ∃ good : Set Ω,
      MeasurableSet good ∧ 1 - p ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ R : (k : Fin 2) →
          SharpRealization (complete (P.regulator k)) () ω,
        P.FullEvent ω R ∧ ∀ k, AccessOutcome (P.regulator k) P.horizon ω (R k) := by
  obtain ⟨δ, hδ, hsafe⟩ := access_neighborhood
  obtain ⟨P, good, hm, hmass, hg⟩ := build_source_pair true hB hnull hδ hp
  refine ⟨P, good, hm, hmass, ?_⟩
  intro ω hω
  obtain ⟨R, hfull, htube⟩ := hg ω hω
  refine ⟨R, hfull, ?_⟩
  intro k
  exact access_outcome (P.regulator k) (R k) (hfull.1 k) P.horizon
    (by change 2 * P.h = 2 * P.h; rfl) P.h_small (hfull.2.2.1 k) (hfull.2.2.2 k)
    (fun t ht ↦ hsafe _ (htube k t ht))

/-- MS5.4: the stronger goal is brighter throughout the claimed crossing
window, the weaker mind acts, and the actual post-act physical input changes.
The stronger mind's entire native action record is empty through the deadline. -/
theorem source_action (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s)
    {p : ℝ} (hp : 0 < p) :
    ∃ P : SourcePair false hB, ∃ good : Set Ω,
      MeasurableSet good ∧ 1 - p ≤ μ.real good ∧
      ∀ ω ∈ good, ∃ R : (k : Fin 2) →
          SharpRealization (complete (P.regulator k)) () ω,
        P.FullEvent ω R ∧ ActionOutcome P.native P.regulator P.horizon ω R := by
  obtain ⟨δ, hδ, hsafe⟩ := action_neighborhood
  obtain ⟨P, good, hm, hmass, hg⟩ := build_source_pair false hB hnull hδ hp
  refine ⟨P, good, hm, hmass, ?_⟩
  intro ω hω
  obtain ⟨R, hfull, htube⟩ := hg ω hω
  refine ⟨R, hfull, ?_⟩
  exact action_outcome P.native P.regulator R hfull.1 P.horizon
    (by change 1 * P.h = P.h; ring) P.h_small hfull.2.2.1 hfull.2.2.2
    (fun k t ht ↦ hsafe _ (htube k t ht))

end
end MindFormal.A640ImaginedGoal
