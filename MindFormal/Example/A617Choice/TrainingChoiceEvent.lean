import MindFormal.Example.A617Choice.TrainingChoiceMenu
import MindFormal.Example.A617Choice.TrainingNativeRead
import MindFormal.Example.A617Choice.TrainingChoiceAccuracy

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily.General
noncomputable section
open Set MeasureTheory Matrix RetainedClock A617Judgment.Episodes
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {J : Type*} {d : ℕ} [NeZero d] {z b : J → Fin d → ℝ}

def menuTarget (A σstar : ℝ) (z : Fin d → ℝ) (bg : ℝ)
    (offered : Fin d → Bool) (i : Fin d) : ℝ :=
  max ((if offered i then z i else 0) /
    (σstar + (∑ k, if offered k then z k else 0) + bg) - (1 - A)) 0

namespace ChoicePlan
variable {A σstar Qu δ tol bmin p : ℝ} {query : ℝ≥0}
    (C : ChoicePlan A z b σstar Qu δ tol bmin p query)

def generator := Training.resetGenerator C.recipe.q C.recipe.q_pos.le (I := Fin d)
def clockRate : ℝ≥0 := C.recipe.q.toNNReal

theorem clockRate_pos : 0 < (C.clockRate : ℝ) := by
  simpa only [clockRate, Real.coe_toNNReal _ C.recipe.q_pos.le] using C.recipe.q_pos

theorem clock_cap (i : Fin d) : -(C.clockRate : ℝ) ≤ C.generator.Q i i := by
  simp only [clockRate, Real.coe_toNNReal _ C.recipe.q_pos.le, generator,
    Training.resetGenerator, ite_true, Fintype.card_fin]
  have hh : 0 ≤ C.recipe.q * (1 / (d : ℝ)) := by
    have hq := C.recipe.q_pos
    positivity
  nlinarith

def clockLaw : Measure (Fin d → Fin d) :=
  C.generator.markLaw C.clockRate C.clockRate_pos C.clock_cap

instance clockLaw_probability : IsProbabilityMeasure C.clockLaw :=
  Generator.markLaw_probability _ _ _ _

def clockCut : ℕ := ⌈(C.horizon : ℝ)⌉₊ + 1

theorem clockCut_gt : (C.horizon : ℝ) < C.clockCut := by
  have hs := Nat.le_ceil (C.horizon : ℝ)
  change (C.horizon : ℝ) < (⌈(C.horizon : ℝ)⌉₊ + 1 : ℕ)
  norm_cast at *
  exact lt_of_le_of_lt hs (by norm_num)

def readHorizon (j : J) : ℝ≥0 := C.horizon + (C.read j).data.blank + (C.read j).data.query

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (PageFamily.Coord (d + 3))) (hB : CompletedEquationGround B)
    (clock : ClockSource B C.clockRate C.clockLaw)

def queryExperiment (j : J) (ub : Fin (d + 3) → ℝ) (hub : 0 ≤ ub) :=
  (C.read j).data.readExperiment B C.clockRate C.clockRate_pos C.clock_cap clock hB
    (C.readHorizon j) C.clockCut C.horizon_pos C.clockCut_gt 0 ub hub

def Wins (j : J) (ub : Fin (d + 3) → ℝ) (hub : 0 ≤ ub) (w : Fin d) (ω : Ω) : Prop :=
  let G := (C.queryExperiment B hB clock j ub hub).supportHistory ω
  let a := (C.horizon : ℝ) + (C.read j).data.blank
  let H := a + (C.read j).data.query
  let N := G.native H false
  ∃ t ∈ Ioc a H,
    (N.search (nextIndex (nativeActionHistory (N.closedPrefix a
      (le_add_of_nonneg_right (C.read j).data.query.coe_nonneg))))).event =
        some (t, w.castAdd 3)

/-- A common acquired plan gives the literal original native winner with
its complete finite probability bill. Only primitive menu loads and strict
numeric comparison margins are supplied. -/
theorem query_event (hσstar : 0 < σstar) (j : J) (bg : ℝ) (hbg : 0 ≤ bg)
    (offered : Fin d → Bool) (hz : ∀ i, 0 ≤ z j i)
    (hQu : 1 ≤ Qu) (hbgQ : bg / C.recipe.ε ≤ Qu)
    (hbmin : ∀ i, bmin ≤ b j i) (htol : ∀ i, tol ≤ b j i)
    (w : Fin d)
    (hdeadline : b j w + tol < held 1 (menuTarget A σstar (z j) bg offered w) query)
    (hpair : ∀ i, i ≠ w → 0 < menuTarget A σstar (z j) bg offered i →
      (b j w + tol) * menuTarget A σstar (z j) bg offered i <
        (b j i - tol) * menuTarget A σstar (z j) bg offered w) :
    let ub := menuInput C.σ σstar C.recipe.ε bg offered
    let hub := fun i ↦
      (menuInput_bounds C.σ_pos hσstar C.recipe.ε_pos hbg hQu hbgQ offered i).1
    (∀ ω, ((C.queryExperiment B hB clock j ub hub).supportHistory ω).state 0 = 0) ∧
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - p ≤ B.μ.real good ∧
      ∀ ω ∈ good,
        C.Acquired j ((C.queryExperiment B hB clock j ub hub).supportHistory ω) ∧
          C.Wins B hB clock j ub hub w ω := by
  intro ub hub
  let E := C.queryExperiment B hB clock j ub hub
  let S := C.read j
  have hub' (i) : 0 ≤ ub i ∧ ub i ≤ S.data.Uq := by
    rw [C.query_bound j]
    exact menuInput_bounds C.σ_pos hσstar C.recipe.ε_pos hbg hQu hbgQ offered i
  obtain ⟨good, hm, hμ, hg⟩ := read_event S B hB (C.readHorizon j)
    (Training.reset_irreducible C.recipe.q_pos)
    (by simpa only [generator, Fintype.card_fin] using
      Training.reset_stationary C.recipe.q C.recipe.q_pos.le (I := Fin d))
    (by simpa only [Fintype.card_fin] using Training.reset_occupancy_sum (I := Fin d))
    C.clockRate C.clockRate_pos C.clock_cap clock C.horizon_pos
    (by simp only [readHorizon]; exact le_rfl)
    C.clockCut C.clockCut_gt 0 ub hub'
    (menuInput_primary C.σ σstar C.recipe.ε bg offered)
  refine ⟨fun ω ↦ own_start B C.parameters hB _ _ ω, good, hm, ?_, ?_⟩
  · exact (show 1 - p ≤ 1 - S.data.failure C.clockRate by
      have hh := C.failure j
      change S.data.failure C.clockRate < p at hh
      linarith).trans hμ
  · intro ω hω
    obtain ⟨_, htrain, hp, hin, hn⟩ := hg ω hω
    let G := E.supportHistory ω
    refine ⟨C.acquired_of_error j G htrain, ?_⟩
    have htarget (i : Fin d) :
        (C.certificate j).target ub (i.castAdd 3) = menuTarget A σstar (z j) bg offered i :=
      C.menu_target hσstar j bg hbg offered hz i
    have he : S.data.deterministicError < tol := C.read_error j
    have hneed (i : Fin (d + 3)) (hi : i.val < d) :
        (C.certificate j).need i = b j ⟨i.val, hi⟩ := by
      exact C.need j ⟨i.val, hi⟩
    apply continued_native_inner S G rfl rfl rfl C.horizon.coe_nonneg hp
      (by rw [C.blank_eq j]; exact C.blank_gt_one.le)
      (by
        intro i hi
        rw [hneed i hi]
        change (C.read j).data.cleared ((C.read j).data.blank - 1) +
          2 * C.recipe.γ * (C.read j).data.Δv < _
        rw [C.blank_eq j]
        exact (C.eligibility j).trans_le (hbmin _))
      ub hub' hin (fun t ht i ↦ hn t ht (.inr (.inl i)))
      (by intro i hi; rw [hneed i hi]; exact he.trans_le (htol _))
      (w.castAdd 3) (by exact w.isLt)
    · rw [C.need j w, htarget w, C.query_eq j]
      exact (show b j w + S.data.deterministicError < b j w + tol by linarith).trans
        hdeadline
    · intro i hi hid hit
      let k : Fin d := ⟨i.val, hid⟩
      have hki : k.castAdd 3 = i := Fin.ext rfl
      have hkw : k ≠ w := by intro h; apply hi; rw [ ← hki, h]
      rw [ ← hki, htarget k] at hit
      rw [ ← hki, htarget k, htarget w, C.need j k, C.need j w]
      have hm0 := mul_le_mul_of_nonneg_right he.le
        (le_max_right ((if offered k then z j k else 0) /
          (σstar + (∑ l, if offered l then z j l else 0) + bg) - (1 - A)) 0)
      have hm1 := mul_le_mul_of_nonneg_right he.le
        (le_max_right ((if offered w then z j w else 0) /
          (σstar + (∑ l, if offered l then z j l else 0) + bg) - (1 - A)) 0)
      have hh := hpair k hkw hit
      dsimp [menuTarget] at hm0 hm1 hh ⊢
      nlinarith

end ChoicePlan
end
end MindFormal.A617Choice.TrainingFamily.General
