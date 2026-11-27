import MindFormal.Chapters.Ch07Concepts.A699Shared.FourPortProbabilities
import MindFormal.Chapters.Ch07Concepts.A699Shared.NativeBaseline
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared.FourPort
noncomputable section
open Set MeasureTheory AstraCarried
open scoped NNReal ENNReal
attribute [local instance] labelSpace
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The full four-port formation comparison, from zero-bank priced
histories. All scores use native first labels and products conditional
on the full history. The long aperture is shared with the genuinely
untrained baseline; fine loss and level orderings use their common
short aperture, with the same complete physical pool. -/
def StrictBattery (P : Parameters) (t : ℝ) (ht : 0 ≤ t)
    (U : ℝ) (hU : 0 < U) (τ H : ℝ≥0) (α ε : ℝ) : Prop :=
  ∃ (m : ℚ) (hm : 0 < m), m ≤ 1 ∧ ∃ (e : ℝ) (he : 0 < e) (δ : ℝ), 0 < δ ∧
    ∀ (G : EquationGround Ω (Sources 10 1)) (hG : CompletedEquationGround G),
    let c : Fin 4 → ℝ≥0 := fun k : Fin 4 ↦ (⟨(blockTime (programs t ht k).duration (programs t
      ht k).length+1)/(m : ℝ),
      div_nonneg (by linarith [blockTime_nonneg (programs t ht k).duration (programs t ht
        k).durations_nonnegative (programs t ht k).length])
        (by exact_mod_cast hm.le)⟩ : ℝ≥0)
    let D := fun j : Fin 4 ↦ probe U hU.le τ (j : ℝ)
    let E := fun (k : Fin 4) (K : ℝ≥0) (j : Fin 4) ↦ ((D j).delayed (c k)).experiment (by omega)
      (P.withGain m hm) e he G hG (c k+K)
    let z := fun k ↦ blankState (blockBank (P.withGain 1 (by norm_num))
      (programs t ht k).level (programs t ht k).duration 0 (programs t ht k).length)
      ((programs t ht k).trace P m hm)
    let A := fun k ↦ entrance (E k (τ+H) 0) (c k) (z k) δ
    let f := fun k K level j ↦ levelLabel (E k K j) (c k) K α level
    let d := fun k K level j l ↦ conditionalD G.μ (G.filtration (c k)) (A k)
      (f k K level j) (f k K level l)
    let x := fun k K level j l ↦ conditionalX G.μ (G.filtration (c k)) (A k)
      (f k K level j) (f k K level l)
    (∀ k, PricedEntrance ((D 0).delayed (c k)) (by omega) (P.withGain m hm) he G hG
      (c k) (c k+(τ+H)) (z k) δ ∧ 0 < G.μ.real (A k)) ∧
    (∀ k, LevelScores G.μ ⟨G.filtration (c k),G.filtration.le (c k)⟩ (A k)
      (E k (τ+H)) (c k) (τ+H) α ε k) ∧
    d 3 (τ+H) 0 0 1 < d 1 (τ+H) 0 0 1 ∧
    x 3 (τ+H) 0 0 1 < x 1 (τ+H) 0 0 1 ∧
    d 2 (τ+H) 2 0 1 < d 2 (τ+H) 1 0 1 ∧
    d 3 (τ+H) 1 1 2 < d 3 (τ+H) 2 1 2 ∧
    ∃ K : ℝ≥0, τ+H ≤ K ∧ ∃ r : ℝ, r ∈ Icc (1/2 : ℝ) 1 ∧
      (∀ j l : Fin 4,
        let p := plainMass (P.withGain m hm) he G hG U hU.le τ K α j
        let q := plainMass (P.withGain m hm) he G hG U hU.le τ K α l
        labelD p q = 2*r-3*r^2/2 ∧ labelD p q ∈ Icc (1/2 : ℝ) (2/3) ∧ labelX p q = 0) ∧
      1-2*ε ≤ d 0 K 2 1 2 ∧ d 0 K 2 0 1 ≤ 2*ε ∧
      2*r-3*r^2/2 < d 0 K 2 1 2 ∧ d 0 K 2 0 1 < 2*r-3*r^2/2 ∧
      (1-2*ε)^2 ≤ x 0 K 2 1 2 ∧ 0 < x 0 K 2 1 2

theorem strict_battery_of_conditional (P : Parameters) (t : ℝ) (ht : 0 ≤ t)
    (U : ℝ) (hU : 0 < U) (τ H : ℝ≥0) {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hεsmall : ε < 1 / 10)
    (hb : ConditionalBattery (Ω := Ω) P t ht U hU τ H α ε) :
    StrictBattery (Ω := Ω) P t ht U hU τ H α ε := by
  obtain ⟨m,hm,hm1,e,he,δ,hδ,hall⟩ := hb
  refine ⟨m,hm,hm1,e,he,δ,hδ,?_⟩
  intro G hG c D E z A f d x
  let := G.probability
  have hε2 : ε ≤ 1/2 := by linarith
  have hshort (k : Fin 4) : LevelScores G.μ
      ⟨G.filtration (c k),G.filtration.le (c k)⟩ (A k)
      (E k (τ+H)) (c k) (τ+H) α ε k := (hall G hG k).2.2.2.2.1
  have hfine := (hshort 1 0 0 1 hε2 (by decide)).1 (by decide)
  have hcoarse := (hshort 3 0 0 1 hε2 (by decide)).2 (by decide)
  have hlevelFine := (hshort 2 1 0 1 hε2 (by decide)).1 (by decide)
  have hlevelParent := (hshort 2 2 0 1 hε2 (by decide)).2 (by decide)
  have hmissing := (hshort 3 1 1 2 hε2 (by decide)).2 (by decide)
  have hacross := (hshort 3 2 1 2 hε2 (by decide)).1 (by decide)
  have hgap : 2*ε < 1-2*ε := by linarith
  have hxgap : 8*ε^2 < (1-2*ε)^2 := by
    have hs : ε^2 < (1/10 : ℝ)^2 := by nlinarith
    nlinarith
  refine ⟨fun k ↦ ⟨(hall G hG k).2.1,(hall G hG k).2.2.1⟩,hshort,
    hcoarse.1.trans_lt (hgap.trans_le hfine.1),
    hcoarse.2.trans_lt (hxgap.trans_le hfine.2),
    hlevelParent.1.trans_lt (hgap.trans_le hlevelFine.1),
    hmissing.1.trans_lt (hgap.trans_le hacross.1),?_⟩
  obtain ⟨K,hK,r,hr,hbase⟩ := plain_baseline_scores (P.withGain m hm) he hα G hG U hU.le τ (τ+H)
  have hc := (hall G hG 0).2.2.2.2.2 rfl K hK
  have hpos : 0 < G.μ.real (A 0) := (hall G hG 0).2.2.1
  have hA : MeasurableSet (A 0) := G.filtration.le (c 0) _
    (entrance_known (E 0 (τ+H) 0) (c 0) (z 0) δ)
  have hl (j l : Fin 4) :
      (some (parentLabel j) ≠ some (parentLabel l) →
        1-2*ε ≤ d 0 K 2 j l ∧ (1-2*ε)^2 ≤ x 0 K 2 j l) ∧
      (some (parentLabel j) = some (parentLabel l) →
        d 0 K 2 j l ≤ 2*ε ∧ x 0 K 2 j l ≤ 8*ε^2) := by
    apply conditional_scores_bounds G.μ ⟨G.filtration (c 0),G.filtration.le (c 0)⟩
      hA hpos (f 0 K 2 j) (f 0 K 2 l)
      (levelLabel_measurable _ _ _ _ _) (levelLabel_measurable _ _ _ _ _)
      hε.le hε2 (some (parentLabel j)) (some (parentLabel l))
    filter_upwards [hc] with ω hω hωA
    exact ⟨hω hωA j,hω hωA l⟩
  have ha := (hl 1 2).1 (by decide)
  have hw := (hl 0 1).2 (by decide)
  have hbnd := binary_missing_bounds hr.1 hr.2
  refine ⟨K,hK,r,hr,hbase,ha.1,hw.1,?_,?_,ha.2,?_⟩
  · linarith [ha.1,hbnd.2]
  · linarith [hw.1,hbnd.1]
  · have hs : 0 < (1-2*ε)^2 := sq_pos_of_pos (by linarith)
    exact hs.trans_le ha.2

/-- Native CC5 acquired distinctions and their reversals at one fixed
triangular physical map. The full-II banks, pulse/read margins, original
source innovations, quantitative preparation prices, and conditional
record laws are all constructed; none is a successful-calibration input.
Sol consumers may select any of the four histories and any certified
level/pair from `StrictBattery`. -/
theorem four_port_strict (P : Parameters) (hrate : P.rate = 1) :
    ∃ (t : ℝ) (ht : 3 < t) (α : ℚ) (hα : 0 < α) (H : ℝ≥0), 0 < H ∧
      ∃ (U : ℝ) (hU : 0 < U), ∀ ε : ℝ, 0 < ε → ε < 1/10 →
        StrictBattery (Ω := Ω) (withAwareness P α hα.le) t (by linarith)
          U hU (singleLaunch P) H α ε := by
  obtain ⟨t,ht,α,hα,H,hH,U,hU,hall⟩ := four_port_conditional (Ω := Ω) P hrate
  refine ⟨t,ht,α,hα,H,hH,U,hU,?_⟩
  intro ε hε hε1
  exact strict_battery_of_conditional _ t (by linarith) U hU _ H
    (by exact_mod_cast hα) hε hε1 (hall ε hε (by linarith))

end
end MindFormal.A699Shared.FourPort
