import MindFormal.Example.A617Transaction.MoneyNative
import MindFormal.Tools.A617Transaction.SourceSamples
import MindFormal.Tools.SequentialEvents
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.A617Transaction.Money
noncomputable section
open Set MeasureTheory ReceiptTiming
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The acquired money corner has an actual positive-noise preparation
event of arbitrarily high probability. Its bank starts blank, its own
native redemption opens primary delivery, and both full value kinds and
every other writer keep running. The event and its probability are derived
from the original own rows, rather than supplied as a successful teaching
event. No actual expectation is identified with the comparison bank. -/
theorem native_bank_probability {H : ℝ≥0} (hH : 0 < H) {δ η p : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hp : 0 ≤ p) :
    ∃ ε : ℝ,∃ hε : 0 < ε,ε ≤ 1 ∧
      ∀ (G : EquationGround Ω Source) (hG : CompletedEquationGround G),
      ∃ good : Set Ω,MeasurableSet good ∧ 1-η ≤ G.μ.real good ∧
      ∀ ω ∈ good,
        ((((experiment hε hp G hG H).supportHistory ω).native H false).search 0).event=some (0,b) ∧
        |mindValue ((finite hε hp G hG H ω).coupledPath
          ⟨H,H.coe_nonneg,le_rfl⟩).val b 0 ()-trainingValue 1 1 H*p| < δ := by
  obtain ⟨L,hL⟩ := native_bank (Ω:=Ω) (H:=H) hδ hp
  obtain ⟨A,hA,hbill⟩ := finite_source_levels Coord H hη
  let C : ℝ := 2*((H:ℝ)*(3*L)+A)*Real.exp (2*L*H)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let ε : ℝ := min (1/2) (δ/(2*(C+1)))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hεb : ε*(2*(C+1)) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < 2*(C+1))).mp (min_le_right _ _)
  have hb : 0 < ε*A := mul_pos hε hA
  have hbudget : 2*(H*(L*(ε+2*ε^2))+ε*A)*Real.exp (2*L*H) < δ := by
    have hlin : ε+2*ε^2 ≤ 3*ε := by nlinarith
    calc
      _ ≤ 2*(H*(L*(3*ε))+ε*A)*Real.exp (2*L*H) := by gcongr
      _ = ε*C := by dsimp [C]; ring
      _ < δ := by nlinarith
  refine ⟨ε,hε,hε1,?_⟩
  intro G hG
  let E := experiment hε hp G hG H
  let := G.probability
  let bad (c : Coord) : Set Ω := {ω | ∃ t ≤ H,ε*A ≤ |E.ownPath t ω c|}
  let price (_ : Coord) := 2*Real.exp (-(ε*A)^2/(2*(ε^2*H)))
  have hbad (c : Coord) : G.μ.real (bad c) ≤ price c :=
    E.own_tail c hε (fun _ _ ↦ loading_sq ε c) H hb
  obtain ⟨good,hgm,hge,hgood,hm⟩ := finite_certificate_event G.μ univ
    MeasurableSet.univ (ε:=0) (by simp) bad price hbad
    (physicalBrownian_good_ae E.own.data.toPhysicalNoiseData)
  have hprice : (∑ c : Coord,price c)=sourceExcursionFailure H (fun _ : Coord ↦ A) := by
    have hh : (H:ℝ)≠0 := ne_of_gt (NNReal.coe_pos.mpr hH)
    have he : -(ε*A)^2/(2*(ε^2*H))= -A^2/(2*H) := by
      field_simp [hε.ne',hh]
    simp only [price,he,sourceExcursionFailure,ne_of_gt hH,ite_false]
  refine ⟨good,hgm,?_,?_⟩
  · rw [zero_add,hprice] at hm
    exact (show 1-η ≤ 1-min 1 (sourceExcursionFailure H (fun _ : Coord ↦ A)) by
      linarith [min_le_right (1:ℝ) (sourceExcursionFailure H (fun _ : Coord ↦ A))]).trans hm
  · intro ω hω
    have hg := (hgood ω hω).1
    have hn : ‖(finite hε hp G hG H ω).driver‖ ≤ ε*A := by
      apply (ContinuousMap.norm_le _ hb.le).mpr
      intro t
      apply (pi_norm_le_iff_of_nonneg hb.le).mpr
      intro c
      change |(E.supportHistory ω).driver ⟨t,t.property.1⟩ c| ≤ ε*A
      rw [E.own_driver_eq hg]
      exact le_of_lt (lt_of_not_ge (fun hn ↦ (hgood ω hω).2 c
        ⟨⟨t,t.property.1⟩,t.property.2,hn⟩))
    have hh := hL ε (ε*A) hε hε1 hb.le G hG ω hg hn hbudget
      ⟨H,H.coe_nonneg,le_rfl⟩
    refine ⟨redemption hε hp G hG H ω,?_⟩
    exact abs_lt.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩

end
end MindFormal.A617Transaction.Money
