import MindFormal.Chapters.Ch16.A695LogicPaper.DrawIteration
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawGeneralComposition
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawPrivateBits
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω Y I : Type*} [Fintype Γ] [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype I]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

local notation "E" => drawExperiment P σs hs ground complete H v initial draw bit start table
local notation "bits" => idealBit P σs (E)
local notation "ready" => programReady P σs hs ground complete H v initial draw bit start table
local notation "records" =>
  programStepRecord P σs hs ground complete H v initial draw bit start table

/-- CRS.4 on the native prepared family. The opponent's permitted information
is a read of the pre-battery past (or of an already irrevocable commitment).
`actualInfo` additionally allows an observed paper/timing leak: its disagreement
with that permitted read is the `none` fault and is charged, not ignored.
The other supplied prices are exactly initialization and physical mark
calibrations. Native acts, writes and full exits are constructed above. -/
theorem complete_private_program_bill (count ordinary draws : ℕ)
    (hH : (count : ℝ≥0) ≤ H)
    (hordinary : ∀ u : ℕ → Bool,((Finset.range count).filter
      (fun k ↦ (idealTape initial draw bit start table u k).view≠draw)).card ≤ ordinary)
    (hdraws : ∀ u : ℕ → Bool,((Finset.range count).filter
      (fun k ↦ (idealTape initial draw bit start table u k).view=draw)).card ≤ draws)
    (permittedInfo actualInfo : Ω → Y)
    (hprivate : Measurable[ground.filtration 0] permittedInfo)
    (initBad : Set Ω) (pinit : ℝ) (paperBad : I → Set Ω) (price : Option I → ℝ)
    {B : Set Ω} (hB : MeasurableSet[MeasurableSpace.comap permittedInfo inferInstance] B)
    (hinit : ground.μ.real (B ∩ initBad) ≤ pinit*ground.μ.real B)
    (hpaper : ∀ j : Option I,ground.μ.real (B ∩
      (match j with | none => {ω | actualInfo ω≠permittedInfo ω} | some i => paperBad i)) ≤
        price j*ground.μ.real B) :
    let faults := fun j : Option I ↦
      match j with | none => {ω | actualInfo ω≠permittedInfo ω} | some i => paperBad i
    let failure :=
      ({ω | (∃ k ≤ count,¬ ready k ω) ∨ ∃ k<count,¬ records k ω} ∪ initBad) ∪ ⋃ j,faults j
    ground.μ.real (B ∩ failure) ≤ min 1 (pinit+
      (ordinary : ℝ)*ordinaryPrice (viewCount Γ) P.K P.parameters.σ+
      (draws : ℝ)*couplingPrice (viewCount Γ) P σs+∑ j,price j)*ground.μ.real B ∧
    (∀ word : ℕ → Bool,ground.μ.real (B ∩ bitWordEvent bits word count)=
      (1/2 : ℝ)^count*ground.μ.real B) ∧
    (∀ ω,ω ∉ failure → actualInfo ω=permittedInfo ω ∧
      (∀ k ≤ count,ready k ω) ∧ ∀ k<count,records k ω) := by
  let := ground.probability
  let faults := fun j : Option I ↦
    match j with | none => {ω | actualInfo ω≠permittedInfo ω} | some i => paperBad i
  let nativeBad := {ω | (∃ k ≤ count,¬ ready k ω) ∨ ∃ k<count,¬ records k ω}
  let bill := (ordinary : ℝ)*ordinaryPrice (viewCount Γ) P.K P.parameters.σ+
    (draws : ℝ)*couplingPrice (viewCount Γ) P σs
  have hI : MeasurableSpace.comap permittedInfo inferInstance ≤ ground.filtration 0 :=
    hprivate.comap_le
  have hB0 := hI _ hB
  have hn := program_native_coupling P σs hs ground complete H v initial draw bit start table
    count ordinary draws hH hordinary hdraws hB0
  have hn' : ground.μ.real (B ∩ nativeBad) ≤ bill*ground.μ.real B :=
    hn.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg)
  have hu := common_failure_bound ground.μ ((B ∩ nativeBad) ∪ (B ∩ initBad))
    (fun j : Option I ↦ B ∩ faults j) ((bill+pinit)*ground.μ.real B)
    (fun j ↦ price j*ground.μ.real B)
    ((measureReal_union_le _ _).trans (by linarith)) hpaper
  have he : B ∩ ((nativeBad ∪ initBad) ∪ ⋃ j,faults j)=
      ((B ∩ nativeBad) ∪ (B ∩ initBad)) ∪ ⋃ j,B ∩ faults j := by
    ext ω
    simp only [mem_inter_iff,mem_union,mem_iUnion]
    aesop
  have hsum : (∑ j : Option I,price j*ground.μ.real B)=
      (∑ j : Option I,price j)*ground.μ.real B := (Finset.sum_mul ..).symm
  rw [← he,hsum] at hu
  refine ⟨?_,?_,?_⟩
  · by_cases hc : pinit+(ordinary : ℝ)*ordinaryPrice (viewCount Γ) P.K P.parameters.σ+
        (draws : ℝ)*couplingPrice (viewCount Γ) P σs+∑ j,price j ≤ 1
    · rw [min_eq_right hc]
      change ground.μ.real (B ∩ ((nativeBad ∪ initBad) ∪ ⋃ j,faults j)) ≤ _
      convert hu using 1
      dsimp only [bill]
      ring
    · rw [min_eq_left (le_of_not_ge hc),one_mul]
      exact measureReal_mono inter_subset_left
  · intro word
    exact paper_private_bits P hs (E) ⟨MeasurableSpace.comap permittedInfo inferInstance,hI⟩
      hB word count
  · intro ω hω
    constructor
    · by_contra hh
      exact hω (Or.inr (mem_iUnion.mpr ⟨none,hh⟩))
    · constructor
      · intro k hk
        by_contra hh
        exact hω (Or.inl (Or.inl (Or.inl ⟨k,hk,hh⟩)))
      · intro k hk
        by_contra hh
        exact hω (Or.inl (Or.inl (Or.inr ⟨k,hk,hh⟩)))

end
end MindFormal.A695LogicPaper.PrivatePaper

namespace MindFormal.A695LogicPaper

/-- 19.59.5. Repeated actual Draws and intervening computation compose on
every native experiment with the raw implementation and initial preparation
certificates, as well as the constructed prepared family. Conditional on
permitted opponent information, the conclusion gives
with initialization, ordinary, Draw, paper and timing/privacy fault prices.
The full ideal word law is derived from original private innovations. -/
@[clause "19.59" 5]
theorem result_19_59_5_L696 :
    (type_of% @PrivatePaper.general_private_program_bill) ∧
      (type_of% @PrivatePaper.complete_private_program_bill) :=
  ⟨@PrivatePaper.general_private_program_bill,@PrivatePaper.complete_private_program_bill⟩

end MindFormal.A695LogicPaper
