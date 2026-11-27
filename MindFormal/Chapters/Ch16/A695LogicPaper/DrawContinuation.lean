import MindFormal.Chapters.Ch16.A695LogicPaper.DrawPrepared
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawPaperOrdinary
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawNativeCertificate
import MindTag

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory ProbabilityTheory A595Paper Logic.L82.Paper
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Γ Ω : Type*} [Fintype Γ] [MeasurableSpace Ω]
  (P : EnvelopeParameters (viewCount Γ)) (σs : ℝ) (hs : P.parameters.σ ≤ σs)
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

local notation "E" => drawExperiment P σs hs ground complete H v initial draw bit start table
local notation "paper" => receivedPaper (E) initial (drawDecode bit start table)

def ContinuedDraw (ω : Ω) : Prop :=
  drawExit (viewCount Γ) P (E) (fun _ ↦ 0) (fun _ ↦ 0) ω ∧
    actualBit ((E).supportHistory ω) 1=
      decide (0<comparison (viewCount Γ) P σs (E) (fun _ ↦ 0) ω) ∧
    ordinaryExit (viewCount Γ) P (E) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun ω ↦ viewPort (paper ω 1).view) ω ∧
    paper ω 1=(initial.apply start).apply
      (.write 1 (bit (actualBit ((E).supportHistory ω) 1))) ∧
    paper ω 2=(paper ω 1).apply (table (paper ω 1).view)

/-- A complete first Draw followed by the actual ordinary local command.
Both steps occur on one unchanged physical run. Initialization is proved,
the Draw certificate is priced and known at time one, and the second step
pays only its ordinary price. The exit includes every envelope coordinate. -/
theorem prepared_native_continuation (hH : (2 : ℝ≥0) ≤ H)
    (hprepare : (initial.apply start).view=draw) (hbit : ∀ b,bit b≠draw 1) :
    ∃ good : Set Ω,MeasurableSet good ∧
      1-min 1 (couplingPrice (viewCount Γ) P σs+
        ordinaryPrice (viewCount Γ) P.K P.parameters.σ) ≤ ground.μ.real good ∧
      ∀ ω ∈ good,ContinuedDraw P σs hs ground complete H v initial draw bit start table ω := by
  let := ground.probability
  have hτ0 := isStoppingTime_const ground.filtration (0 : ℝ≥0)
  have hτ1 := isStoppingTime_const ground.filtration (1 : ℝ≥0)
  have hH0 : ∀ᵐ ω ∂ground.μ,(0 : ℝ≥0)+1 ≤ H :=
    Filter.Eventually.of_forall fun _ ↦ by linarith
  have hH1 : ∀ᵐ ω ∂ground.μ,(1 : ℝ≥0)+1 ≤ H :=
    Filter.Eventually.of_forall fun _ ↦ by norm_num; exact hH
  obtain ⟨C,hC,hCa,hCg⟩ := full_measure_at_cut (E) hτ0
    (physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData)
  have hC0 : MeasurableSet[ground.filtration 0] C := by
    change MeasurableSet[(isStoppingTime_const ground.filtration 0).measurableSpace] C at hC
    rwa [IsStoppingTime.measurableSpace_const] at hC
  have hCm : MeasurableSet C := ground.filtration.le 0 _ hC0
  have hCmass : ground.μ.real C=1 := by
    have hCa' : C =ᵐ[ground.μ] univ := hCa
    rw [measureReal_congr hCa',probReal_univ]
  have hCc : ground.μ.real Cᶜ=0 := by
    have hh := probReal_add_probReal_compl (μ := ground.μ) hCm
    linarith
  have hinput (ω : Ω) (hω : ω ∈ C) : ∀ t ∈ Ioc (0 : ℝ) 1,
      ((E).supportHistory ω).input t=sensoryCode (viewCount Γ)
        ({1,2} : Finset (Fin (viewCount Γ+4))) := by
    have hh := draw_display_after_act P σs hs ground complete H v initial draw bit start table
      ω (hCg ω hω) (a := 0) le_rfl (by
        have hhr : (2 : ℝ) ≤ H := by exact_mod_cast hH
        linarith)
      0 0 (draw_prepared_first_act P σs hs ground complete H v initial draw bit start table ω)
      (by rw [draw_prepared_first_paper P σs hs ground complete H v initial draw bit start table]
          ; exact hprepare)
    simpa only [zero_add] using hh
  have hinputNN (ω : Ω) (hω : ω ∈ C) (s : ℝ≥0) (_hs0 : 0<s) (hs1 : s ≤ 0+1) :
      ((E).supportHistory ω).input s=sensoryCode (viewCount Γ)
        ({1,2} : Finset (Fin (viewCount Γ+4))) := by
    have hs1' : s ≤ (1 : ℝ≥0) := by simpa only [zero_add] using hs1
    exact hinput ω hω s ⟨by exact_mod_cast _hs0,by exact_mod_cast hs1'⟩
  let cert := drawCertificate (viewCount Γ) P σs (E) (fun _ ↦ 0)
  let A := C ∩ cert
  have hcert : MeasurableSet[ground.filtration 1] cert := by
    have hh := draw_certificate_known (viewCount Γ) P σs (E) 0
    change MeasurableSet[ground.filtration ((0 : ℝ≥0)+1)] cert at hh
    have h01 : (0 : ℝ≥0)+1=1 := by norm_num
    rw [h01] at hh
    exact hh
  have hA : MeasurableSet[ground.filtration 1] A :=
    (ground.filtration.mono (show (0 : ℝ≥0) ≤ 1 from bot_le) _ hC0).inter hcert
  have hAm : MeasurableSet A := ground.filtration.le 1 _ hA
  have hprice := draw_certificate_price (viewCount Γ) P hs (E) rfl hτ0 hH0 hC hinputNN
  have hAc : ground.μ.real Aᶜ ≤ couplingPrice (viewCount Γ) P σs := by
    have he : Aᶜ=Cᶜ ∪ (C ∩ certᶜ) := by
      ext ω
      simp only [A,mem_compl_iff,mem_inter_iff,mem_union]
      tauto
    rw [he]
    exact (measureReal_union_le _ _).trans (by
      simpa only [drawExperiment,hCc,hCmass,mul_one,zero_add,cert] using hprice)
  have hApr : 1-couplingPrice (viewCount Γ) P σs ≤ ground.μ.real A := by
    have hh := probReal_add_probReal_compl (μ := ground.μ) hAm
    linarith
  have hn := draw_certificate_native (viewCount Γ) P hs (E) rfl hτ0 hH0
    (fun _ ↦ 0) (fun _ ↦ 0) hC
    (Filter.Eventually.of_forall fun ω _ ↦
      draw_initial_entry P σs hs ground complete H v initial draw bit start table ω)
    (Filter.Eventually.of_forall fun ω _ ↦
      draw_prepared_first_act P σs hs ground complete H v initial draw bit start table ω)
    (Filter.Eventually.of_forall fun ω hω t ht ↦ by
      have hh : (1 : ℝ) ≤ H := by
        exact_mod_cast (show (1 : ℝ≥0) ≤ H by linarith)
      simpa only [NNReal.coe_zero,zero_add] using
        draw_input_code P σs hs ground complete H v initial draw bit start table ω (hCg ω hω)
          t ⟨ht.1,ht.2.trans hh⟩)
    (by intro ω hω t ht; simpa only [NNReal.coe_zero,zero_add] using hinput ω hω t ht)
  have hf := prepared_native_draw P σs hs ground complete H v initial draw bit start table
    (by linarith) hprepare
  let previous : Ω → Fin (viewCount Γ+4) := fun ω ↦
    drawPort (actualBit ((E).supportHistory ω) 1)
  have he : ∀ᵐ ω ∂ground.μ,ω ∈ A → Entry (viewCount Γ) P ((E).supportHistory ω) 1 := by
    filter_upwards [hn] with ω hω ha
    simpa only [NNReal.coe_zero,zero_add] using (hω ha).1.1
  have hv : ∀ᵐ ω ∂ground.μ,ω ∈ A →
      ((((E).supportHistory ω).native H false).search 1).event=some (1,previous ω) := by
    filter_upwards [hn] with ω hω ha
    simpa only [drawExperiment,NNReal.coe_zero,zero_add,previous] using (hω ha).1.2.1
  have hw : ∀ᵐ ω ∂ground.μ,ω ∈ A → (paper ω 1).view≠draw := by
    filter_upwards [hn] with ω hω ha
    have ht := hf.2.2.2.2 ω (hω ha).1
    change (historyState initial (drawDecode bit start table)
      (nativePrefixHistory (((E).supportHistory ω).native H false) 2)).view≠draw
    rw [ht]
    exact written_view_ne_draw draw bit hbit _ _
  have ho := paper_ordinary_bound P σs hs ground complete H v initial draw bit start table
    hτ1 hH1 (fun _ ↦ 1) previous
    (by
      change MeasurableSet[(isStoppingTime_const ground.filtration (1 : ℝ≥0)).measurableSpace] A
      rw [IsStoppingTime.measurableSpace_const]
      exact hA)
    (by simpa only [NNReal.coe_one] using he)
    (by simpa only [NNReal.coe_one] using hv) hw
  let bad := A ∩ {ω | ¬ ordinaryExit (viewCount Γ) P (E) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun ω ↦ viewPort (paper ω 1).view) ω}
  have hpo : 0 ≤ ordinaryPrice (viewCount Γ) P.K P.parameters.σ := by
    unfold ordinaryPrice
    exact le_min zero_le_one (by positivity)
  have hbad : ground.μ.real bad ≤ ordinaryPrice (viewCount Γ) P.K P.parameters.σ :=
    ho.1.trans (mul_le_of_le_one_right hpo measureReal_le_one)
  obtain ⟨good,hgm,hgA,hg,hgp⟩ := finite_certificate_event ground.μ A hAm hApr
    (fun _ : Unit ↦ bad) (fun _ ↦ ordinaryPrice (viewCount Γ) P.K P.parameters.σ)
    (fun _ ↦ hbad) hn
  refine ⟨good,hgm,by simpa only [Finset.univ_unique,Finset.sum_singleton] using hgp,?_⟩
  intro ω hω
  have ha := hgA hω
  have hd := (hg ω hω).1 ha
  have hx : ordinaryExit (viewCount Γ) P (E) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun ω ↦ viewPort (paper ω 1).view) ω := by
    by_contra hh
    exact (hg ω hω).2 () ⟨ha,hh⟩
  exact ⟨hd.1,by simpa only [NNReal.coe_zero,zero_add] using hd.2,hx,
    hf.2.2.2.2 ω hd.1,ho.2 ω hx⟩

end
end MindFormal.A695LogicPaper.PrivatePaper

namespace MindFormal.A695LogicPaper

/-- 19.59.2. The actual Draw bit is followed by an actual ordinary local
paper command on the same continuing mind. The joint event pays both prices,
retains the full exit envelope, and includes both literal tape receptions.
All values, traces, relations, pulses and native clocks are carried; no
post-Draw reset or assumed successful block is a premise. -/
@[clause "19.59" 2]
theorem result_19_59_2_L696 : type_of% @PrivatePaper.prepared_native_continuation :=
  @PrivatePaper.prepared_native_continuation

end MindFormal.A695LogicPaper
