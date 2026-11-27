import MindFormal.Chapters.Ch16.A695LogicPaper.DrawIterationEvents
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawProgramCoefficients
import MindFormal.Run.A695LogicPaper.DrawReceived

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
  (E : StateExperiment Ω (viewCount Γ+4) 2 Unit Unit (PageFamily.Coord (viewCount Γ+4)))
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)
  (C : ProgramCoefficients P σs E initial draw bit start table)

local notation "bits" => idealBit P σs (E)
local notation "state" => fun (ω : Ω) ↦ idealTape initial draw bit start table (fun j ↦ bits j ω)
local notation "label" => fun (ω : Ω) ↦ idealLabel initial draw bit start table (fun j ↦ bits j ω)
local notation "paper" => receivedPaper (E) initial (drawDecode bit start table)
local notation "mode" => drawInvocation P σs (E) initial draw bit start table
local notation "cert" => programCertificate P σs (E) initial draw bit start table

def generalProgramReady (k : ℕ) (ω : Ω) : Prop :=
  Entry (viewCount Γ) P ((E).supportHistory ω) (k : ℝ) ∧
    ((((E).supportHistory ω).native E.horizon false).search k).event=some ((k : ℝ),label ω k) ∧
    paper ω k=state ω k

/-- The complete block record retains IV for every competitor as well as
the actual V command, the bit coupling and the full physical exit. -/
def generalProgramStepRecord (k : ℕ) (ω : Ω) : Prop :=
  if (state ω k).view=draw then
    drawExit (viewCount Γ) P (E) (fun _ ↦ k) (fun _ ↦ k) ω ∧
      actualBit ((E).supportHistory ω) ((k : ℝ)+1)=bits k ω
  else ordinaryExit (viewCount Γ) P (E) (fun _ ↦ k) (fun _ ↦ k)
    (fun ω ↦ viewPort (state ω k).view) ω

include hs C in
/-- One induction step derives the price and next physical state from the
known successful prefix. The ready premise is discharged by induction below;
neither a desired act nor re-entry is assumed for the new block. -/
theorem general_program_native_step (k : ℕ) (hH : (k : ℝ≥0)+1 ≤ E.horizon)
    (context : Set Ω) (hcontext : MeasurableSet[E.ground.filtration k] context)
    (hr : ∀ᵐ ω ∂E.ground.μ,ω ∈ prefixEvent cert k →
      generalProgramReady P σs E initial draw bit start table k ω) :
    E.ground.μ.real ((context ∩ prefixEvent cert k) ∩ (cert k)ᶜ) ≤
      ordinaryPrice (viewCount Γ) P.K P.parameters.σ*E.ground.μ.real (context ∩ (mode k)ᶜ)+
      couplingPrice (viewCount Γ) P σs*E.ground.μ.real (context ∩ mode k) ∧
    ∀ᵐ ω ∂E.ground.μ,ω ∈ context ∩ prefixEvent cert (k+1) →
      generalProgramReady P σs E initial draw bit start table (k+1) ω ∧
        generalProgramStepRecord P σs E initial draw bit start table k ω := by
  let := E.ground.probability
  let A := context ∩ prefixEvent cert k
  let D := mode k
  let AD := A ∩ D
  let AO := A ∩ Dᶜ
  let dc := drawCertificate (viewCount Γ) P σs (E) (fun _ ↦ k)
  let ex := (E).ownExcursion (pricedRows (viewCount Γ)) (pricedBudget (viewCount Γ) P.K)
    (fun _ ↦ k) 1
  let correct := fun ω ↦ viewPort (state ω k).view
  have hτ := isStoppingTime_const E.ground.filtration (k : ℝ≥0)
  have hAm : MeasurableSet[E.ground.filtration k] A :=
    hcontext.inter (program_prefix_known P σs (E) initial draw bit start table k)
  have hDm : MeasurableSet[E.ground.filtration k] D :=
    draw_invocation_known P σs (E) initial draw bit start table k
  have hAD : MeasurableSet[hτ.measurableSpace] AD := by
    change MeasurableSet[(isStoppingTime_const E.ground.filtration (k : ℝ≥0)).measurableSpace] AD
    rw [IsStoppingTime.measurableSpace_const]
    exact hAm.inter hDm
  have hAO : MeasurableSet[hτ.measurableSpace] AO := by
    change MeasurableSet[(isStoppingTime_const E.ground.filtration (k : ℝ≥0)).measurableSpace] AO
    rw [IsStoppingTime.measurableSpace_const]
    exact hAm.inter hDm.compl
  have hHa : ∀ᵐ ω ∂E.ground.μ,(k : ℝ≥0)+1 ≤ E.horizon := Filter.Eventually.of_forall fun _ ↦ hH
  have hHr : (k : ℝ)+1 ≤ E.horizon := by exact_mod_cast hH
  have hc : ∀ᵐ ω ∂E.ground.μ,∀ t ∈ Icc (0 : ℝ) 1,
      ∃ fg : Finset (Fin (viewCount Γ+4)),1 ≤ fg.card ∧ fg.card ≤ 2 ∧
        ((E).supportHistory ω).input ((k : ℝ)+t)=sensoryCode (viewCount Γ) fg := by
    filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
      with ω hg t ht
    exact program_input_code P σs E initial draw bit start table C ω hg
      ((k : ℝ)+t) ⟨by linarith [Nat.cast_nonneg (α := ℝ) k,ht.1],by linarith [ht.2]⟩
  have hiD : ∀ᵐ ω ∂E.ground.μ,ω ∈ AD → ∀ t ∈ Ioc (0 : ℝ) 1,
      ((E).supportHistory ω).input ((k : ℝ)+t)=sensoryCode (viewCount Γ)
        ({1,2} : Finset (Fin (viewCount Γ+4))) := by
    filter_upwards [hr,physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
      with ω hω hg ha
    have hh := hω ha.1.2
    have hi := program_display_after_act P σs E initial draw bit start table C
      ω hg (Nat.cast_nonneg k) hHr k (label ω k) hh.2.1
    change ∀ t ∈ Ioc (0 : ℝ) 1,((E).supportHistory ω).input ((k : ℝ)+t)=
      sensoryCode (viewCount Γ) (drawForeground draw (paper ω k).view) at hi
    rw [hh.2.2] at hi
    have hm : (state ω k).view=draw := ha.2
    simpa only [drawForeground,hm,ite_true] using hi
  have hiO : ∀ᵐ ω ∂E.ground.μ,ω ∈ AO → ∀ t ∈ Ioc (0 : ℝ) 1,
      ((E).supportHistory ω).input ((k : ℝ)+t)=sensoryCode (viewCount Γ) {correct ω} := by
    filter_upwards [hr,physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
      with ω hω hg ha
    have hh := hω ha.1.2
    have hi := program_display_after_act P σs E initial draw bit start table C
      ω hg (Nat.cast_nonneg k) hHr k (label ω k) hh.2.1
    change ∀ t ∈ Ioc (0 : ℝ) 1,((E).supportHistory ω).input ((k : ℝ)+t)=
      sensoryCode (viewCount Γ) (drawForeground draw (paper ω k).view) at hi
    rw [hh.2.2] at hi
    have hm : (state ω k).view≠draw := ha.2
    simpa only [drawForeground,hm,ite_false] using hi
  have hDNN : ∀ᵐ ω ∂E.ground.μ,ω∈AD → ∀ s∈Ioc (k : ℝ≥0) (k+1),
      ((E).supportHistory ω).input s=sensoryCode (viewCount Γ) ({1,2} : Finset _) := by
    filter_upwards [hiD] with ω hi ha s hs
    have ht : (s : ℝ)-(k : ℝ)∈Ioc (0 : ℝ) 1 := by
      constructor
      · exact sub_pos.mpr (by exact_mod_cast hs.1)
      · have hh : (s : ℝ)≤(k : ℝ)+1 := by exact_mod_cast hs.2
        linarith
    simpa only [add_sub_cancel] using hi ha _ ht
  have hONN : ∀ᵐ ω ∂E.ground.μ,ω∈AO → ∀ s∈Ioc (k : ℝ≥0) (k+1),
      ((E).supportHistory ω).input s=sensoryCode (viewCount Γ) {correct ω} := by
    filter_upwards [hiO] with ω hi ha s hs
    have ht : (s : ℝ)-(k : ℝ)∈Ioc (0 : ℝ) 1 := by
      constructor
      · exact sub_pos.mpr (by exact_mod_cast hs.1)
      · have hh : (s : ℝ)≤(k : ℝ)+1 := by exact_mod_cast hs.2
        linarith
    simpa only [add_sub_cancel] using hi ha _ ht
  have hD := draw_certificate_general_ae (viewCount Γ) P hs (E)
    C.data C.reads C.pause hτ hHa
    (fun _ ↦ k) (fun ω ↦ label ω k) hAD
    (hr.mono fun _ h ha ↦ (h ha.1.2).1)
    (hr.mono fun _ h ha ↦ by simpa only [NNReal.coe_natCast] using (h ha.1.2).2.1)
    (hc.mono fun _ h _ ↦ by simpa only [NNReal.coe_natCast] using h)
    (hiD.mono fun _ h ha ↦ by simpa only [NNReal.coe_natCast] using h ha)
    (by
      filter_upwards [hDNN,physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
        with ω hi hg ha s hs0 hs1 d
      exact C.drawCaps ω hg s (hi ha s ⟨hs0,hs1⟩) d)
    (by
      filter_upwards [hDNN,physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
        with ω hi hg ha s hs d
      exact C.private₂ ω hg s (hi ha s hs) d)
    (by
      filter_upwards [hDNN,physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
        with ω hi hg ha s hs d
      exact C.private₁ ω hg s (hi ha s hs) d)
  have hO := ordinary_certificate_native_general (viewCount Γ) P (E)
    C.data C.reads C.pause (fun _ ↦ k) hHa
    (fun _ ↦ k) (fun ω ↦ label ω k) correct AO
    (hr.mono fun _ h ha ↦ (h ha.1.2).1)
    (hr.mono fun _ h ha ↦ by simpa only [NNReal.coe_natCast] using (h ha.1.2).2.1)
    (hc.mono fun _ h _ ↦ by simpa only [NNReal.coe_natCast] using h)
    (hiO.mono fun _ h ha ↦ by simpa only [NNReal.coe_natCast] using h ha)
  have hpO := ordinary_certificate_price_general_ae (viewCount Γ) P hs (E) hτ hHa hAO
    (by
      filter_upwards [hONN,physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
        with ω hi hg ha s hs0 hs1 d
      exact C.ordinaryCaps ω hg s (correct ω) (hi ha s ⟨hs0,hs1⟩) d)
  have hpo : 0 ≤ ordinaryPrice (viewCount Γ) P.K P.parameters.σ := by
    unfold ordinaryPrice
    positivity
  have hps : 0 ≤ couplingPrice (viewCount Γ) P σs := by
    have hb := bias_nonneg (viewCount Γ) P
    unfold couplingPrice
    refine le_min zero_le_one (add_nonneg ?_ (div_nonneg (by linarith) (Real.sqrt_nonneg _)))
    unfold drawPrice
    have hcount : 0 ≤ (viewCount Γ : ℝ)+4-2 := by
      linarith [Nat.cast_nonneg (α := ℝ) (viewCount Γ)]
    exact le_min zero_le_one (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hcount) (Real.exp_pos _).le)
      (by positivity)) (by positivity))
  refine ⟨?_,?_⟩
  · have he : A ∩ (cert k)ᶜ=(AD ∩ dcᶜ) ∪ (AO ∩ ex) := by
      ext ω
      change (ω ∈ A ∧ ¬ ((ω ∈ D ∧ ω ∈ dc) ∨ (ω ∉ D ∧ ω ∉ ex))) ↔
        ((ω ∈ A ∧ ω ∈ D) ∧ ω ∉ dc) ∨ ((ω ∈ A ∧ ω ∉ D) ∧ ω ∈ ex)
      tauto
    change E.ground.μ.real (A ∩ (cert k)ᶜ) ≤ _
    rw [he]
    have hd := hD.1.trans (mul_le_mul_of_nonneg_left
      (show E.ground.μ.real AD ≤ E.ground.μ.real (context ∩ D) from
        measureReal_mono (fun _ h ↦ ⟨h.1.1,h.2⟩)) hps)
    have ho := hpO.trans (mul_le_mul_of_nonneg_left
      (show E.ground.μ.real AO ≤ E.ground.μ.real (context ∩ Dᶜ) from
        measureReal_mono (fun _ h ↦ ⟨h.1.1,h.2⟩)) hpo)
    change E.ground.μ.real (AD ∩ dcᶜ) ≤
      couplingPrice (viewCount Γ) P σs*E.ground.μ.real (context ∩ D) at hd
    change E.ground.μ.real (AO ∩ ex) ≤
      ordinaryPrice (viewCount Γ) P.K P.parameters.σ*E.ground.μ.real (context ∩ Dᶜ) at ho
    exact (measureReal_union_le _ _).trans (by linarith)
  · filter_upwards [hr,hD.2,hO] with ω hready hd ho hω
    have ha : ω ∈ A := ⟨hω.1,hω.2.1⟩
    have hprev := hready ha.2
    by_cases hm : ω ∈ D
    · have hdc : ω ∈ dc := by
        rcases hω.2.2 with hd | ho
        · exact hd.2
        · exact (ho.1 hm).elim
      have hn := hd ⟨⟨ha,hm⟩,hdc⟩
      have hmode : (state ω k).view=draw := hm
      dsimp only at hmode
      have hl : label ω (k+1)=drawPort (bits k ω) := by
        change (if (state ω k).view=draw then if bits k ω then 2 else 1
          else viewPort (state ω k).view)=_
        dsimp only
        rw [ite_eq_left hmode]
        rfl
      dsimp only at hl
      have hb : actualBit ((E).supportHistory ω) ((k : ℝ)+1)=bits k ω := by
        simpa only [NNReal.coe_natCast,idealBit] using hn.2
      have hev : ((((E).supportHistory ω).native (E).horizon false).search (k+1)).event=
          some ((k : ℝ)+1,drawPort (actualBit ((E).supportHistory ω) ((k : ℝ)+1))) := by
        simpa only [NNReal.coe_natCast] using hn.1.2.1
      have hp := receivedPaper_next (E) initial (drawDecode bit start table) ω k
        ((k : ℝ)+1) (drawPort (actualBit ((E).supportHistory ω) ((k : ℝ)+1))) hev
      rw [hprev.2.2,hb] at hp
      have hs' := ideal_step initial draw bit start table (fun j ↦ bits j ω) k
      rw [hl] at hs'
      refine ⟨⟨?_,?_,hp.trans hs'⟩,?_⟩
      · simpa only [NNReal.coe_natCast,Nat.cast_add,Nat.cast_one] using hn.1.1
      · rw [hb,← hl] at hev
        simpa only [Nat.cast_add,Nat.cast_one] using hev
      · change (if (state ω k).view=draw then _ else _)
        dsimp only
        rw [ite_eq_left hmode]
        exact ⟨hn.1,hb⟩
    · have hex : ω ∉ ex := by
        rcases hω.2.2 with hd | ho
        · exact (hm hd.1).elim
        · exact ho.2
      have hn := ho ⟨⟨ha,hm⟩,hex⟩
      have hmode : (state ω k).view≠draw := hm
      dsimp only at hmode
      have hl : label ω (k+1)=correct ω := by
        change (if (state ω k).view=draw then if bits k ω then 2 else 1
          else viewPort (state ω k).view)=_
        dsimp only
        rw [ite_eq_right hmode]
      dsimp only at hl
      have hev : ((((E).supportHistory ω).native (E).horizon false).search (k+1)).event=
          some ((k : ℝ)+1,correct ω) := by
        simpa only [NNReal.coe_natCast] using hn.2.1
      have hp := receivedPaper_next (E) initial (drawDecode bit start table) ω k
        ((k : ℝ)+1) (correct ω) hev
      rw [hprev.2.2] at hp
      have hs' := ideal_step initial draw bit start table (fun j ↦ bits j ω) k
      rw [hl] at hs'
      refine ⟨⟨?_,?_,hp.trans hs'⟩,?_⟩
      · simpa only [NNReal.coe_natCast,Nat.cast_add,Nat.cast_one] using hn.1
      · rw [← hl] at hev
        simpa only [Nat.cast_add,Nat.cast_one] using hev
      · change (if (state ω k).view=draw then _ else _)
        dsimp only
        rw [ite_eq_right hmode]
        exact hn

end
end MindFormal.A695LogicPaper.PrivatePaper
