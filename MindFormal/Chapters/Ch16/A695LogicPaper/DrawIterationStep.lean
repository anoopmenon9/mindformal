import MindFormal.Chapters.Ch16.A695LogicPaper.DrawIterationEvents
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawCertificateAE
import MindFormal.Chapters.Ch16.A695LogicPaper.DrawPrepared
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
  (ground : EquationGround Ω (PageFamily.Coord (viewCount Γ+4)))
  (complete : CompletedEquationGround ground) (H : ℝ≥0)
  (v : Fin (viewCount Γ+4) → PageFamily.Values)
  (initial : Tape Γ) (draw : View Γ) (bit : Bool → Γ)
  (start : Command Γ) (table : View Γ → Command Γ)

local notation "E" => drawExperiment P σs hs ground complete H v initial draw bit start table
local notation "bits" => idealBit P σs (E)
local notation "state" => fun (ω : Ω) ↦ idealTape initial draw bit start table (fun j ↦ bits j ω)
local notation "label" => fun (ω : Ω) ↦ idealLabel initial draw bit start table (fun j ↦ bits j ω)
local notation "paper" => receivedPaper (E) initial (drawDecode bit start table)
local notation "mode" => drawInvocation P σs (E) initial draw bit start table
local notation "cert" => programCertificate P σs (E) initial draw bit start table

def programReady (k : ℕ) (ω : Ω) : Prop :=
  Entry (viewCount Γ) P ((E).supportHistory ω) (k : ℝ) ∧
    ((((E).supportHistory ω).native H false).search k).event=some ((k : ℝ),label ω k) ∧
    paper ω k=state ω k

/-- The complete block record retains IV for every competitor as well as
the actual V command, the bit coupling and the full physical exit. -/
def programStepRecord (k : ℕ) (ω : Ω) : Prop :=
  if (state ω k).view=draw then
    drawExit (viewCount Γ) P (E) (fun _ ↦ k) (fun _ ↦ k) ω ∧
      actualBit ((E).supportHistory ω) ((k : ℝ)+1)=bits k ω
  else ordinaryExit (viewCount Γ) P (E) (fun _ ↦ k) (fun _ ↦ k)
    (fun ω ↦ viewPort (state ω k).view) ω

/-- One induction step derives the price and next physical state from the
known successful prefix. The ready premise is discharged by induction below;
neither a desired act nor re-entry is assumed for the new block. -/
theorem program_native_step (k : ℕ) (hH : (k : ℝ≥0)+1 ≤ H)
    (context : Set Ω) (hcontext : MeasurableSet[ground.filtration k] context)
    (hr : ∀ᵐ ω ∂ground.μ,ω ∈ prefixEvent cert k →
      programReady P σs hs ground complete H v initial draw bit start table k ω) :
    ground.μ.real ((context ∩ prefixEvent cert k) ∩ (cert k)ᶜ) ≤
      ordinaryPrice (viewCount Γ) P.K P.parameters.σ*ground.μ.real (context ∩ (mode k)ᶜ)+
      couplingPrice (viewCount Γ) P σs*ground.μ.real (context ∩ mode k) ∧
    ∀ᵐ ω ∂ground.μ,ω ∈ context ∩ prefixEvent cert (k+1) →
      programReady P σs hs ground complete H v initial draw bit start table (k+1) ω ∧
        programStepRecord P σs hs ground complete H v initial draw bit start table k ω := by
  let := ground.probability
  let A := context ∩ prefixEvent cert k
  let D := mode k
  let AD := A ∩ D
  let AO := A ∩ Dᶜ
  let dc := drawCertificate (viewCount Γ) P σs (E) (fun _ ↦ k)
  let ex := (E).ownExcursion (pricedRows (viewCount Γ)) (pricedBudget (viewCount Γ) P.K)
    (fun _ ↦ k) 1
  let correct := fun ω ↦ viewPort (state ω k).view
  have hτ := isStoppingTime_const ground.filtration (k : ℝ≥0)
  have hAm : MeasurableSet[ground.filtration k] A :=
    hcontext.inter (program_prefix_known P σs (E) initial draw bit start table k)
  have hDm : MeasurableSet[ground.filtration k] D :=
    draw_invocation_known P σs (E) initial draw bit start table k
  have hAD : MeasurableSet[hτ.measurableSpace] AD := by
    change MeasurableSet[(isStoppingTime_const ground.filtration (k : ℝ≥0)).measurableSpace] AD
    rw [IsStoppingTime.measurableSpace_const]
    exact hAm.inter hDm
  have hAO : MeasurableSet[hτ.measurableSpace] AO := by
    change MeasurableSet[(isStoppingTime_const ground.filtration (k : ℝ≥0)).measurableSpace] AO
    rw [IsStoppingTime.measurableSpace_const]
    exact hAm.inter hDm.compl
  have hHa : ∀ᵐ ω ∂ground.μ,(k : ℝ≥0)+1 ≤ H := Filter.Eventually.of_forall fun _ ↦ hH
  have hHr : (k : ℝ)+1 ≤ H := by exact_mod_cast hH
  have hc : ∀ᵐ ω ∂ground.μ,∀ t ∈ Icc (0 : ℝ) 1,
      ∃ fg : Finset (Fin (viewCount Γ+4)),1 ≤ fg.card ∧ fg.card ≤ 2 ∧
        ((E).supportHistory ω).input ((k : ℝ)+t)=sensoryCode (viewCount Γ) fg := by
    filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
      with ω hg t ht
    exact draw_input_code P σs hs ground complete H v initial draw bit start table ω hg
      ((k : ℝ)+t) ⟨by linarith [Nat.cast_nonneg (α := ℝ) k,ht.1],by linarith [ht.2]⟩
  have hiD : ∀ᵐ ω ∂ground.μ,ω ∈ AD → ∀ t ∈ Ioc (0 : ℝ) 1,
      ((E).supportHistory ω).input ((k : ℝ)+t)=sensoryCode (viewCount Γ)
        ({1,2} : Finset (Fin (viewCount Γ+4))) := by
    filter_upwards [hr,physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
      with ω hω hg ha
    have hh := hω ha.1.2
    apply draw_display_after_act P σs hs ground complete H v initial draw bit start table
      ω hg (Nat.cast_nonneg k) hHr k (label ω k) hh.2.1
    change (paper ω k).view=draw
    rw [hh.2.2]
    exact ha.2
  have hiO : ∀ᵐ ω ∂ground.μ,ω ∈ AO → ∀ t ∈ Ioc (0 : ℝ) 1,
      ((E).supportHistory ω).input ((k : ℝ)+t)=sensoryCode (viewCount Γ) {correct ω} := by
    filter_upwards [hr,physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
      with ω hω hg ha
    have hh := hω ha.1.2
    have hd : (paper ω k).view≠draw := by rw [hh.2.2]; exact ha.2
    have hi := ordinary_display_after_act P σs hs ground complete H v initial draw bit start table
      ω hg (Nat.cast_nonneg k) hHr k (label ω k) hh.2.1 hd
    change ∀ t ∈ Ioc (0 : ℝ) 1,((E).supportHistory ω).input ((k : ℝ)+t)=
      sensoryCode (viewCount Γ) {viewPort (paper ω k).view} at hi
    rw [hh.2.2] at hi
    exact hi
  have hD := draw_certificate_ae (viewCount Γ) P hs (E) rfl hτ hHa
    (fun _ ↦ k) (fun ω ↦ label ω k) hAD
    (hr.mono fun _ h ha ↦ (h ha.1.2).1)
    (hr.mono fun _ h ha ↦ by simpa only [drawExperiment,NNReal.coe_natCast] using (h ha.1.2).2.1)
    (hc.mono fun _ h _ ↦ by simpa only [NNReal.coe_natCast] using h)
    (hiD.mono fun _ h ha ↦ by simpa only [NNReal.coe_natCast] using h ha)
  have hO := ordinary_certificate_native (viewCount Γ) P (E) rfl (fun _ ↦ k) hHa
    (fun _ ↦ k) (fun ω ↦ label ω k) correct AO
    (hr.mono fun _ h ha ↦ (h ha.1.2).1)
    (hr.mono fun _ h ha ↦ by simpa only [drawExperiment,NNReal.coe_natCast] using (h ha.1.2).2.1)
    (hc.mono fun _ h _ ↦ by simpa only [NNReal.coe_natCast] using h)
    (hiO.mono fun _ h ha ↦ by simpa only [NNReal.coe_natCast] using h ha)
  have hpO := ordinary_certificate_price_ae (viewCount Γ) P hs (E) rfl hτ hHa hAO correct
    (hiO.mono fun _ h ha ↦ by simpa only [NNReal.coe_natCast] using h ha)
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
    change ground.μ.real (A ∩ (cert k)ᶜ) ≤ _
    rw [he]
    have hd := hD.1.trans (mul_le_mul_of_nonneg_left
      (show ground.μ.real AD ≤ ground.μ.real (context ∩ D) from
        measureReal_mono (fun _ h ↦ ⟨h.1.1,h.2⟩)) hps)
    have ho := hpO.trans (mul_le_mul_of_nonneg_left
      (show ground.μ.real AO ≤ ground.μ.real (context ∩ Dᶜ) from
        measureReal_mono (fun _ h ↦ ⟨h.1.1,h.2⟩)) hpo)
    change ground.μ.real (AD ∩ dcᶜ) ≤
      couplingPrice (viewCount Γ) P σs*ground.μ.real (context ∩ D) at hd
    change ground.μ.real (AO ∩ ex) ≤
      ordinaryPrice (viewCount Γ) P.K P.parameters.σ*ground.μ.real (context ∩ Dᶜ) at ho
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
        simpa only [drawExperiment,Nat.cast_add,Nat.cast_one] using hev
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
        simpa only [drawExperiment,Nat.cast_add,Nat.cast_one] using hev
      · change (if (state ω k).view=draw then _ else _)
        dsimp only
        rw [ite_eq_right hmode]
        exact hn

end
end MindFormal.A695LogicPaper.PrivatePaper
