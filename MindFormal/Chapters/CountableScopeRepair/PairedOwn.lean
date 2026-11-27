import MindFormal.Chapters.CountableScopeRepair.Definitions
import MindFormal.Chapters.CountableScopeRepair.OwnFinite
import MindFormal.Chapters.Ch12.LeadConfidence.Certificate
import MindFormal.Chapters.Ch12.LeadConfidence.FiniteIntervals
import MindFormal.Example.LeadConfidence.Nonanswer
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.CountableScopeRepair
noncomputable section
open LeadConfidence Set MeasureTheory ProbabilityTheory Judgment ItoFiltration Transactions
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J] [DecidableEq J]

/-- OC1.17 on two original completed experiments. Both interval bounds are
proved from their complete coefficient certificates before the strict margin
is applied; the actual accuracy or mean gap is never a premise. -/
theorem paired_own_gap (Eh : NativeHistory Ω N n T Λ J)
    {Hh : ℝ≥0} (hHh : Hh ≤ Eh.horizon) (favh rivh : Fin N) (jh : J) (υh : ℝ)
    (Rh hh : ℝ≥0) (hHRh : Hh ≤ Rh) (hhh : 0<hh) (hfrh : favh ≠ rivh) (hυh : υh ≠ 0)
    {ah Xh Xrh Wh vh : ℝ} (haxh : ah ≤ Xh) (hxrh : Xh ≤ Xrh)
    (Fwh : WriterIndex N n T → ℝ) (bh Vh : InnovationIndex N n T → ℝ)
    (hFh : ∀ c, 0 ≤ Fwh c) (hbh : ∀ c, 0 ≤ bh c) (hVh : ∀ c, 0 ≤ Vh c)
    (hposh : ∀ c, Vh c ≠ 0 → 0 < bh c)
    (caph : Set Ω) (hcapmh : MeasurableSet caph) {εh : ℝ}
    (hcaph : 1-εh ≤ Eh.ground.μ.real caph)
    (readh : ∀ ω ∈ caph, ∀ t ∈ Icc (0:ℝ) Hh, ∀ i ∈ ({favh,rivh}:Set (Fin N)),
      0 ≤ (Eh.supportHistory ω).reads.guards false ((Eh.supportHistory ω).realPath t) i ↔
        ah ≤ mindActivity ((Eh.supportHistory ω).state t) i)
    (starth : ∀ ω ∈ caph, ∀ i ∈ ({favh,rivh}:Set (Fin N)), mindActivity ((Eh.supportHistory ω).state 0) i<ah)
    (rstarth : ∀ ω ∈ caph, ∀ i l, mindTrace ((Eh.supportHistory ω).state 0) i l ≤ Xrh)
    (xcaph : ∀ ω ∈ caph, ∀ i, i ∉ ({favh,rivh}:Set (Fin N)) →
      max (mindActivity ((Eh.supportHistory ω).state 0) i) (1-Eh.mind.activity.g)+2*bh (.inr i) ≤ Xh)
    (coeffh : ∀ ω ∈ caph, ∀ t ≤ Hh, ∀ s, InCorridorBox 0 Xh Xrh Wh vh s → ∀ c,
      |assembledDrift (Eh.supportHistory ω).data ((Eh.supportHistory ω).input t)
        ((Eh.supportHistory ω).pulse t) s (writerCoord c)| ≤ Fwh c)
    (closeh : ∀ ω ∈ caph, ∀ c,
      |(Eh.supportHistory ω).state 0 (writerCoord c)|+Fwh c*Hh+bh (.inl c)<writerCap Wh vh c)
    (Zbarh dZh : Fin N → ℝ) (hbarh : ∀ i, 0 ≤ Zbarh i)
    (supportsh : ∀ ω ∈ caph, ∀ t ≤ Hh, ∀ s, InCorridorBox 0 Xh Xrh Wh vh s → ∀ i,
      |assembledInputs (Eh.supportHistory ω).data ((Eh.supportHistory ω).input t)
        ((Eh.supportHistory ω).pulse t) s i-Zbarh i| ≤ dZh i)
    (budgeth : ∀ ω ∈ caph, ∀ c, comparisonBracket Eh (coordinateRead (innovationCoord c))
      (fun k ↦ haveI := Eh.ground.probability;
        constRow Eh.horizon (contrastLoading favh rivh jh υh c k))
      (fun ω ↦ min ((Eh.supportHistory ω).hitTime false 0)
        (writerExit Eh.supportHistory writerCoord (writerCap Wh vh) ω)) Hh ω ≤ ENNReal.ofReal (Vh c))
    {Sh dh Lh d₀h dTh bresh dreph delayh : ℝ}
    (hLh : Lh=2*ah-Sh) (heh : 0 ≤ d₀h) (hTh : 0 ≤ dTh) (hresh : 0 ≤ bresh) (hdreph : 0 ≤ dreph)
    (interiorh : 2*(d₀h+dTh+2*bresh)<Lh) (marginh : Lh+4*(d₀h+dTh+2*bresh)<Sh)
    (enterh : ∀ ω ∈ caph, ∀ i ∈ ({favh,rivh}:Set (Fin N)),
      |mindActivity ((Eh.supportHistory ω).state 0) i-Sh/2| ≤ d₀h)
    (referenceh : normalizedTarget Eh.mind.activity.σ Eh.mind.activity.g Zbarh favh=(Sh+dh)/2 ∧
      normalizedTarget Eh.mind.activity.σ Eh.mind.activity.g Zbarh rivh=(Sh-dh)/2)
    (targetBillh : comparisonTargetError Eh.mind.activity.σ Zbarh dZh favh ≤ dTh ∧
      comparisonTargetError Eh.mind.activity.σ Zbarh dZh rivh ≤ dTh)
    (residualBillh : bh (.inr favh) ≤ bresh ∧ bh (.inr rivh) ≤ bresh)
    (excludeh : ∀ ω ∈ caph, ∀ s : PhysicalState N n T Λ, InCorridorBox 0 Xh Xrh Wh vh s.val →
      (∀ i, i ∉ ({favh,rivh}:Set (Fin N)) → mindActivity s.val i ≤
        max (mindActivity ((Eh.supportHistory ω).state 0) i)
          (normalizedTarget Eh.mind.activity.σ Eh.mind.activity.g Zbarh i+
            comparisonTargetError Eh.mind.activity.σ Zbarh dZh i)+2*bh (.inr i)) →
      ∀ i, i ∉ ({favh,rivh}:Set (Fin N)) → (Eh.supportHistory ω).reads.guards false s i<0)
    (sloth : Ω → ℕ) (ellh : Fin N → ℝ) (bandh : Set (Fin N)) (Ih : Set ℝ)
    (Fh : ℝ → ℝ) (LFh : ℝ≥0) (liph : LipschitzOnWith LFh Fh (Ici 0))
    (scaleh : Fh Lh ∈ Icc (1/2:ℝ) 1)
    (rangeh : ∀ k ∈ bandh, ellh k ∈ Icc (1/2:ℝ) 1)
    (binh : Icc (Fh Lh-(2*LFh*(d₀h+dTh+2*bresh)+dreph))
      (Fh Lh+(2*LFh*(d₀h+dTh+2*bresh)+dreph)) ⊆ Ih)
    (reporth : ∀ ω ∈ caph, ∀ t w,
      (((Eh.supportHistory ω).native Hh false).search 0).event=some (t,w) →
      w ∈ ({favh,rivh}:Set (Fin N)) →
      ∃ tr k, Eh.supportRecord Rh false (sloth ω) ω=(tr,Sum.inl k) ∧ k ∈ bandh ∧
        t ≤ tr ∧ tr ≤ t+delayh ∧
        |ellh k-Fh (|mindActivity ((Eh.supportHistory ω).state t) favh-
          mindActivity ((Eh.supportHistory ω).state t) rivh|)| ≤ dreph)
    (slot_measurableh : Measurable sloth) (bin_measurableh : MeasurableSet Ih)
    (pricedh : min 1 (εh+∑ c,bracketPrice (bh c) (Vh c))+
      ScalarExit.blockBill Eh.mind.activity.ν dh υh (Lh+2*(d₀h+dTh+2*bresh)) Hh hh<1)
    (Ee : NativeHistory Ω N n T Λ J)
    {He : ℝ≥0} (hHe : He ≤ Ee.horizon) (fave rive : Fin N) (je : J) (υe : ℝ)
    (Re he : ℝ≥0) (hHRe : He ≤ Re) (hhe : 0<he) (hfre : fave ≠ rive) (hυe : υe ≠ 0)
    {ae Xe Xre We ve : ℝ} (haxe : ae ≤ Xe) (hxre : Xe ≤ Xre)
    (Fwe : WriterIndex N n T → ℝ) (be Ve : InnovationIndex N n T → ℝ)
    (hFe : ∀ c, 0 ≤ Fwe c) (hbe : ∀ c, 0 ≤ be c) (hVe : ∀ c, 0 ≤ Ve c)
    (hpose : ∀ c, Ve c ≠ 0 → 0 < be c)
    (cape : Set Ω) (hcapme : MeasurableSet cape) {εe : ℝ}
    (hcape : 1-εe ≤ Ee.ground.μ.real cape)
    (reade : ∀ ω ∈ cape, ∀ t ∈ Icc (0:ℝ) He, ∀ i ∈ ({fave,rive}:Set (Fin N)),
      0 ≤ (Ee.supportHistory ω).reads.guards false ((Ee.supportHistory ω).realPath t) i ↔
        ae ≤ mindActivity ((Ee.supportHistory ω).state t) i)
    (starte : ∀ ω ∈ cape, ∀ i ∈ ({fave,rive}:Set (Fin N)), mindActivity ((Ee.supportHistory ω).state 0) i<ae)
    (rstarte : ∀ ω ∈ cape, ∀ i l, mindTrace ((Ee.supportHistory ω).state 0) i l ≤ Xre)
    (xcape : ∀ ω ∈ cape, ∀ i, i ∉ ({fave,rive}:Set (Fin N)) →
      max (mindActivity ((Ee.supportHistory ω).state 0) i) (1-Ee.mind.activity.g)+2*be (.inr i) ≤ Xe)
    (coeffe : ∀ ω ∈ cape, ∀ t ≤ He, ∀ s, InCorridorBox 0 Xe Xre We ve s → ∀ c,
      |assembledDrift (Ee.supportHistory ω).data ((Ee.supportHistory ω).input t)
        ((Ee.supportHistory ω).pulse t) s (writerCoord c)| ≤ Fwe c)
    (closee : ∀ ω ∈ cape, ∀ c,
      |(Ee.supportHistory ω).state 0 (writerCoord c)|+Fwe c*He+be (.inl c)<writerCap We ve c)
    (Zbare dZe : Fin N → ℝ) (hbare : ∀ i, 0 ≤ Zbare i)
    (supportse : ∀ ω ∈ cape, ∀ t ≤ He, ∀ s, InCorridorBox 0 Xe Xre We ve s → ∀ i,
      |assembledInputs (Ee.supportHistory ω).data ((Ee.supportHistory ω).input t)
        ((Ee.supportHistory ω).pulse t) s i-Zbare i| ≤ dZe i)
    (budgete : ∀ ω ∈ cape, ∀ c, comparisonBracket Ee (coordinateRead (innovationCoord c))
      (fun k ↦ haveI := Ee.ground.probability;
        constRow Ee.horizon (contrastLoading fave rive je υe c k))
      (fun ω ↦ min ((Ee.supportHistory ω).hitTime false 0)
        (writerExit Ee.supportHistory writerCoord (writerCap We ve) ω)) He ω ≤ ENNReal.ofReal (Ve c))
    {Se de Le d₀e dTe brese drepe delaye : ℝ}
    (hLe : Le=2*ae-Se) (hee : 0 ≤ d₀e) (hTe : 0 ≤ dTe) (hrese : 0 ≤ brese) (hdrepe : 0 ≤ drepe)
    (interiore : 2*(d₀e+dTe+2*brese)<Le) (margine : Le+4*(d₀e+dTe+2*brese)<Se)
    (entere : ∀ ω ∈ cape, ∀ i ∈ ({fave,rive}:Set (Fin N)),
      |mindActivity ((Ee.supportHistory ω).state 0) i-Se/2| ≤ d₀e)
    (referencee : normalizedTarget Ee.mind.activity.σ Ee.mind.activity.g Zbare fave=(Se+de)/2 ∧
      normalizedTarget Ee.mind.activity.σ Ee.mind.activity.g Zbare rive=(Se-de)/2)
    (targetBille : comparisonTargetError Ee.mind.activity.σ Zbare dZe fave ≤ dTe ∧
      comparisonTargetError Ee.mind.activity.σ Zbare dZe rive ≤ dTe)
    (residualBille : be (.inr fave) ≤ brese ∧ be (.inr rive) ≤ brese)
    (excludee : ∀ ω ∈ cape, ∀ s : PhysicalState N n T Λ, InCorridorBox 0 Xe Xre We ve s.val →
      (∀ i, i ∉ ({fave,rive}:Set (Fin N)) → mindActivity s.val i ≤
        max (mindActivity ((Ee.supportHistory ω).state 0) i)
          (normalizedTarget Ee.mind.activity.σ Ee.mind.activity.g Zbare i+
            comparisonTargetError Ee.mind.activity.σ Zbare dZe i)+2*be (.inr i)) →
      ∀ i, i ∉ ({fave,rive}:Set (Fin N)) → (Ee.supportHistory ω).reads.guards false s i<0)
    (slote : Ω → ℕ) (elle : Fin N → ℝ) (bande : Set (Fin N)) (Ie : Set ℝ)
    (Fe : ℝ → ℝ) (LFe : ℝ≥0) (lipe : LipschitzOnWith LFe Fe (Ici 0))
    (scalee : Fe Le ∈ Icc (1/2:ℝ) 1)
    (rangee : ∀ k ∈ bande, elle k ∈ Icc (1/2:ℝ) 1)
    (bine : Icc (Fe Le-(2*LFe*(d₀e+dTe+2*brese)+drepe))
      (Fe Le+(2*LFe*(d₀e+dTe+2*brese)+drepe)) ⊆ Ie)
    (reporte : ∀ ω ∈ cape, ∀ t w,
      (((Ee.supportHistory ω).native He false).search 0).event=some (t,w) →
      w ∈ ({fave,rive}:Set (Fin N)) →
      ∃ tr k, Ee.supportRecord Re false (slote ω) ω=(tr,Sum.inl k) ∧ k ∈ bande ∧
        t ≤ tr ∧ tr ≤ t+delaye ∧
        |elle k-Fe (|mindActivity ((Ee.supportHistory ω).state t) fave-
          mindActivity ((Ee.supportHistory ω).state t) rive|)| ≤ drepe)
    (slot_measurablee : Measurable slote) (bin_measurablee : MeasurableSet Ie)
    (pricede : min 1 (εe+∑ c,bracketPrice (be c) (Ve c))+
      ScalarExit.blockBill Ee.mind.activity.ν de υe (Le+2*(d₀e+dTe+2*brese)) He he<1) :
    let εtotalh := min 1 (εh+∑ c,bracketPrice (bh c) (Vh c))+ScalarExit.blockBill Eh.mind.activity.ν dh υh (Lh+2*(d₀h+dTh+2*bresh)) Hh hh
    let πph := min 1 ((ScalarExit.probability (Eh.mind.activity.ν/(4*υh^2)) dh (-Lh-2*(d₀h+dTh+2*bresh)) (Lh-2*(d₀h+dTh+2*bresh)) 0+εtotalh)/(1-εtotalh))
    let Dh := feeCompleted Eh Rh (fun _ ↦ favh) (fun _ ↦ rivh) (fun _ ↦ 0) sloth bandh delayh ∩ (feeRating Eh Rh sloth ellh) ⁻¹' Ih
    let Ch := {ω | (feeAnswerRecord Eh Rh (fun _ ↦ favh) (fun _ ↦ rivh) (fun _ ↦ 0) ω).2=Sum.inl favh}
    let Qh := feeRating Eh Rh sloth ellh
    let DQh := (2*LFh*(d₀h+dTh+2*bresh)+dreph+εtotalh/2)/(1-εtotalh)
    let εtotale := min 1 (εe+∑ c,bracketPrice (be c) (Ve c))+ScalarExit.blockBill Ee.mind.activity.ν de υe (Le+2*(d₀e+dTe+2*brese)) He he
    let πme := max 0 (ScalarExit.probability (Ee.mind.activity.ν/(4*υe^2)) de (-Le+2*(d₀e+dTe+2*brese)) (Le+2*(d₀e+dTe+2*brese)) 0-εtotale)
    let De := feeCompleted Ee Re (fun _ ↦ fave) (fun _ ↦ rive) (fun _ ↦ 0) slote bande delaye ∩ (feeRating Ee Re slote elle) ⁻¹' Ie
    let Ce := {ω | (feeAnswerRecord Ee Re (fun _ ↦ fave) (fun _ ↦ rive) (fun _ ↦ 0) ω).2=Sum.inl fave}
    let Qe := feeRating Ee Re slote elle
    let DQe := (2*LFe*(d₀e+dTe+2*brese)+drepe+εtotale/2)/(1-εtotale)
    ∀ m : ℝ, Fh Lh=Fe Le → m ≤ πme-πph-DQe-DQh →
      0<Eh.ground.μ.real Dh ∧ 0<Ee.ground.μ.real De ∧
      m ≤ ((∫ ω in Dh,Qh ω ∂Eh.ground.μ)/Eh.ground.μ.real Dh-Eh.ground.μ.real (Dh ∩ Ch)/Eh.ground.μ.real Dh)-
        ((∫ ω in De,Qe ω ∂Ee.ground.μ)/Ee.ground.μ.real De-Ee.ground.μ.real (De ∩ Ce)/Ee.ground.μ.real De) := by
  have hard := own_finite_intervals Eh hHh favh rivh jh υh Rh hh hHRh hhh hfrh hυh haxh hxrh Fwh bh Vh hFh hbh hVh hposh caph hcapmh hcaph readh starth rstarth xcaph coeffh closeh Zbarh dZh hbarh supportsh budgeth hLh heh hTh hresh hdreph interiorh marginh enterh referenceh targetBillh residualBillh excludeh sloth ellh bandh Ih Fh LFh liph scaleh rangeh binh reporth slot_measurableh bin_measurableh pricedh
  have easy := own_finite_intervals Ee hHe fave rive je υe Re he hHRe hhe hfre hυe haxe hxre Fwe be Ve hFe hbe hVe hpose cape hcapme hcape reade starte rstarte xcape coeffe closee Zbare dZe hbare supportse budgete hLe hee hTe hrese hdrepe interiore margine entere referencee targetBille residualBille excludee slote elle bande Ie Fe LFe lipe scalee rangee bine reporte slot_measurablee bin_measurablee pricede
  dsimp only
  intro m matched strict
  refine ⟨hard.2.1,easy.2.1,strict.trans ?_⟩
  have hh := paired_gap_margin hard.2.2.2.2.1 easy.2.2.2.2.1 hard.2.2.2.1 easy.2.2.1
  rw [matched,sub_self,zero_add] at hh
  exact hh

end
end MindFormal.CountableScopeRepair
