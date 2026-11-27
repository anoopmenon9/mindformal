import MindFormal.Chapters.Ch12.FeeCalibrated
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.Judgment
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The learned common-cost comparison on the same cue/key population.
Each arm's completion, answer and rating error are derived on its own run;
the paired conclusion pays both bills without independence. -/
theorem fee_calibration_reversal
    (fav riv key : Ω → Fin N) (F : ℝ → ℝ)
    (E : (arm : Bool) → StateExperiment Ω N n T Λ J)
    (H : (arm : Bool) → ℝ≥0)
    (hH : (arm : Bool) → (H arm) ≤ (E arm).horizon)
    (stream : (arm : Bool) → Set Ω)
    (hstream : (arm : Bool) → MeasurableSet (stream arm))
    (failure : (arm : Bool) → ℝ)
    (hmass : (arm : Bool) → 1-(failure arm) ≤ (E arm).ground.μ.real (stream arm))
    (X Xr rw rv KW Kv bx bW bv lam : (arm : Bool) → ℝ)
    (allowance loading : (arm : Bool) → CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : (arm : Bool) → ∀ c, 0 < (allowance arm) c)
    (hax : (arm : Bool) → ∀ i, (allowance arm) (.inr (.inl i)) ≤ (bx arm))
    (haW : (arm : Bool) → ∀ i j, (allowance arm) (.inl (i,j)) ≤ (bW arm))
    (hav : (arm : Bool) → ∀ i b a, (allowance arm) (.inr (.inr (.inl (i,b,a)))) ≤ (bv arm))
    (htrace : (arm : Bool) → (X arm) ≤ (Xr arm))
    (htrace0 : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i l, mindTrace ((E arm).start.state ω).val i l ≤ (Xr arm))
    (hrate : (arm : Bool) → ∀ l, (E arm).mind.drift.rate l ≤ (lam arm))
    (hKW : (arm : Bool) → 0 ≤ (KW arm))
    (hKv : (arm : Bool) → 0 ≤ (Kv arm))
    (relation : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0 : ℝ) (H arm), ∀ s,
      InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift (E arm).mind.drift (((E arm).supportHistory ω).input t) q s (.inl (i,j))| ≤ (KW arm))
    (value : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0 : ℝ) (H arm), ∀ s,
      InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift (E arm).mind.drift (((E arm).supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ (Kv arm))
    (amplitude : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0 : ℝ) (H arm), ∀ s,
      PhysicalMindState s → InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, ((E arm).mind.amplitude (s,((E arm).supportHistory ω).input t,q) c j)^2 ≤ (loading arm) c^2)
    (hcloseW : (arm : Bool) → (KW arm)*(H arm)+(bW arm) < (rw arm))
    (hclosev : (arm : Bool) → (Kv arm)*(H arm)+(bv arm) < (rv arm))
    (hclosex : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i,
      max (mindActivity ((E arm).start.state ω).val i) (1-(E arm).mind.drift.activity.g)+2*(bx arm) ≤ (X arm))
    (r : (arm : Bool) → Ω → ℝ)
    (hr : (arm : Bool) → ∀ ω ∈ (stream arm), 0 ≤ (r arm) ω)
    (output : (arm : Bool) → ∀ ω ∈ (stream arm), (E arm).mind.reads.outputs (fav ω)=true ∧ (E arm).mind.reads.outputs (riv ω)=true)
    (Tf Tr χ dx dχ : (arm : Bool) → ℝ)
    (hTr : (arm : Bool) → 0 < (Tr arm))
    (hTf : (arm : Bool) → (Tr arm) < (Tf arm))
    (he : (arm : Bool) → 0 < (dx arm)+(dχ arm))
    (hχ : (arm : Bool) → (dx arm)+(dχ arm) < (χ arm))
    (hreach : (arm : Bool) → (χ arm)+((dx arm)+(dχ arm)) < (Tf arm))
    (margin : (arm : Bool) → ((dx arm)+(dχ arm))*(1+(Tr arm)/(Tf arm)) < (χ arm)*(1-(Tr arm)/(Tf arm)))
    (deadline : (arm : Bool) → ∀ ω ∈ (stream arm), (r arm) ω+passageTime (E arm).mind.activity.ν (Tf arm) 0 ((χ arm)+((dx arm)+(dχ arm))) ≤ (H arm))
    (answer_release : (arm : Bool) → ∀ ω ∈ (stream arm), (((E arm).supportHistory ω).native (H arm) false).release
      (firstNumberIndex (((E arm).supportHistory ω).native (H arm) false) {fav ω,riv ω} ((r arm) ω)) ≤ (r arm) ω)
    (start startError : (arm : Bool) → Ω → Fin N → ℝ)
    (initial : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i, |mindActivity ((E arm).start.state ω).val i-(start arm) ω i| ≤ (startError arm) ω i)
    (Z d : (arm : Bool) → Ω → ℝ → Fin N → ℝ)
    (hZ : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0:ℝ) (H arm), ∀ i, 0 ≤ (Z arm) ω t i)
    (reference_integrable : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget (E arm).mind.activity.σ (E arm).mind.activity.g ((Z arm) ω t) i) volume 0 (H arm))
    (error_integrable : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError (E arm).mind.activity.σ ((Z arm) ω t) ((d arm) ω t) i) volume 0 (H arm))
    (support : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0:ℝ) (feeCut (E arm) (H arm) fav riv (r arm) ω),
      ∀ s, InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs (E arm).mind.drift (((E arm).supportHistory ω).input t) q s i-(Z arm) ω t i| ≤ (d arm) ω t i)
    (held : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((r arm) ω) (H arm),
      pendingReference (E arm) ((start arm) ω) ((Z arm) ω) (fav ω) t=referenceActivity (E arm).mind.activity.ν (Tf arm) 0 (t-(r arm) ω) ∧
      pendingReference (E arm) ((start arm) ω) ((Z arm) ω) (riv ω) t=referenceActivity (E arm).mind.activity.ν (Tr arm) 0 (t-(r arm) ω))
    (activity_budget : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((r arm) ω) (H arm),
      pendingActivityBill (E arm) ((startError arm) ω) ((Z arm) ω) ((d arm) ω) (allowance arm) (fav ω) t ≤ (dx arm) ∧
      pendingActivityBill (E arm) ((startError arm) ω) ((Z arm) ω) ((d arm) ω) (allowance arm) (riv ω) t ≤ (dx arm))
    (need : (arm : Bool) → ℝ → PhysicalState N n T Λ → Fin N → ℝ)
    (read_shape : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((r arm) ω) (feeCut (E arm) (H arm) fav riv (r arm) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)),
      (E arm).mind.reads.output (physicalReadState i s)=mindActivity s.val i+(E arm).mind.reads.actionBar-(need arm) t s i)
    (requirement_budget : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((r arm) ω) (feeCut (E arm) (H arm) fav riv (r arm) ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)), |(need arm) t s i-(χ arm)| ≤ (dχ arm))
    (LF drep delay : (arm : Bool) → ℝ)
    (hLF : (arm : Bool) → 0 ≤ (LF arm))
    (scale : (arm : Bool) → ∀ Γ, |Γ-(χ arm)*(1-(Tr arm)/(Tf arm))| ≤ ((dx arm)+(dχ arm))*(1+(Tr arm)/(Tf arm)) →
      |F Γ-F ((χ arm)*(1-(Tr arm)/(Tf arm)))| ≤ (LF arm)*|Γ-(χ arm)*(1-(Tr arm)/(Tf arm))|)
    (slot : (arm : Bool) → Ω → ℕ)
    (band : (arm : Bool) → Set (Fin N))
    (report_w : (arm : Bool) → Fin N)
    (ell : (arm : Bool) → Fin N → ℝ)
    (L U : (arm : Bool) → Ω → ℝ)
    (times : (arm : Bool) → ∀ ω ∈ (stream arm), 0 ≤ (L arm) ω ∧ (L arm) ω ≤ (U arm) ω ∧ (U arm) ω ≤ (H arm))
    (reportScore reportError : (arm : Bool) → Ω → ℝ → Fin N → ℝ)
    (report_read : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc (0:ℝ) (H arm),
      ∀ s : PhysicalState N n T Λ, InCorridorBox ((E arm).start.state ω).val (X arm) (Xr arm) (rw arm) (rv arm) s.val → ∀ j,
      |(E arm).mind.reads.output (physicalReadState j s)-(reportScore arm) ω t j| ≤ (reportError arm) ω t j)
    (report_release : (arm : Bool) → ∀ ω ∈ (stream arm),
      (((E arm).supportHistory ω).native (H arm) false).release ((slot arm) ω) ∈ Icc (0:ℝ) ((U arm) ω))
    (before : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Ico (0:ℝ) ((L arm) ω),
      (((E arm).supportHistory ω).native (H arm) false).release ((slot arm) ω) ≤ t → ∀ j,
      (E arm).mind.reads.outputs j=true → (reportScore arm) ω t j+(reportError arm) ω t j < (E arm).mind.reads.actionBar)
    (report_output : (arm : Bool) → (E arm).mind.reads.outputs (report_w arm)=true)
    (qualifies : (arm : Bool) → ∀ ω ∈ (stream arm), (E arm).mind.reads.actionBar ≤ (reportScore arm) ω ((U arm) ω) (report_w arm)-(reportError arm) ω ((U arm) ω) (report_w arm))
    (outside : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ t ∈ Icc ((L arm) ω) ((U arm) ω), ∀ j, (E arm).mind.reads.outputs j=true → j ∉ (band arm) →
      (reportScore arm) ω t j+(reportError arm) ω t j < (E arm).mind.reads.actionBar ∨
      ∃ i ∈ (band arm), (E arm).mind.reads.outputs i=true ∧ (reportScore arm) ω t j+(reportError arm) ω t j < (reportScore arm) ω t i-(reportError arm) ω t i)
    (report_clock : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ ta ∈ Icc
      ((r arm) ω+passageTime (E arm).mind.activity.ν (Tf arm) 0 ((χ arm)-((dx arm)+(dχ arm))))
      ((r arm) ω+passageTime (E arm).mind.activity.ν (Tf arm) 0 ((χ arm)+((dx arm)+(dχ arm)))),
      ta ≤ (L arm) ω ∧ (U arm) ω ≤ ta+(delay arm))
    (bridge : (arm : Bool) → ∀ ω ∈ (stream arm), ∀ ta tr j,
      (E arm).supportRecord (H arm) false
        (firstNumberIndex (((E arm).supportHistory ω).native (H arm) false) {fav ω,riv ω} ((r arm) ω)) ω=(ta,Sum.inl (fav ω)) →
      tr ∈ Icc ((L arm) ω) ((U arm) ω) → j ∈ (band arm) →
      (E arm).supportRecord (H arm) false ((slot arm) ω) ω=(tr,Sum.inl j) →
      |(ell arm) j-F (((E arm).supportHistory ω).x ta (fav ω)-((E arm).supportHistory ω).x ta (riv ω))| ≤ (drep arm))
    (completed_measurable : (arm : Bool) → MeasurableSet (feeCompleted (E arm) (H arm) fav riv (r arm) (slot arm) (band arm) (delay arm)))
    (rating_integrable : (arm : Bool) → IntegrableOn (feeRating (E arm) (H arm) (slot arm) (ell arm)) (feeCompleted (E arm) (H arm) fav riv (r arm) (slot arm) (band arm) (delay arm)) (E arm).ground.μ)
    (labels : (arm : Bool) → ∀ j ∈ (band arm), (ell arm) j ∈ Icc (1/2:ℝ) 1)
    (reference_range : (arm : Bool) → F ((χ arm)*(1-(Tr arm)/(Tf arm))) ∈ Icc (1/2:ℝ) 1)
    (small_failure : (arm : Bool) → min 1 ((failure arm)+∑ c ∈ Finset.univ.filter (fun c ↦ (loading arm) c ≠ 0), 2*Real.exp (-((allowance arm) c^2/(2*(loading arm) c^2*(H arm))))) < 1)
    (rating_budget : (arm : Bool) → 0 ≤ (LF arm)*(((dx arm)+(dχ arm))*(1+(Tr arm)/(Tf arm)))+(drep arm))
    (common_ground : ∀ arm, (E arm).ground.μ=(E false).ground.μ)
    (χ0 γ : ℝ) (dose : Bool → ℝ) (γpos : 0 < γ) (dose_order : dose false < dose true)
    (common_cost : ∀ arm, χ arm=χ0+γ*dose arm)
    (separated :
      let p := (E false).ground.μ.real {ω | key ω=fav ω}
      let ε := fun arm ↦ min 1 (failure arm+∑ c ∈ Finset.univ.filter (fun c ↦ loading arm c ≠ 0), 2*Real.exp (-(allowance arm c^2/(2*loading arm c^2*H arm))))
      let dQ := fun arm ↦ LF arm*((dx arm+dχ arm)*(1+Tr arm/Tf arm))+drep arm
      F (χ false*(1-Tr false/Tf false))+(dQ false+(5/2)*ε false)/(1-ε false) < p ∧
      p < F (χ true*(1-Tr true/Tf true))-(dQ true+(5/2)*ε true)/(1-ε true)) :
    let D := fun arm ↦ feeCompleted (E arm) (H arm) fav riv (r arm) (slot arm) (band arm) (delay arm)
    let Q := fun arm ↦ feeRating (E arm) (H arm) (slot arm) (ell arm)
    let C := fun arm ↦ {ω | (feeAnswerRecord (E arm) (H arm) fav riv (r arm) ω).2=Sum.inl (key ω)}
    let gap := fun arm ↦ (∫ ω in D arm,Q arm ω ∂(E arm).ground.μ)/(E arm).ground.μ.real (D arm)-
      (E arm).ground.μ.real (D arm ∩ C arm)/(E arm).ground.μ.real (D arm)
    let ε := fun arm ↦ min 1 (failure arm+∑ c ∈ Finset.univ.filter (fun c ↦ loading arm c ≠ 0), 2*Real.exp (-(allowance arm c^2/(2*loading arm c^2*H arm))))
    χ false < χ true ∧
    0 < (E false).ground.μ.real (D false) ∧ 0 < (E true).ground.μ.real (D true) ∧
    gap false < 0 ∧ 0 < gap true ∧
    |(E false).ground.μ.real (D false ∩ C false)/(E false).ground.μ.real (D false)-
      (E true).ground.μ.real (D true ∩ C true)/(E true).ground.μ.real (D true)| ≤
      2*ε false/(1-ε false)+2*ε true/(1-ε true) ∧
    1-ε false-ε true ≤ (E false).ground.μ.real {ω | ∀ arm, ∃ ta tr j,
      feeAnswerRecord (E arm) (H arm) fav riv (r arm) ω=(ta,Sum.inl (fav ω)) ∧
      (E arm).supportRecord (H arm) false (slot arm ω) ω=(tr,Sum.inl j) ∧
      ta ≤ tr ∧ tr ≤ H arm ∧ tr ≤ ta+delay arm} := by
  dsimp only at separated ⊢
  have cal0 := fee_native_calibration (E false) (H false) (hH false) (stream false) (hstream false) (failure false) (hmass false) (X false) (Xr false) (rw false) (rv false) (KW false) (Kv false) (bx false) (bW false) (bv false) (lam false) (allowance false) (loading false) (ha false) (hax false) (haW false) (hav false) (htrace false) (htrace0 false) (hrate false) (hKW false) (hKv false) (relation false) (value false) (amplitude false) (hcloseW false) (hclosev false) (hclosex false) fav riv (r false) (hr false) (output false) (Tf false) (Tr false) (χ false) (dx false) (dχ false) (hTr false) (hTf false) (he false) (hχ false) (hreach false) (margin false) (deadline false) (answer_release false) (start false) (startError false) (initial false) (Z false) (d false) (hZ false) (reference_integrable false) (error_integrable false) (support false) (held false) (activity_budget false) (need false) (read_shape false) (requirement_budget false) F (LF false) (drep false) (delay false) (hLF false) (scale false) (slot false) (band false) (report_w false) (ell false) (L false) (U false) (times false) (reportScore false) (reportError false) (report_read false) (report_release false) (before false) (report_output false) (qualifies false) (outside false) (report_clock false) (bridge false) key (completed_measurable false) (rating_integrable false) (labels false) (reference_range false) (small_failure false) (rating_budget false)
  have cal1 := fee_native_calibration (E true) (H true) (hH true) (stream true) (hstream true) (failure true) (hmass true) (X true) (Xr true) (rw true) (rv true) (KW true) (Kv true) (bx true) (bW true) (bv true) (lam true) (allowance true) (loading true) (ha true) (hax true) (haW true) (hav true) (htrace true) (htrace0 true) (hrate true) (hKW true) (hKv true) (relation true) (value true) (amplitude true) (hcloseW true) (hclosev true) (hclosex true) fav riv (r true) (hr true) (output true) (Tf true) (Tr true) (χ true) (dx true) (dχ true) (hTr true) (hTf true) (he true) (hχ true) (hreach true) (margin true) (deadline true) (answer_release true) (start true) (startError true) (initial true) (Z true) (d true) (hZ true) (reference_integrable true) (error_integrable true) (support true) (held true) (activity_budget true) (need true) (read_shape true) (requirement_budget true) F (LF true) (drep true) (delay true) (hLF true) (scale true) (slot true) (band true) (report_w true) (ell true) (L true) (U true) (times true) (reportScore true) (reportError true) (report_read true) (report_release true) (before true) (report_output true) (qualifies true) (outside true) (report_clock true) (bridge true) key (completed_measurable true) (rating_integrable true) (labels true) (reference_range true) (small_failure true) (rating_budget true)
  dsimp only at cal0 cal1
  rw [common_ground true] at cal1
  obtain ⟨good0,hm0,hs0,mass0,rec0⟩ := fee_native_transfer (E false) (H false) (hH false) (stream false) (hstream false) (failure false) (hmass false) (X false) (Xr false) (rw false) (rv false) (KW false) (Kv false) (bx false) (bW false) (bv false) (lam false) (allowance false) (loading false) (ha false) (hax false) (haW false) (hav false) (htrace false) (htrace0 false) (hrate false) (hKW false) (hKv false) (relation false) (value false) (amplitude false) (hcloseW false) (hclosev false) (hclosex false) fav riv (r false) (hr false) (output false) (Tf false) (Tr false) (χ false) (dx false) (dχ false) (hTr false) (hTf false) (he false) (hχ false) (hreach false) (margin false) (deadline false) (answer_release false) (start false) (startError false) (initial false) (Z false) (d false) (hZ false) (reference_integrable false) (error_integrable false) (support false) (held false) (activity_budget false) (need false) (read_shape false) (requirement_budget false) F (LF false) (drep false) (delay false) (hLF false) (scale false) (slot false) (band false) (report_w false) (ell false) (L false) (U false) (times false) (reportScore false) (reportError false) (report_read false) (report_release false) (before false) (report_output false) (qualifies false) (outside false) (report_clock false) (bridge false)
  obtain ⟨good1,hm1,hs1,mass1,rec1⟩ := fee_native_transfer (E true) (H true) (hH true) (stream true) (hstream true) (failure true) (hmass true) (X true) (Xr true) (rw true) (rv true) (KW true) (Kv true) (bx true) (bW true) (bv true) (lam true) (allowance true) (loading true) (ha true) (hax true) (haW true) (hav true) (htrace true) (htrace0 true) (hrate true) (hKW true) (hKv true) (relation true) (value true) (amplitude true) (hcloseW true) (hclosev true) (hclosex true) fav riv (r true) (hr true) (output true) (Tf true) (Tr true) (χ true) (dx true) (dχ true) (hTr true) (hTf true) (he true) (hχ true) (hreach true) (margin true) (deadline true) (answer_release true) (start true) (startError true) (initial true) (Z true) (d true) (hZ true) (reference_integrable true) (error_integrable true) (support true) (held true) (activity_budget true) (need true) (read_shape true) (requirement_budget true) F (LF true) (drep true) (delay true) (hLF true) (scale true) (slot true) (band true) (report_w true) (ell true) (L true) (U true) (times true) (reportScore true) (reportError true) (report_read true) (report_release true) (before true) (report_output true) (qualifies true) (outside true) (report_clock true) (bridge true)
  rw [common_ground true] at mass1
  let := (E false).ground.probability
  have joint : 1-(min 1 (failure false+∑ c ∈ Finset.univ.filter (fun c ↦ loading false c ≠ 0), 2*Real.exp (-(allowance false c^2/(2*loading false c^2*H false)))))-(min 1 (failure true+∑ c ∈ Finset.univ.filter (fun c ↦ loading true c ≠ 0), 2*Real.exp (-(allowance true c^2/(2*loading true c^2*H true))))) ≤ (E false).ground.μ.real (good0 ∩ good1) := by
    have h := measureReal_union_add_inter (μ := (E false).ground.μ) (s := good0) hm1
    have h1 : (E false).ground.μ.real (good0 ∪ good1) ≤ 1 := measureReal_le_one
    linarith
  refine ⟨?_,cal0.1,?_,?_,?_,?_,?_⟩
  · rw [common_cost false,common_cost true]
    exact add_lt_add_right (mul_lt_mul_of_pos_left dose_order γpos) χ0
  · simpa [← common_ground true] using cal1.1
  · have hh := (abs_le.mp cal0.2.2.2).2
    linarith [separated.1]
  · have hh := (abs_le.mp cal1.2.2.2).1
    rw [common_ground true]
    linarith [separated.2]
  · rw [common_ground true]
    simpa only [sub_self,sub_zero] using Transactions.paired_read_error cal0.2.1 cal1.2.1
  · apply joint.trans
    refine measureReal_mono (μ := (E false).ground.μ) ?_ (by finiteness)
    intro ω hω arm
    cases arm with
    | false =>
      obtain ⟨ta,_,ha,_,tr,ht,j,_,hrc,hat,hdt,_⟩ := rec0 ω hω.1
      exact ⟨ta,tr,j,ha,hrc,hat,ht.2.trans (times false ω (hs0 hω.1)).2.2,hdt⟩
    | true =>
      obtain ⟨ta,_,ha,_,tr,ht,j,_,hrc,hat,hdt,_⟩ := rec1 ω hω.2
      exact ⟨ta,tr,j,ha,hrc,hat,ht.2.trans (times true ω (hs1 hω.2)).2.2,hdt⟩

end
end MindFormal.Judgment
