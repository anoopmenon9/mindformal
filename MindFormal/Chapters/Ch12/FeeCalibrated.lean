import MindFormal.Chapters.Ch12.FeeCalibration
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
/-- VN9.8 on the actual completed-answer and rating event. Its good event
and its probability are obtained from the original complete own-noise run. -/
theorem fee_native_calibration
    (E : StateExperiment Ω N n T Λ J)
    (H : ℝ≥0)
    (hH : H ≤ E.horizon)
    (stream : Set Ω)
    (hstream : MeasurableSet stream)
    (failure : ℝ)
    (hmass : 1-failure ≤ E.ground.μ.real stream)
    (X Xr rw rv KW Kv bx bW bv lam : ℝ)
    (allowance loading : CoordinateIndex (Fin N) n T Λ → ℝ)
    (ha : ∀ c, 0 < allowance c)
    (hax : ∀ i, allowance (.inr (.inl i)) ≤ bx)
    (haW : ∀ i j, allowance (.inl (i,j)) ≤ bW)
    (hav : ∀ i b a, allowance (.inr (.inr (.inl (i,b,a)))) ≤ bv)
    (htrace : X ≤ Xr)
    (htrace0 : ∀ ω ∈ stream, ∀ i l, mindTrace (E.start.state ω).val i l ≤ Xr)
    (hrate : ∀ l, E.mind.drift.rate l ≤ lam)
    (hKW : 0 ≤ KW)
    (hKv : 0 ≤ Kv)
    (relation : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i j,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s (.inl (i,j))| ≤ KW)
    (value : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      InCorridorBox (E.start.state ω).val X Xr rw rv s → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i b a,
      |assembledDrift E.mind.drift ((E.supportHistory ω).input t) q s
        (.inr (.inr (.inl (i,b,a))))| ≤ Kv)
    (amplitude : ∀ ω ∈ stream, ∀ t ∈ Icc (0 : ℝ) H, ∀ s,
      PhysicalMindState s → InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (s,(E.supportHistory ω).input t,q) c j)^2 ≤ loading c^2)
    (hcloseW : KW*H+bW < rw)
    (hclosev : Kv*H+bv < rv)
    (hclosex : ∀ ω ∈ stream, ∀ i,
      max (mindActivity (E.start.state ω).val i) (1-E.mind.drift.activity.g)+2*bx ≤ X)
    (fav riv : Ω → Fin N) (r : Ω → ℝ)
    (hr : ∀ ω ∈ stream, 0 ≤ r ω)
    (output : ∀ ω ∈ stream, E.mind.reads.outputs (fav ω)=true ∧ E.mind.reads.outputs (riv ω)=true)
    (Tf Tr χ dx dχ : ℝ) (hTr : 0 < Tr) (hTf : Tr < Tf)
    (he : 0 < dx+dχ) (hχ : dx+dχ < χ) (hreach : χ+(dx+dχ) < Tf)
    (margin : (dx+dχ)*(1+Tr/Tf) < χ*(1-Tr/Tf))
    (deadline : ∀ ω ∈ stream, r ω+passageTime E.mind.activity.ν Tf 0 (χ+(dx+dχ)) ≤ H)
    (answer_release : ∀ ω ∈ stream, ((E.supportHistory ω).native H false).release
      (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ≤ r ω)
    (start startError : Ω → Fin N → ℝ)
    (initial : ∀ ω ∈ stream, ∀ i, |mindActivity (E.start.state ω).val i-start ω i| ≤ startError ω i)
    (Z d : Ω → ℝ → Fin N → ℝ)
    (hZ : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) H, ∀ i, 0 ≤ Z ω t i)
    (reference_integrable : ∀ ω ∈ stream, ∀ i, IntervalIntegrable
      (fun t ↦ normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω t) i) volume 0 H)
    (error_integrable : ∀ ω ∈ stream, ∀ i, IntervalIntegrable
      (fun t ↦ comparisonTargetError E.mind.activity.σ (Z ω t) (d ω t) i) volume 0 H)
    (support : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) (feeCut E H fav riv r ω),
      ∀ s, InCorridorBox (E.start.state ω).val X Xr rw rv s →
      ∀ q : Fin N → ℝ, (∀ i, q i ∈ ({0,1}:Set ℝ)) → ∀ i,
        |assembledInputs E.mind.drift ((E.supportHistory ω).input t) q s i-Z ω t i| ≤ d ω t i)
    (held : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) H,
      pendingReference E (start ω) (Z ω) (fav ω) t=referenceActivity E.mind.activity.ν Tf 0 (t-r ω) ∧
      pendingReference E (start ω) (Z ω) (riv ω) t=referenceActivity E.mind.activity.ν Tr 0 (t-r ω))
    (activity_budget : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) H,
      pendingActivityBill E (startError ω) (Z ω) (d ω) allowance (fav ω) t ≤ dx ∧
      pendingActivityBill E (startError ω) (Z ω) (d ω) allowance (riv ω) t ≤ dx)
    (need : ℝ → PhysicalState N n T Λ → Fin N → ℝ)
    (read_shape : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) (feeCut E H fav riv r ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)),
      E.mind.reads.output (physicalReadState i s)=mindActivity s.val i+E.mind.reads.actionBar-need t s i)
    (requirement_budget : ∀ ω ∈ stream, ∀ t ∈ Icc (r ω) (feeCut E H fav riv r ω),
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val →
      ∀ i ∈ ({fav ω,riv ω}:Set (Fin N)), |need t s i-χ| ≤ dχ)
    (F : ℝ → ℝ) (LF drep delay : ℝ) (hLF : 0 ≤ LF)
    (scale : ∀ Γ, |Γ-χ*(1-Tr/Tf)| ≤ (dx+dχ)*(1+Tr/Tf) →
      |F Γ-F (χ*(1-Tr/Tf))| ≤ LF*|Γ-χ*(1-Tr/Tf)|)
    (slot : Ω → ℕ) (band : Set (Fin N)) (report_w : Fin N) (ell : Fin N → ℝ)
    (L U : Ω → ℝ) (times : ∀ ω ∈ stream, 0 ≤ L ω ∧ L ω ≤ U ω ∧ U ω ≤ H)
    (reportScore reportError : Ω → ℝ → Fin N → ℝ)
    (report_read : ∀ ω ∈ stream, ∀ t ∈ Icc (0:ℝ) H,
      ∀ s : PhysicalState N n T Λ, InCorridorBox (E.start.state ω).val X Xr rw rv s.val → ∀ j,
      |E.mind.reads.output (physicalReadState j s)-reportScore ω t j| ≤ reportError ω t j)
    (report_release : ∀ ω ∈ stream,
      ((E.supportHistory ω).native H false).release (slot ω) ∈ Icc (0:ℝ) (U ω))
    (before : ∀ ω ∈ stream, ∀ t ∈ Ico (0:ℝ) (L ω),
      ((E.supportHistory ω).native H false).release (slot ω) ≤ t → ∀ j,
      E.mind.reads.outputs j=true → reportScore ω t j+reportError ω t j < E.mind.reads.actionBar)
    (report_output : E.mind.reads.outputs report_w=true)
    (qualifies : ∀ ω ∈ stream, E.mind.reads.actionBar ≤ reportScore ω (U ω) report_w-reportError ω (U ω) report_w)
    (outside : ∀ ω ∈ stream, ∀ t ∈ Icc (L ω) (U ω), ∀ j, E.mind.reads.outputs j=true → j ∉ band →
      reportScore ω t j+reportError ω t j < E.mind.reads.actionBar ∨
      ∃ i ∈ band, E.mind.reads.outputs i=true ∧ reportScore ω t j+reportError ω t j < reportScore ω t i-reportError ω t i)
    (report_clock : ∀ ω ∈ stream, ∀ ta ∈ Icc
      (r ω+passageTime E.mind.activity.ν Tf 0 (χ-(dx+dχ)))
      (r ω+passageTime E.mind.activity.ν Tf 0 (χ+(dx+dχ))),
      ta ≤ L ω ∧ U ω ≤ ta+delay)
    (bridge : ∀ ω ∈ stream, ∀ ta tr j,
      E.supportRecord H false
        (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ω=(ta,Sum.inl (fav ω)) →
      tr ∈ Icc (L ω) (U ω) → j ∈ band →
      E.supportRecord H false (slot ω) ω=(tr,Sum.inl j) →
      |ell j-F ((E.supportHistory ω).x ta (fav ω)-(E.supportHistory ω).x ta (riv ω))| ≤ drep)
    (key : Ω → Fin N)
    (completed_measurable : MeasurableSet (feeCompleted E H fav riv r slot band delay))
    (rating_integrable : IntegrableOn (feeRating E H slot ell) (feeCompleted E H fav riv r slot band delay) E.ground.μ)
    (labels : ∀ j ∈ band, ell j ∈ Icc (1/2:ℝ) 1)
    (reference_range : F (χ*(1-Tr/Tf)) ∈ Icc (1/2:ℝ) 1)
    (small_failure : min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0), 2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) < 1)
    (rating_budget : 0 ≤ LF*((dx+dχ)*(1+Tr/Tf))+drep) :
    let D := feeCompleted E H fav riv r slot band delay
    let Q := feeRating E H slot ell
    let C := {ω | (feeAnswerRecord E H fav riv r ω).2=Sum.inl (key ω)}
    let p := E.ground.μ.real {ω | key ω=fav ω}
    let ε := min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0), 2*Real.exp (-(allowance c^2/(2*loading c^2*H))))
    let dQ := LF*((dx+dχ)*(1+Tr/Tf))+drep
    0 < E.ground.μ.real D ∧
      |E.ground.μ.real (D ∩ C)/E.ground.μ.real D-p| ≤ 2*ε/(1-ε) ∧
      |(∫ ω in D,Q ω ∂E.ground.μ)/E.ground.μ.real D-F (χ*(1-Tr/Tf))| ≤ (dQ+ε/2)/(1-ε) ∧
      |((∫ ω in D,Q ω ∂E.ground.μ)/E.ground.μ.real D-E.ground.μ.real (D ∩ C)/E.ground.μ.real D)-
        (F (χ*(1-Tr/Tf))-p)| ≤ (dQ+(5/2)*ε)/(1-ε) := by
  dsimp only
  obtain ⟨good,hm,hs,mass,record⟩ := fee_native_transfer E H hH stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex fav riv r hr output Tf Tr χ dx dχ hTr hTf he hχ hreach margin deadline answer_release start startError initial Z d hZ reference_integrable error_integrable support held activity_budget need read_shape requirement_budget F LF drep delay hLF scale slot band report_w ell L U times reportScore reportError report_read report_release before report_output qualifies outside report_clock bridge
  let := E.ground.probability
  have complete : good ⊆ feeCompleted E H fav riv r slot band delay := by
    intro ω hω
    obtain ⟨ta,hta,ha,_,tr,htr,j,hj,hrec,htart,htrd,_⟩ := record ω hω
    refine ⟨ta,tr,fav ω,j,ha,by simp,hrec,hj,?_,htart,htr.2.trans (times ω (hs hω)).2.2,htrd⟩
    have hlo := passageTime_pos E.mind.activity.ν_pos (sub_pos.mpr hχ)
      (show χ-(dx+dχ) < Tf by linarith)
    exact (add_nonneg (hr ω (hs hω)) hlo.le).trans hta.1
  have same : ∀ ω ∈ good, ω ∈ {ω | (feeAnswerRecord E H fav riv r ω).2=Sum.inl (key ω)} ↔ ω ∈ {ω | key ω=fav ω} := by
    intro ω hω
    obtain ⟨ta,_,ha,_⟩ := record ω hω
    change (feeAnswerRecord E H fav riv r ω).2=Sum.inl (key ω) ↔ key ω=fav ω
    change feeAnswerRecord E H fav riv r ω=(ta,Sum.inl (fav ω)) at ha
    rw [ha]
    simp only [Sum.inl.injEq,eq_comm]
  have range (ω : Ω) (hω : ω ∈ feeCompleted E H fav riv r slot band delay) : feeRating E H slot ell ω ∈ Icc (1/2:ℝ) 1 := by
    obtain ⟨ta,tr,i,j,_,_,hit,hj,_⟩ := hω
    simpa [feeRating,hit] using labels j hj
  have rating (ω : Ω) (hω : ω ∈ good) : |feeRating E H slot ell ω-F (χ*(1-Tr/Tf))| ≤ LF*((dx+dχ)*(1+Tr/Tf))+drep := by
    obtain ⟨ta,_,_,_,tr,_,j,_,hit,_,_,bound⟩ := record ω hω
    simpa [feeRating,hit] using bound
  exact fee_conditioning E.ground.μ (feeCompleted E H fav riv r slot band delay) {ω | (feeAnswerRecord E H fav riv r ω).2=Sum.inl (key ω)} {ω | key ω=fav ω} good completed_measurable hm
    (feeRating E H slot ell) rating_integrable range (F (χ*(1-Tr/Tf))) (min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0), 2*Real.exp (-(allowance c^2/(2*loading c^2*H))))) (LF*((dx+dχ)*(1+Tr/Tf))+drep) reference_range small_failure rating_budget
    mass complete same rating

end
end MindFormal.Judgment
