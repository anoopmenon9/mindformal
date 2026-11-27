import MindFormal.Chapters.Ch12.FeeAnswer
import MindFormal.Run.PendingComparison
import MindFormal.Chapters.Ch12.ReachableReportTransfer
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

def feeCut (E : StateExperiment Ω N n T Λ J) (H : ℝ≥0)
    (fav riv : Ω → Fin N) (r : Ω → ℝ) (ω : Ω) : ℝ :=
  numberCut ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)

/-- VN9.6--VN9.7 through the actual first answer and the separate native
rating. One full own-box event includes the debit/returned-input continuation;
answer support/requirement controls are required only before its first answer.
The explicit retained-lead instrument is E, as in VN9's report certificate. -/
theorem fee_native_transfer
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
      |ell j-F ((E.supportHistory ω).x ta (fav ω)-(E.supportHistory ω).x ta (riv ω))| ≤ drep) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ stream ∧
      1-min 1 (failure+∑ c ∈ Finset.univ.filter (fun c ↦ loading c ≠ 0),
        2*Real.exp (-(allowance c^2/(2*loading c^2*H)))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∃ ta ∈ Icc
        (r ω+passageTime E.mind.activity.ν Tf 0 (χ-(dx+dχ)))
        (r ω+passageTime E.mind.activity.ν Tf 0 (χ+(dx+dχ))),
        E.supportRecord H false
          (firstNumberIndex ((E.supportHistory ω).native H false) {fav ω,riv ω} (r ω)) ω=(ta,Sum.inl (fav ω)) ∧
        |((E.supportHistory ω).x ta (fav ω)-(E.supportHistory ω).x ta (riv ω))-χ*(1-Tr/Tf)| ≤ (dx+dχ)*(1+Tr/Tf) ∧
        ∃ tr ∈ Icc (L ω) (U ω), ∃ j ∈ band,
          E.supportRecord H false (slot ω) ω=(tr,Sum.inl j) ∧
          ta ≤ tr ∧ tr ≤ ta+delay ∧
          |ell j-F (χ*(1-Tr/Tf))| ≤ LF*((dx+dχ)*(1+Tr/Tf))+drep := by
  obtain ⟨good,hm,hs,hp,box⟩ := pending_box E H hH (fun _ ↦ H) (fun _ ↦ le_rfl) stream hstream failure hmass X Xr rw rv KW Kv bx bW bv lam allowance loading ha hax haW hav htrace htrace0 hrate hKW hKv relation value amplitude hcloseW hclosev hclosex
  refine ⟨good,hm,hs,hp,?_⟩
  intro ω hω
  have hωs := hs hω
  let G := E.supportHistory ω
  let stop : Ω → ℝ≥0 := fun v ↦ (feeCut E H fav riv r v).toNNReal
  have cut_mem (v : Ω) := numberCut_mem ((E.supportHistory v).native H false) {fav v,riv v} (r v) H.coe_nonneg
  have stop_coe (v : Ω) : (stop v:ℝ)=feeCut E H fav riv r v := Real.coe_toNNReal _ (cut_mem v).1
  have stop_bound (v : Ω) : stop v ≤ H := Real.toNNReal_le_iff_le_coe.mpr (cut_mem v).2
  have htH {t : ℝ} (ht : t ∈ Icc (0:ℝ) (feeCut E H fav riv r ω)) : t ∈ Icc (0:ℝ) H :=
    ⟨ht.1,ht.2.trans (cut_mem ω).2⟩
  have activity := pending_activity_on_box ω E H stop stop_bound X Xr rw rv allowance
    (start ω) (startError ω) (initial ω hωs) (Z ω) (d ω) (hZ ω hωs)
    (reference_integrable ω hωs) (error_integrable ω hωs)
    (by simpa only [stop_coe] using support ω hωs)
    (by intro t ht; rw [stop_coe] at ht; exact box ω hω t (htH ht))
  obtain ⟨ta,hta,ha,lead⟩ := fee_answer_bracket (G.native H false) E.mind.reads.outputs E.mind.reads.actionBar
    (fun _ _ ↦ rfl) (fav ω) (riv ω) (output ω hωs) (r ω) E.mind.activity.ν Tf Tr χ dx dχ
    E.mind.activity.ν_pos hTr hTf he hχ hreach margin (deadline ω hωs) (answer_release ω hωs)
    G.x (fun t ↦ need t (G.realPath t))
    (fun t ht i hi ↦ read_shape ω hωs t ht (G.realPath t)
      (box ω hω t (htH ⟨(hr ω hωs).trans ht.1,ht.2⟩)).1 i hi)
    (by
      intro t ht
      have hth := htH ⟨(hr ω hωs).trans ht.1,ht.2⟩
      have hts : t ∈ Icc (0:ℝ) (stop ω) := by rw [stop_coe]; exact ⟨hth.1,ht.2⟩
      have hf := (activity t hts (fav ω)).trans (activity_budget ω hωs t ⟨ht.1,hth.2⟩).1
      have hriv := (activity t hts (riv ω)).trans (activity_budget ω hωs t ⟨ht.1,hth.2⟩).2
      rw [(held ω hωs t ⟨ht.1,hth.2⟩).1] at hf
      rw [(held ω hωs t ⟨ht.1,hth.2⟩).2] at hriv
      exact ⟨hf,hriv⟩)
    (fun t ht i hi ↦ requirement_budget ω hωs t ht (G.realPath t)
      (box ω hω t (htH ⟨(hr ω hωs).trans ht.1,ht.2⟩)).1 i hi)
  have record_a := (E.support_record_event_iff H false _ ω ta (fav ω)).mpr ha
  obtain ⟨tr,htr,j,hj,hit⟩ := report_band_of_score_bounds G H (slot ω) (reportScore ω) (reportError ω)
    band report_w (times ω hωs).1 (times ω hωs).2.1 (times ω hωs).2.2 (report_release ω hωs)
    (fun t ht i ↦ report_read ω hωs t ht (G.realPath t) (box ω hω t ht).1 i)
    (before ω hωs) report_output (qualifies ω hωs) (outside ω hωs)
  have record_r := (E.support_record_event_iff H false (slot ω) ω tr j).mpr hit
  have report := bridge ω hωs ta tr j record_a htr hj record_r
  have scale_error := (scale _ lead).trans (mul_le_mul_of_nonneg_left lead hLF)
  exact ⟨ta,hta,record_a,lead,tr,htr,j,hj,record_r,
    (report_clock ω hωs ta hta).1.trans htr.1,
    htr.2.trans (report_clock ω hωs ta hta).2,
    (abs_sub_le (ell j) (F (G.x ta (fav ω)-G.x ta (riv ω))) (F (χ*(1-Tr/Tf)))).trans (by linarith)⟩
end
end MindFormal.Judgment
