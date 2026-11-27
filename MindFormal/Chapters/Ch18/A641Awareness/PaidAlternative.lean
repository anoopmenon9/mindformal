import MindTag
import MindFormal.Chapters.Ch18.A641Awareness.Probe
import MindFormal.Chapters.Ch18.A641Awareness.Recognition
import MindFormal.Run.GivenHistoryRecords.Windows

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory Awareness
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- A paid current-input, residue, other-relation or acquired-decoder route
can carry the declared meaning while the specified old contrast is small.
The premises are stopped original brackets, complete target envelopes and
all-output native word/calendar tests. Neither loss, a winner nor meaning
awareness is supplied. The second envelope is restricted to the first good
event, so its common enclosure failure is paid once. The route's full pool,
all moving writers, latency and strict-past returns remain in the history.
The carrier correspondence and its validity are the declared interpretation
of the task, as in AS2; this theorem does not acquire a new decoder. -/
@[clause "23.10" 41]
theorem result_23_10_41_L645
    (E : CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB)
    (H : ℝ≥0)
    (D : ActivityFamilyBounds (fun _ : (a:A) × Fin (N a) ↦ E)
      Sigma.fst (fun p ↦ p.2) H)
    (lower : ∀ a i j,(E.normal.range a).lower (.inl (i,j))=none)
    (upper : ∀ a i j,(E.normal.range a).upper (.inl (i,j))=none)
    {Q : A → Type*} [∀ a,Fintype (Q a)]
    (b : (a:A) → Q a → Fin (N a) → ℝ)
    (S : (a:A) → Submodule ℝ (EuclideanSpace ℝ (Fin (N a))))
    (frame : ∀ a (w : Fin (N a) → ℝ),
      ‖(S a)ᗮ.orthogonalProjectionOnto (WithLp.toLp 2 w)‖=
        ‖WithLp.toLp 2 (fun q ↦ ∑ j,b a q j*w j)‖)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime ℱ τ)
    (allowance cap : (a:A) → Fin (N a) → Q a → ℝ)
    (ha : ∀ a i q,0<allowance a i q) (hcap : ∀ a i q,0≤cap a i q)
    (hstop : ∀ ω ∈ D.enclosure,(H:WithTop ℝ≥0)≤τ ω)
    (hbracket : ∀ ω ∈ D.enclosure,∀ a i q,
      CountableScopeRepair.CompleteProjection.stoppedBracket E a
        (ProjectedHistory.rowFunctional i (b a q)) H τ ω≤ENNReal.ofReal (cap a i q))
    (bar : A → ℝ) (cue : (a:A) → Fin (N a))
    (meaning : (a:A) → Finset (Fin (N a)))
    (K : A → ℕ) (word : (a:A) → Fin (K a) → Fin (N a))
    (center radius phase : (a:A) → Fin (K a) → ℝ)
    (tests : ∀ ω ∈ D.enclosure,∀ a,GivenHistoryRecords.WindowTests E.observed H a ω
      (word a) (center a) (radius a) (phase a)) :
    ∃ good : Set Ω,MeasurableSet good ∧ good⊆D.enclosure ∧
      1-min 1 (min 1 (D.failure+
        ∑ p:(a:A)×(Fin (N a)×Q a),CountableScopeRepair.rowPrice
          (allowance p.1 p.2.1 p.2.2) (cap p.1 p.2.1 p.2.2))+
        ∑ p:(a:A)×Fin (N a),CountableScopeRepair.rowPrice
          (D.allowance p/2) (D.loading p^2*(H:ℝ)))≤μ.real good ∧
      ∀ ω∈good,
        (∀ a i,‖(S a)ᗮ.orthogonalProjectionOnto
          (WithLp.toLp 2 (mindRelation (E.observed.path a H ω) i))‖≤
            JointProbe.bound E b H allowance ω a i) ∧
        (∀ a q,∃ t,(GivenHistoryRecords.search E.observed H a ω q.val).event=
          some (t,word a q) ∧
          (E.observed.records H ω a false).val.val q.val=(t,Sum.inl (word a q)) ∧
          |t-center a q|≤radius a q) ∧
        (∀ a (t : ℝ≥0),t≤H → ∀ latency : ℝ,0≤latency →
          (∀ s q,center s q+radius s q+latency≤t) →
          (0:WithBot ℝ)≤roleMargin .recognized (cue a) (meaning a)
            (fun i ↦ D.lo ω t ⟨a,i⟩-bar a) →
          (0:WithBot ℝ)≤roleMargin .recognized (cue a) (meaning a)
            (CompleteRecognition.margin E bar t ω a) ∧
          0≤latency ∧ ∀ s q,∃ u,
            (E.observed.records H ω s false).val.val q.val=(u,Sum.inl (word s q)) ∧
              u+latency≤t) ∧
        ∀ t,E.observed.input t ω=E.receipts.emit t
          (fun a ↦ actionPast t (E.observed.records ⌈t⌉₊ ω a false).val) ω := by
  let : Fintype J := Fintype.ofFinite J
  obtain ⟨g,hgm,hge,hgp,hgb⟩ := CompleteProjected.joint_bill E lower upper b H τ hτ
    allowance cap ha hcap D.enclosure D.measurable D.mass hstop hbracket
  let D' : ActivityFamilyBounds (fun _ : (a:A) × Fin (N a) ↦ E)
      Sigma.fst (fun p ↦ p.2) H :=
    { D with
      enclosure := g
      measurable := hgm
      failure := min 1 (D.failure+∑ p:(a:A)×(Fin (N a)×Q a),
        CountableScopeRepair.rowPrice (allowance p.1 p.2.1 p.2.2) (cap p.1 p.2.1 p.2.2))
      mass := hgp
      initial := fun ω hω ↦ D.initial ω (hge hω)
      integrable := fun ω hω ↦ D.integrable ω (hge hω)
      target := fun ω hω ↦ D.target ω (hge hω)
      original_loading := fun ω hω ↦ D.original_loading ω (hge hω) }
  obtain ⟨good,hm,hgood,hp,hg⟩ := D'.certificate
  refine ⟨good,hm,hgood.trans hge,hp,?_⟩
  intro ω hω
  have henc : ω∈D.enclosure := hge (hgood hω)
  refine ⟨?_,?_,?_,fun t ↦ E.receipts.actual t ω⟩
  · intro a i
    rw [frame]
    simpa only [CompleteProjected.vector,row,state,Real.toNNReal_coe,JointProbe.bound]
      using hgb ω (hgood hω) a i H le_rfl
  · intro a q
    exact GivenHistoryRecords.windows_of_tests E.observed H a ω
      (word a) (center a) (radius a) (phase a) (tests ω henc a) q
  · intro a t ht latency hlat arrived present
    refine ⟨?_,hlat,?_⟩
    · apply role_present_mono .recognized (cue a) (meaning a) _ present
      intro i hi
      have hbound := (hg ω hω ⟨a,i⟩ t ht).1
      change 0 ≤ mindActivity (E.observed.path a t ω) i-bar a
      change 0≤D.lo ω t ⟨a,i⟩-bar a at hi
      change D.lo ω t ⟨a,i⟩ ≤ mindActivity (E.observed.path a t ω) i at hbound
      linarith
    · intro s q
      obtain ⟨u,_,hu,hbound⟩ := GivenHistoryRecords.windows_of_tests E.observed H s ω
        (word s) (center s) (radius s) (phase s) (tests ω henc s) q
      exact ⟨u,hu,by linarith [(abs_le.mp hbound).2,arrived s q]⟩

end
end MindFormal.A641Awareness
