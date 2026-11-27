import MindFormal.Chapters.Ch17.A654StandardsWhole.Family

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open A640Standards
open scoped NNReal ENNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B)

/-- Finite retention, complete transition and ensuing-read envelopes in
both directions. These fields concern coefficients, reference reads and
clock margins. None asserts an actual state, winner or transition location. -/
structure SweepData where
  E : Bool → CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB
  player : Bool → A
  H : Bool → ℝ≥0
  C : ∀ d, OrdinaryCertificateData (E := E d) (player d) (H d)
  P : ∀ d, OrdinaryProfileData (C d)
  port : ∀ d, Fin (N (player d))
  bar : ℝ
  retainLo : ∀ d, HorizonTime (H d : ℝ)
  retainHi : ∀ d, HorizonTime (H d : ℝ)
  after : ∀ d, HorizonTime (H d : ℝ)
  retain_order : ∀ d, retainLo d ≤ retainHi d
  index : Bool → ℕ
  winner : ∀ d, Fin (N (player d))
  entry : Bool → ℝ
  deadline : Bool → ℝ
  R : ∀ d, RaceMarginData (C d) (index d) (winner d) (entry d) (deadline d)
  retain_margin : ∀ d t, t ∈ Icc (retainLo d) (retainHi d) →
    if d then bar ≤ (P d).comparison (port d) t - (P d).error (port d) t
    else (P d).comparison (port d) t + (P d).error (port d) t < bar
  after_margin : ∀ d : Bool,
    if d then (P d).comparison (port d) (after d) + (P d).error (port d) (after d) < bar
    else bar ≤ (P d).comparison (port d) (after d) - (P d).error (port d) (after d)
  setting : Bool → ℝ → ℝ
  reference : Bool → ℝ
  uncertainty : Bool → ℝ
  location_margin : ∀ d t, t ∈ Icc (R d).L (R d).U →
    |setting d t - reference d| ≤ uncertainty d

variable {hB} (S : SweepData (N := N) (n := n) (V := V) (Λ := Λ) hB)

def sweepBill : ℝ := min 1 (∑ d, (S.C d).toCertificate.errorProbability)

def NativeSweep : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ 1 - sweepBill S ≤ μ.real good ∧
    (∀ ω ∈ good, ∀ d, ω ∈ (S.C d).stream ∧
      Nonempty (NativeGeometry (S.E d) (S.player d) (S.H d) ω) ∧
      ((S.H d : ℝ≥0) : WithTop ℝ≥0) < (S.C d).toCertificate.stop ω ∧
      ∀ t ≤ S.H d, InCertificateBox (S.C d).X (S.C d).W (S.C d).v (S.C d).R
        ((S.E d).observed.path (S.player d) t ω) ∧
        ∀ c, |CountableScopeRepair.CompleteProjection.coordinateInnovation
          (S.E d) (S.player d) c t ω| < (S.C d).allowance c) ∧
    (∀ ω ∈ good, ∀ d,
      (∀ t ∈ Icc (S.retainLo d) (S.retainHi d),
        if d then S.bar ≤ activity (S.E d).observed (S.player d) t.val.toNNReal ω (S.port d)
        else activity (S.E d).observed (S.player d) t.val.toNNReal ω (S.port d) < S.bar) ∧
      (if d then activity (S.E d).observed (S.player d) (S.after d).val.toNNReal ω
          (S.port d) < S.bar
        else S.bar ≤ activity (S.E d).observed (S.player d) (S.after d).val.toNNReal ω
          (S.port d)) ∧
      ∃ t ∈ Icc (S.R d).L (S.R d).U,
        ((S.E d).observed.records (S.H d) ω (S.player d) false).val.val (S.index d) =
          (t,Sum.inl (S.winner d)) ∧
        |S.setting d t - S.reference d| ≤ S.uncertainty d) ∧
    ∀ ω ∈ good, ∃ te tl,
      ((S.E false).observed.records (S.H false) ω (S.player false) false).val.val
        (S.index false) = (te,Sum.inl (S.winner false)) ∧
      ((S.E true).observed.records (S.H true) ω (S.player true) false).val.val
        (S.index true) = (tl,Sum.inl (S.winner true)) ∧
      S.reference true - S.reference false - S.uncertainty false - S.uncertainty true ≤
        S.setting true tl - S.setting false te

theorem sweep_transfer : NativeSweep S := by
  obtain ⟨good,hm,hp,hg⟩ := result_full_sweep_event_L641 S.E S.player S.H S.C
  have he (ω : Ω) (hω : ω ∈ good) (d : Bool) (t : HorizonTime (S.H d : ℝ)) :=
    profile_on_geometry (S.C d) (S.P d) (hg ω hω d).2.1.some (hg ω hω d).1
      (fun s hs ↦ ((hg ω hω d).2.2.2 s hs).1)
      (fun s hs ↦ ((hg ω hω d).2.2.2 s hs).2) (S.port d) t
  have hc (ω : Ω) (hω : ω ∈ good) (d : Bool) :
      ∃ t ∈ Icc (S.R d).L (S.R d).U,
        ((S.E d).observed.records (S.H d) ω (S.player d) false).val.val (S.index d) =
          (t,Sum.inl (S.winner d)) ∧
        |S.setting d t - S.reference d| ≤ S.uncertainty d := by
    let R := S.R d
    have hs := (hg ω hω d).1
    have hr := R.enclosure ω hs (fun t ht ↦ ((hg ω hω d).2.2.2 t ht).1)
    have hclock := R.clocks ω hs
    have hh := enclosed_first_margin (S.E d).observed (S.H d) ω (S.player d)
      (S.index d) (S.winner d) R.L R.U R.L R.U R.eg R.es R.guard R.score
      le_rfl R.window le_rfl hclock.1 R.horizon_le hr.1 hr.2 (R.before ω hs)
      R.qualifies R.dominates (fun k hk hn ↦ (hclock.2 k hk hn).trans_le R.entry_le)
    obtain ⟨t,ht,hit,_⟩ := hh
    exact ⟨t,ht,hit,S.location_margin d t ht⟩
  refine ⟨good,hm,hp,hg,?_,?_⟩
  · intro ω hω d
    refine ⟨?_,?_,hc ω hω d⟩
    · intro t ht
      have hb := abs_le.mp (he ω hω d t)
      have h := S.retain_margin d t ht
      cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> linarith
    · have hb := abs_le.mp (he ω hω d (S.after d))
      have h := S.after_margin d
      cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> linarith
  · intro ω hω
    obtain ⟨te,_,he,heprice⟩ := hc ω hω false
    obtain ⟨tl,_,hl,hlprice⟩ := hc ω hω true
    exact ⟨te,tl,he,hl,result_sweep_width_19_63_6_L641 heprice hlprice⟩

end
end MindFormal.A654StandardsWhole
