import MindFormal.Run.A640SharedReports.Windows
import MindFormal.Run.A640SharedReports.Activity
import MindFormal.Tools.A640SharedReports.Recruitment
import MindFormal.Tools.A640SharedReports.ActivityWindow

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640SharedReports
noncomputable section
open Set MeasureTheory GroupsWorld GivenCompleteHistory CalibrationTransfer
open scoped NNReal BigOperators
variable {Ω A J:Type*} [mΩ:MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n:A→ℕ} {V Λ:A→Type*} [∀ a,Fintype (V a)] [∀ a,Fintype (Λ a)]
  {μ:Measure Ω} [IsProbabilityMeasure μ] {ℱ:Filtration ℝ≥0 mΩ}
  {B:J→ℝ≥0→Ω→ℝ} {hB:BrownianFiltration μ ℱ B}
  {E:CompleteExperiment (A:=A) (N:=N) (n:=n) (V:=V) (Λ:=Λ) hB} {a:A} {H:ℝ≥0}

/-- Recruitment is derived inductively from complete interval bounds and
parent retention on one original native event. The finite timestamps are
inside the candidate horizon. Every original noise row is charged once. -/
theorem native_chain_recruitment (C:OrdinaryCertificateData (E:=E) a H)
    (length:ℕ) (node:ℕ→Fin (N a)) (time:ℕ→HorizonTime (H:ℝ))
    (need start lo hi:ℕ→ℝ) (time_zero:time 0=⟨0,le_rfl,H.coe_nonneg⟩)
    (ordered:∀ k<length,time k ≤ time (k+1))
    (nonneg:∀ k≤length,0 ≤ lo k ∧ 0 ≤ hi k)
    (root_start:∀ ω∈C.stream,need 0+4*C.allowance (.inr (.inl (node 0))) ≤
      mindActivity (E.observed.path a 0 ω) (node 0))
    (root_lo:need 0+4*C.allowance (.inr (.inl (node 0))) ≤ lo 0)
    (root_bounds:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ s:HorizonTime (H:ℝ),lo 0 ≤ target E.observed a s.val.toNNReal ω (node 0) ∧
        target E.observed a s.val.toNNReal ω (node 0) ≤ hi 0)
    (enter:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ k<length,start (k+1) ≤ mindActivity
        (E.observed.path a (time k).val.toNNReal ω) (node (k+1)))
    (gap:∀ k<length,start (k+1)<need (k+1)+4*C.allowance (.inr (.inl (node (k+1)))))
    (positive:∀ k<length,need (k+1)+4*C.allowance (.inr (.inl (node (k+1))))<lo (k+1))
    (duration:∀ k<length,recruitmentTime (E.observed.member a).activity.ν
      (lo (k+1)) (start (k+1)) (need (k+1))
      (4*C.allowance (.inr (.inl (node (k+1))))) ≤ (time (k+1):ℝ)-(time k))
    (step_bounds:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ k<length,
      (∀ t:HorizonTime (H:ℝ),time k ≤ t → need k ≤
        mindActivity (E.observed.path a t.val.toNNReal ω) (node k)) →
      ∀ s:HorizonTime (H:ℝ),time k ≤ s →
        lo (k+1) ≤ target E.observed a s.val.toNNReal ω (node (k+1)) ∧
          target E.observed a s.val.toNNReal ω (node (k+1)) ≤ hi (k+1)) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,∀ k≤length,∀ t:HorizonTime (H:ℝ),time k ≤ t → need k ≤
        mindActivity (E.observed.path a t.val.toNNReal ω) (node k) := by
  obtain ⟨good,hm,hs,hp,hg⟩:=native_windows C
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ?_⟩
  have hb:=(hg ω hω).1
  intro k
  induction k with
  | zero =>
    intro _ t ht
    have hh:=((hg ω hω).2 (node 0) (time 0) t ht (lo 0) (hi 0)
      (nonneg 0 (Nat.zero_le _)).1 (nonneg 0 (Nat.zero_le _)).2
      (fun s _ ↦ root_bounds ω (hs hω) hb s)).1
    have hstart:need 0+4*C.allowance (.inr (.inl (node 0))) ≤
        mindActivity (E.observed.path a (time 0).val.toNNReal ω) (node 0):=by
      simpa only [time_zero,Real.toNNReal_zero] using root_start ω (hs hω)
    have hx:=expConv_lower_floor (E.observed.member a).activity.ν_pos
      (show 0 ≤ (t:ℝ)-(time 0) by exact sub_nonneg.mpr (show (time 0:ℝ) ≤ t from ht))
      hstart root_lo
    linarith
  | succ k ih =>
    intro hk t ht
    have hkl:k<length:=by omega
    have hprev:=ih (by omega)
    have hct:time k ≤ t:=(ordered k hkl).trans ht
    have hh:=((hg ω hω).2 (node (k+1)) (time k) t hct (lo (k+1)) (hi (k+1))
      (nonneg (k+1) hk).1 (nonneg (k+1) hk).2
      (fun s hs' ↦ step_bounds ω (hs hω) hb k hkl hprev s hs'.1)).1
    have htime:recruitmentTime (E.observed.member a).activity.ν
        (lo (k+1)) (start (k+1)) (need (k+1))
        (4*C.allowance (.inr (.inl (node (k+1))))) ≤ (t:ℝ)-(time k):=by
      have hdt:=duration k hkl
      have htt:(time (k+1):ℝ) ≤ t:=ht
      linarith
    have hreach:=recruitment_bound (E.observed.member a).activity.ν_pos
      (gap k hkl) (positive k hkl) htime
    have hmono:=expConv_start_mono (E.observed.member a).activity.ν_pos
      (target:=lo (k+1)) (duration:=(t:ℝ)-(time k)) (enter ω (hs hω) hb k hkl)
    linarith

/-- A complete moving upper target convolution, including entering activity
and the original noise/floor allowance, excludes the proposed endpoint read
on the native certificate event. -/
theorem native_chain_exclusion (C:OrdinaryCertificateData (E:=E) a H)
    (i:Fin (N a)) (upper:ℝ→ℝ) (start need:ℝ)
    (hi:IntervalIntegrable upper volume 0 H)
    (enter:∀ ω∈C.stream,mindActivity (E.observed.path a 0 ω) i ≤ start)
    (bounds:∀ ω∈C.stream,
      (∀ t ≤ H,InCertificateBox C.X C.W C.v C.R (E.observed.path a t ω)) →
      ∀ s∈Icc (0:ℝ) H,target E.observed a s.toNNReal ω i ≤ upper s)
    (below:expConv (E.observed.member a).activity.ν start upper H+
      2*C.allowance (.inr (.inl i))<need) :
    ∃ good:Set Ω,MeasurableSet good ∧ good⊆C.stream ∧
      1-C.toCertificate.errorProbability ≤ μ.real good ∧
      ∀ ω∈good,mindActivity (E.observed.path a H ω) i<need := by
  obtain ⟨good,hm,hs,hp,hg⟩:=C.toCertificate.native_event
  refine ⟨good,hm,hs,hp,fun ω hω ↦ ?_⟩
  let G:=Classical.choice (hg ω hω).1
  have hc:=geometry_activity_convolution G i (C.activity_lower i) (C.activity_upper i)
    (C.allowance_pos _).le (by
      intro t
      rw [G.noise_actual]
      exact (((hg ω hω).2.2 t.val.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr t.property.2)).2 _).le)
  have hh:=(abs_le.mp (hc.2 ⟨H,H.coe_nonneg,le_rfl⟩)).2
  simp only [Real.toNNReal_coe] at hh
  have hcomp:=expConv_mono (E.observed.member a).activity.ν_pos H.coe_nonneg
    (enter ω (hs hω)) hc.1 hi
    (bounds ω (hs hω) (fun t ht ↦ ((hg ω hω).2.2 t ht).1))
  linarith

end
end MindFormal.A640SharedReports
