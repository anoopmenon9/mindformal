import MindFormal.Example.LeadConfidence.Held
import MindFormal.Example.LeadConfidence.Clock
import MindFormal.Tools.ScalarExit.Asymmetric
import MindFormal.Tools.ScalarExit.HitGeometry
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.LeadConfidence
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open ItoFiltration
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- OC1.7--8 for the source's indefinitely held comparison, read by the
original global native event. The holds end at that event; every finite
prefix is an original PhysicalGlobalData restriction. No exit time, native
winner, lead, or first-passage probability is a premise. -/
theorem held_native_probability {Ω J : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {B : J → ℝ≥0 → Ω → ℝ} (hB : BrownianFiltration μ ℱ B) (j : J)
    (hBc : ∀ ω, Continuous fun t ↦ B j t ω) (hB0 : ∀ ω, B j 0 ω=0)
    (G : Ω → PhysicalGlobalData N n T Λ) (fav riv : Fin N)
    {ν υ a S d L : ℝ} (hν : 0<ν) (hυ : υ≠0)
    (hL : L=2*a-S) (hLp : 0<L) (hLS : L<S)
    (rate : ∀ ω, (G ω).data.activity.ν=ν)
    (read : ∀ ω t, 0≤t → ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ (G ω).reads.guards false ((G ω).realPath t) i ↔ a ≤ mindActivity ((G ω).state t) i)
    (start : ∀ ω, mindActivity ((G ω).state 0) fav=S/2 ∧ mindActivity ((G ω).state 0) riv=S/2)
    (held : ∀ ω (t : ℝ≥0), (t:WithTop ℝ≥0)≤(G ω).hitTime false 0 →
      (G ω).target fav t=(S+d)/2 ∧ (G ω).target riv t=(S-d)/2 ∧
      (G ω).driver t (.inr (.inl fav))=υ*B j t ω ∧
      (G ω).driver t (.inr (.inl riv))= -υ*B j t ω ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → (G ω).reads.guards false ((G ω).realPath t) i<0) :
    μ.real {ω | ((G ω).event false 0).map Prod.snd=some fav}=ScalarExit.accuracy (ν/(4*υ^2)) d L ∧
      ∀ᵐ ω ∂μ, ∃ t w, (G ω).event false 0=some (t,w) ∧
        w ∈ ({fav,riv}:Set (Fin N)) ∧
        mindActivity ((G ω).state t) fav+mindActivity ((G ω).state t) riv=S ∧
        |mindActivity ((G ω).state t) fav-mindActivity ((G ω).state t) riv|=L := by
  let Z := ScalarExit.ouPath ν d 0 (2*υ) (B j)
  let τ := levelHit (fun t ω ↦ |Z t ω|) L
  have hc := ScalarExit.ouPath_continuous ν d 0 (2*υ) (B j) hBc
  have ha := ScalarExit.ouPath_adapted ν d 0 (2*υ) (B j) (hB.adapted j) hBc
  have hzero : ∀ ω, Z 0 ω = 0 := ScalarExit.ouPath_zero ν d 0 (2*υ) (B j) hB0
  have heqn := ScalarExit.ouPath_equation ν d 0 (2*υ) (B j) hBc
  have hfin : ∀ᵐ ω ∂μ, τ ω≠⊤ := ScalarExit.finite_exit_ae hB j Z ha hc hν.le
    (mul_ne_zero (by norm_num) hυ) (fun ω s t _ ↦ ScalarExit.ou_increments B j Z hc ν d 0 (2*υ) heqn ω s t)
  have native : ∀ᵐ ω ∂μ, ∃ r : ℝ≥0, ∃ w,
      τ ω=r ∧ (G ω).event false 0=some ((r:ℝ),w) ∧
      w ∈ ({fav,riv}:Set (Fin N)) ∧ (w=fav ↔ Z r ω=L) ∧
      mindActivity ((G ω).state r) fav+mindActivity ((G ω).state r) riv=S ∧
      |mindActivity ((G ω).state r) fav-mindActivity ((G ω).state r) riv|=L := by
    filter_upwards [hfin] with ω hω
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hω
    have geo := ScalarExit.absolute_hit_geometry Z (hc ω) (by rw [hzero]; simpa using hLp.le) hr.symm
    obtain ⟨w,hw,hpair,hwin,htotal,hlead⟩ := held_native_exit (G ω) r r le_rfl fav riv
      (B j) hBc hB0 ω hL hLp hLS (fun t ht ↦ read ω t ht.1) (start ω)
      (fun t _ ht ↦ held ω t (by
        rw [native_cap_eq] at ht
        have htn : t ≤ stopTime ((G ω).hitTime false 0) r := ht
        exact (WithTop.coe_le_coe.mpr htn).trans (by rw [coe_stopTime]; exact min_le_right _ _)))
      (by simpa only [rate ω] using geo.1) (by simpa only [rate ω] using geo.2.1)
      (by simpa only [rate ω] using geo.2.2)
    exact ⟨r,w,hr.symm,global_event_of_native (G ω) r false 0 _ hw,hpair,
      by simpa only [rate ω] using hwin,htotal,hlead⟩
  have hprob := ScalarExit.ou_exit_probability hB j hBc hB0 Z ha hc hν.le hυ hLp
    (by simpa using hLp.le) hzero heqn
  have hevent : {ω | ((G ω).event false 0).map Prod.snd=some fav} =ᵐ[μ]
      {ω | stoppedValue Z τ ω=L} := by
    filter_upwards [native] with ω hω
    obtain ⟨r,w,hr,he,hpair,hwin,htotal,hlead⟩ := hω
    apply propext
    rw [he]
    simp only [Option.map_some,Option.some.injEq]
    change w=fav ↔ Z (τ ω).untopA ω=L
    rw [hr]
    exact hwin
  constructor
  · rw [measureReal_congr hevent,hprob,ScalarExit.symmetric_ratio]
  · filter_upwards [native] with ω hω
    obtain ⟨r,w,_,he,hpair,_,htotal,hlead⟩ := hω
    exact ⟨r,w,he,hpair,htotal,hlead⟩

end
end MindFormal.LeadConfidence
