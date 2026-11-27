import MindFormal.Chapters.CountableScopeRepair.Definitions
import MindFormal.Chapters.CountableScopeRepair.OwnFinite
import MindFormal.Chapters.CountableScopeRepair.NativeStatistics
import MindFormal.Tools.ScalarExit.ObservedBattery
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option maxRecDepth 4000
namespace MindFormal.CountableScopeRepair
noncomputable section
open LeadConfidence Set MeasureTheory ProbabilityTheory Judgment ItoFiltration Transactions
open scoped NNReal ENNReal BigOperators ProbabilityTheory
variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
  [StandardBorelSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J] [DecidableEq J]

set_option maxHeartbeats 3000000 in
-- The expanded conditional coefficient certificate requires additional elaboration steps.
/-- OC1.18 for the stated conditional completed-record sampling rule.
Each conditional component is described by the existing NativeHistory,
with its original loading, entering learned state and return history. The
only distribution identity registers which native completed residual is
sampled; no scale law, native winner, path enclosure or conditional mean is
supplied. The expanded existential below is precisely the source's uniform
full coefficient certificate, not another certificate interface. -/
theorem uniform_completed_battery (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Xobs : ℕ → Ω → ℝ) (adapted : StronglyAdapted ℱ Xobs)
    (binary : ∀ i, ∀ᵐ ω ∂μ, Xobs i ω ∈ Icc (-1/2:ℝ) 1)
    {k : ℕ} (hk : 0<k) {m εobs : ℝ} (hε : 0<εobs) (hε1 : εobs<1)
    (uniform : ∀ i<k, ∀ᵐ ω ∂μ,
      ∃ (E : NativeHistory Ξ N n T Λ J)
        (H : ℝ≥0)
        (fav riv : Fin N)
        (j : J)
        (υ : ℝ)
        (R h : ℝ≥0)
        (a X Xr W v : ℝ)
        (Fw : WriterIndex N n T → ℝ)
        (b V : InnovationIndex N n T → ℝ)
        (cap : Set Ξ)
        (ε : ℝ)
        (Zbar dZ : Fin N → ℝ)
        (S d L d₀ dT bres drep delay : ℝ)
        (slot : Ξ → ℕ)
        (ell : Fin N → ℝ)
        (band : Set (Fin N))
        (I : Set ℝ)
        (F : ℝ → ℝ)
        (LF : ℝ≥0),
        (H ≤ E.horizon) ∧
        (H ≤ R) ∧
        (0<h) ∧
        (fav ≠ riv) ∧
        (υ ≠ 0) ∧
        (a ≤ X) ∧
        (X ≤ Xr) ∧
        (∀ c, 0 ≤ Fw c) ∧
        (∀ c, 0 ≤ b c) ∧
        (∀ c, 0 ≤ V c) ∧
        (∀ c, V c ≠ 0 → 0 < b c) ∧
        (MeasurableSet cap) ∧
        (1-ε ≤ E.ground.μ.real cap) ∧
        (∀ ω ∈ cap, ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) i ↔
        a ≤ mindActivity ((E.supportHistory ω).state t) i) ∧
        (∀ ω ∈ cap, ∀ i ∈ ({fav,riv}:Set (Fin N)), mindActivity ((E.supportHistory ω).state 0) i<a) ∧
        (∀ ω ∈ cap, ∀ i l, mindTrace ((E.supportHistory ω).state 0) i l ≤ Xr) ∧
        (∀ ω ∈ cap, ∀ i, i ∉ ({fav,riv}:Set (Fin N)) →
      max (mindActivity ((E.supportHistory ω).state 0) i) (1-E.mind.activity.g)+2*b (.inr i) ≤ X) ∧
        (∀ ω ∈ cap, ∀ t ≤ H, ∀ s, InCorridorBox 0 X Xr W v s → ∀ c,
      |assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s (writerCoord c)| ≤ Fw c) ∧
        (∀ ω ∈ cap, ∀ c,
      |(E.supportHistory ω).state 0 (writerCoord c)|+Fw c*H+b (.inl c)<writerCap W v c) ∧
        (∀ i, 0 ≤ Zbar i) ∧
        (∀ ω ∈ cap, ∀ t ≤ H, ∀ s, InCorridorBox 0 X Xr W v s → ∀ i,
      |assembledInputs (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s i-Zbar i| ≤ dZ i) ∧
        (∀ ω ∈ cap, ∀ c, comparisonBracket E (coordinateRead (innovationCoord c))
      (fun k ↦ haveI := E.ground.probability;
        constRow E.horizon (contrastLoading fav riv j υ c k))
      (fun ω ↦ min ((E.supportHistory ω).hitTime false 0)
        (writerExit E.supportHistory writerCoord (writerCap W v) ω)) H ω ≤ ENNReal.ofReal (V c)) ∧
        (L=2*a-S) ∧
        (0 ≤ d₀) ∧
        (0 ≤ dT) ∧
        (0 ≤ bres) ∧
        (0 ≤ drep) ∧
        (2*(d₀+dT+2*bres)<L) ∧
        (L+4*(d₀+dT+2*bres)<S) ∧
        (∀ ω ∈ cap, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      |mindActivity ((E.supportHistory ω).state 0) i-S/2| ≤ d₀) ∧
        (normalizedTarget E.mind.activity.σ E.mind.activity.g Zbar fav=(S+d)/2 ∧
      normalizedTarget E.mind.activity.σ E.mind.activity.g Zbar riv=(S-d)/2) ∧
        (comparisonTargetError E.mind.activity.σ Zbar dZ fav ≤ dT ∧
      comparisonTargetError E.mind.activity.σ Zbar dZ riv ≤ dT) ∧
        (b (.inr fav) ≤ bres ∧ b (.inr riv) ≤ bres) ∧
        (∀ ω ∈ cap, ∀ s : PhysicalState N n T Λ, InCorridorBox 0 X Xr W v s.val →
      (∀ i, i ∉ ({fav,riv}:Set (Fin N)) → mindActivity s.val i ≤
        max (mindActivity ((E.supportHistory ω).state 0) i)
          (normalizedTarget E.mind.activity.σ E.mind.activity.g Zbar i+
            comparisonTargetError E.mind.activity.σ Zbar dZ i)+2*b (.inr i)) →
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → (E.supportHistory ω).reads.guards false s i<0) ∧
        (LipschitzOnWith LF F (Ici 0)) ∧
        (F L ∈ Icc (1/2:ℝ) 1) ∧
        (∀ k ∈ band, ell k ∈ Icc (1/2:ℝ) 1) ∧
        (Icc (F L-(2*LF*(d₀+dT+2*bres)+drep))
      (F L+(2*LF*(d₀+dT+2*bres)+drep)) ⊆ I) ∧
        (∀ ω ∈ cap, ∀ t w,
      (((E.supportHistory ω).native H false).search 0).event=some (t,w) →
      w ∈ ({fav,riv}:Set (Fin N)) →
      ∃ tr k, E.supportRecord R false (slot ω) ω=(tr,Sum.inl k) ∧ k ∈ band ∧
        t ≤ tr ∧ tr ≤ t+delay ∧
        |ell k-F (|mindActivity ((E.supportHistory ω).state t) fav-
          mindActivity ((E.supportHistory ω).state t) riv|)| ≤ drep) ∧
        (Measurable slot) ∧
        (MeasurableSet I) ∧
        (min 1 (ε+∑ c,bracketPrice (b c) (V c))+
      ScalarExit.blockBill E.mind.activity.ν d υ (L+2*(d₀+dT+2*bres)) H h<1) ∧
        let εtotal := min 1 (ε+∑ c,bracketPrice (b c) (V c))+
          ScalarExit.blockBill E.mind.activity.ν d υ (L+2*(d₀+dT+2*bres)) H h
        let πp := ScalarExit.probability (E.mind.activity.ν/(4*υ^2)) d
          (-L-2*(d₀+dT+2*bres)) (L-2*(d₀+dT+2*bres)) 0
        let D := feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ∩
          (feeRating E R slot ell) ⁻¹' I
        let DQ := (2*LF*(d₀+dT+2*bres)+drep+εtotal/2)/(1-εtotal)
        m ≤ F L-min 1 ((πp+εtotal)/(1-εtotal))-DQ ∧
          Measure.map (Xobs i) (if i=0 then μ else condExpKernel μ (ℱ (i-1)) ω)=
            Measure.map (nativeResidual E R fav riv slot ell) E.ground.μ[|D]) :
    1-εobs ≤ μ.real {ω | m-(3/2)*Real.sqrt (Real.log (1/εobs)/(2*k)) ≤
      (∑ i ∈ Finset.range k,Xobs i ω)/(k:ℝ)} := by
  have hi (i : ℕ) : Integrable (Xobs i) μ := Integrable.of_mem_Icc _ _
    (((adapted i).mono (ℱ.le i)).measurable.aemeasurable) (binary i)
  have step (i : ℕ) (hik : i<k) : ∀ᵐ ω ∂μ,
      m ≤ ∫ z,Xobs i z ∂(if i=0 then μ else condExpKernel μ (ℱ (i-1)) ω) := by
    filter_upwards [uniform i hik] with ω hω
    obtain ⟨E,H,fav,riv,j,υ,R,h,a,X,Xr,W,v,Fw,b,V,cap,ε,Zbar,dZ,S,d,L,d₀,dT,bres,drep,delay,slot,ell,band,I,F,LF,hH,hHR,hh,hfr,hυ,hax,hxr,hF,hb,hV,hpos,hcapm,hcap,read,start,rstart,xcap,coeff,close,hbar,supports,budget,hL,he,hT,hres,hdrep,interior,margin,enter,reference,targetBill,residualBill,exclude,lip,scale,range,bin,report,slot_measurable,bin_measurable,priced,strict,law⟩ := hω
    have result := own_finite_intervals E hH fav riv j υ R h hHR hh hfr hυ hax hxr
      Fw b V hF hb hV hpos cap hcapm hcap read start rstart xcap coeff close Zbar dZ hbar supports budget
      hL he hT hres hdrep interior margin enter reference targetBill residualBill exclude
      slot ell band I F LF lip scale range bin report slot_measurable bin_measurable priced
    have hl := strict.trans result.2.2.2.2.2.1
    rw [← native_residual_mean E R fav riv slot slot_measurable ell] at hl
    have hx : Measurable (Xobs i) := ((adapted i).mono (ℱ.le i)).measurable
    change m ≤ ∫ z,id (Xobs i z) ∂(if i=0 then μ else condExpKernel μ (ℱ (i-1)) ω)
    rw [← integral_map hx.aemeasurable measurable_id.aestronglyMeasurable]
    rw [law,integral_map (native_residual_measurable E R fav riv slot slot_measurable ell).aemeasurable
      measurable_id.aestronglyMeasurable]
    exact hl
  have first : m ≤ ∫ z,Xobs 0 z ∂μ := by
    have hh := step 0 hk
    simp only [ite_true] at hh
    exact hh.exists.choose_spec
  have means : ∀ i<k, ∀ᵐ ω ∂μ, m ≤ ScalarExit.priorMean μ ℱ Xobs i ω := by
    intro i hik
    cases i with
    | zero => exact Filter.Eventually.of_forall fun _ ↦ first
    | succ i =>
      have hh := step (i+1) hik
      simp only [Nat.add_one_ne_zero,ite_false] at hh
      filter_upwards [hh,condExp_ae_eq_integral_condExpKernel (ℱ.le i) (hi (i+1))] with ω hω heq
      change m ≤ ∫ z,Xobs (i+1) z ∂condExpKernel μ (ℱ i) ω at hω
      simpa only [ScalarExit.priorMean,heq] using hω
  exact ScalarExit.observed_battery μ ℱ Xobs adapted binary hk hε hε1 means

end
end MindFormal.CountableScopeRepair
