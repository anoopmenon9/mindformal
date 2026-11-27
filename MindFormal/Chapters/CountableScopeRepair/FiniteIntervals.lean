import MindFormal.Chapters.CountableScopeRepair.Definitions
import MindFormal.Chapters.CountableScopeRepair.NativeReport
import MindFormal.Chapters.Ch12.LeadConfidence.Intervals
import MindFormal.Example.LeadConfidence.FiniteSandwich
import MindFormal.Tools.ScalarExit.ReferenceBill
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.CountableScopeRepair
noncomputable section
open LeadConfidence Set MeasureTheory ProbabilityTheory Judgment ItoFiltration
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J]

/-- OC1.15--17 from the derived stopped coefficient event. This internal
composition lemma retains the original answer and rating slots and the
completed-bin denominator. `own_finite_intervals` discharges its path bounds
from the original coefficient and residual-bracket certificate. -/
theorem moving_report_intervals (E : NativeHistory Ω N n T Λ J)
    (H R h : ℝ≥0) (hHR : H ≤ R) (hh : 0<h) (fav riv : Fin N) (j : J)
    {υ a S d L d₀ dT b ε₀ drep delay : ℝ}
    (hυ : υ ≠ 0) (hL : L=2*a-S) (he : 0 ≤ d₀) (hT : 0 ≤ dT) (hb : 0 ≤ b)
    (hdrep : 0 ≤ drep) (interior : 2*(d₀+dT+2*b)<L) (margin : L+4*(d₀+dT+2*b)<S)
    (good : Set Ω) (hg : MeasurableSet good) (mass : 1-ε₀ ≤ E.ground.μ.real good)
    (read : ∀ ω ∈ good, ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) i ↔
        a ≤ mindActivity ((E.supportHistory ω).state t) i)
    (start : ∀ ω ∈ good, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      mindActivity ((E.supportHistory ω).state 0) i<a ∧
      |mindActivity ((E.supportHistory ω).state 0) i-S/2| ≤ d₀)
    (coeff : ∀ ω ∈ good, ∀ t ≤ stopTime ((E.supportHistory ω).hitTime false 0) H,
      |(E.supportHistory ω).target fav t-(S+d)/2| ≤ dT ∧
      |(E.supportHistory ω).target riv t-(S-d)/2| ≤ dT ∧
      |(E.supportHistory ω).driver t (.inr (.inl fav))-
        υ*BrownianFiltration.continuousSources E.ground.brownian ω j t| ≤ b ∧
      |(E.supportHistory ω).driver t (.inr (.inl riv))+
        υ*BrownianFiltration.continuousSources E.ground.brownian ω j t| ≤ b ∧
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) →
        (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) i<0)
    (slot : Ω → ℕ) (ell : Fin N → ℝ) (band : Set (Fin N)) (I : Set ℝ)
    (F : ℝ → ℝ) (LF : ℝ≥0) (lip : LipschitzOnWith LF F (Ici 0))
    (scale : F L ∈ Icc (1/2:ℝ) 1)
    (range : ∀ k ∈ band, ell k ∈ Icc (1/2:ℝ) 1)
    (bin : Icc (F L-(2*LF*(d₀+dT+2*b)+drep))
      (F L+(2*LF*(d₀+dT+2*b)+drep)) ⊆ I)
    (report : ∀ ω ∈ good, ∀ t w,
      (((E.supportHistory ω).native H false).search 0).event=some (t,w) →
      w ∈ ({fav,riv}:Set (Fin N)) →
      ∃ tr k, E.supportRecord R false (slot ω) ω=(tr,Sum.inl k) ∧ k ∈ band ∧
        t ≤ tr ∧ tr ≤ t+delay ∧
        |ell k-F (|mindActivity ((E.supportHistory ω).state t) fav-
          mindActivity ((E.supportHistory ω).state t) riv|)| ≤ drep)
    (completed_measurable : MeasurableSet
      (feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ∩
        (feeRating E R slot ell) ⁻¹' I))
    (rating_integrable : IntegrableOn (feeRating E R slot ell)
      (feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ∩
        (feeRating E R slot ell) ⁻¹' I) E.ground.μ)
    (priced : ε₀+ScalarExit.blockBill E.mind.activity.ν d υ (L+2*(d₀+dT+2*b)) H h<1) :
    let ε := ε₀+ScalarExit.blockBill E.mind.activity.ν d υ (L+2*(d₀+dT+2*b)) H h
    let πm := ScalarExit.probability (E.mind.activity.ν/(4*υ^2)) d
      (-L+2*(d₀+dT+2*b)) (L+2*(d₀+dT+2*b)) 0
    let πp := ScalarExit.probability (E.mind.activity.ν/(4*υ^2)) d
      (-L-2*(d₀+dT+2*b)) (L-2*(d₀+dT+2*b)) 0
    let D := feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ∩
      (feeRating E R slot ell) ⁻¹' I
    let C := {ω | (feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) ω).2=Sum.inl fav}
    let Q := feeRating E R slot ell
    let DQ := (2*LF*(d₀+dT+2*b)+drep+ε/2)/(1-ε)
    1-ε ≤ E.ground.μ.real D ∧ 0<E.ground.μ.real D ∧
      max 0 (πm-ε) ≤ E.ground.μ.real (D ∩ C)/E.ground.μ.real D ∧
      E.ground.μ.real (D ∩ C)/E.ground.μ.real D ≤ min 1 ((πp+ε)/(1-ε)) ∧
      |(∫ ω in D,Q ω ∂E.ground.μ)/E.ground.μ.real D-F L| ≤ DQ ∧
      F L-min 1 ((πp+ε)/(1-ε))-DQ ≤
        (∫ ω in D,Q ω ∂E.ground.μ)/E.ground.μ.real D-E.ground.μ.real (D ∩ C)/E.ground.μ.real D ∧
      (∫ ω in D,Q ω ∂E.ground.μ)/E.ground.μ.real D-E.ground.μ.real (D ∩ C)/E.ground.μ.real D ≤
        F L-max 0 (πm-ε)+DQ := by
  have := E.ground.probability
  let e := d₀+dT+2*b
  let B := fun t ω ↦ BrownianFiltration.continuousSources E.ground.brownian ω j t
  let Z := ScalarExit.ouPath E.mind.activity.ν d 0 (2*υ) B
  let outer := levelHit (fun t ω ↦ |Z t ω|) (L+2*e)
  let G := good ∩ {ω | outer ω ≤ H}
  let Am := {ω | stoppedValue Z (levelHit (fun t ω ↦ |Z t ω-2*e|) L) ω=L+2*e}
  let Ap := {ω | stoppedValue Z (levelHit (fun t ω ↦ |Z t ω+2*e|) L) ω=L-2*e}
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hLp : 0<L := by dsimp [e] at *; linarith
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian := E.brownian
  have bill := ScalarExit.reference_bill (d := d) hB E.completed j E.mind.activity.ν_pos.le hυ he0 interior H h hh good hg mass
  have native (ω : Ω) (hω : ω ∈ G) : ∃ t w,
      (((E.supportHistory ω).native H false).search 0).event=some (t,w) ∧
      w ∈ ({fav,riv}:Set (Fin N)) ∧
      |(|mindActivity ((E.supportHistory ω).state t) fav-mindActivity ((E.supportHistory ω).state t) riv|)-L| ≤ 2*e ∧
      (ω ∈ Am → w=fav) ∧ (w=fav → ω ∈ Ap) := by
    have hfin : outer ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := H)) hω.2
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hrH : r ≤ H := WithTop.coe_le_coe.mp (hr.symm ▸ hω.2)
    obtain ⟨t,w,ht,_,hp,_,hlead,hm,hp'⟩ := finite_native_sandwich (E.supportHistory ω) H r hrH fav riv B
      (fun ω ↦ (BrownianFiltration.continuousSources E.ground.brownian ω j).continuous)
      (fun ω ↦ BrownianFiltration.continuousSources_zero ω j) ω hL he hT hb interior margin
      (read ω hω.1) (start ω hω.1) (fun t _ ht ↦ coeff ω hω.1 t (by
        rw [native_cap_eq] at ht
        exact ht)) (by simpa only [E.data_native, EquationInstance.drift, outer, Z, e] using hr.symm)
    simp only [E.data_native, EquationInstance.drift] at hm hp'
    exact ⟨t,w,ht,hp,hlead,hm,hp'⟩
  have result (ω : Ω) (hω : ω ∈ G) : ∃ t w,
      feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ω ∧
      feeRating E R slot ell ω ∈ I ∧
      |feeRating E R slot ell ω-F L| ≤ 2*LF*e+drep ∧
      feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) ω=(t,Sum.inl w) ∧
      (ω ∈ Am → w=fav) ∧ (w=fav → ω ∈ Ap) := by
    obtain ⟨t,w,ht,hp,hlead,hm,hp'⟩ := native ω hω
    have report' := native_report_completion E ω hHR fav riv slot ell band I F LF hLp.le lip bin
      ht hp hlead (report ω hω.1 t w ht hp)
    exact ⟨t,w,report'.1,report'.2.1,report'.2.2.1,report'.2.2.2,hm,hp'⟩
  have hrange (ω : Ω) (hω : ω ∈ feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ∩
      (feeRating E R slot ell) ⁻¹' I) : feeRating E R slot ell ω ∈ Icc (1/2:ℝ) 1 := by
    obtain ⟨ta,tr,i,k,_,_,hr,hk,_⟩ := hω.1
    simpa only [feeRating,hr,Sum.elim_inl] using range k hk
  have answer := completed_intervals (dQ := 2*LF*e+drep) E.ground.μ _ _ Am Ap G completed_measurable bill.1
    (feeRating E R slot ell) rating_integrable hrange scale priced (by positivity) bill.2.1
    (fun ω hω ↦ by obtain ⟨t,w,hd,hi,_⟩ := result ω hω; exact ⟨hd,hi⟩)
    (fun ω hω hm ↦ by
      obtain ⟨t,w,_,_,_,ha,hw,_⟩ := result ω hω
      change (feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) ω).2=Sum.inl fav
      rw [ha,hw hm])
    (fun ω hω hc ↦ by
      obtain ⟨t,w,_,_,_,ha,_,hw⟩ := result ω hω
      have heq : w=fav := by
        change (feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) ω).2=Sum.inl fav at hc
        simpa only [ha,Prod.snd,Sum.inl.injEq] using hc
      exact hw heq)
    (fun ω hω ↦ by obtain ⟨t,w,_,_,heq,_⟩ := result ω hω; exact heq)
  rw [bill.2.2.1,bill.2.2.2] at answer
  exact answer

end
end MindFormal.CountableScopeRepair
