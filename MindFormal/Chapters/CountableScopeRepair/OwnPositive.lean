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

/-- The source strict overconfidence margin, applied after deriving all
native intervals from the original own-noise coefficient certificate. -/
theorem own_positive_gap (E : NativeHistory Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (fav riv : Fin N) (j : J) (υ : ℝ)
    (R h : ℝ≥0) (hHR : H ≤ R) (hh : 0<h) (hfr : fav ≠ riv) (hυ : υ ≠ 0)
    {a X Xr W v : ℝ} (hax : a ≤ X) (hxr : X ≤ Xr)
    (Fw : WriterIndex N n T → ℝ) (b V : InnovationIndex N n T → ℝ)
    (hF : ∀ c, 0 ≤ Fw c) (hb : ∀ c, 0 ≤ b c) (hV : ∀ c, 0 ≤ V c)
    (hpos : ∀ c, V c ≠ 0 → 0 < b c)
    (cap : Set Ω) (hcapm : MeasurableSet cap) {ε : ℝ}
    (hcap : 1-ε ≤ E.ground.μ.real cap)
    (read : ∀ ω ∈ cap, ∀ t ∈ Icc (0:ℝ) H, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      0 ≤ (E.supportHistory ω).reads.guards false ((E.supportHistory ω).realPath t) i ↔
        a ≤ mindActivity ((E.supportHistory ω).state t) i)
    (start : ∀ ω ∈ cap, ∀ i ∈ ({fav,riv}:Set (Fin N)), mindActivity ((E.supportHistory ω).state 0) i<a)
    (rstart : ∀ ω ∈ cap, ∀ i l, mindTrace ((E.supportHistory ω).state 0) i l ≤ Xr)
    (xcap : ∀ ω ∈ cap, ∀ i, i ∉ ({fav,riv}:Set (Fin N)) →
      max (mindActivity ((E.supportHistory ω).state 0) i) (1-E.mind.activity.g)+2*b (.inr i) ≤ X)
    (coeff : ∀ ω ∈ cap, ∀ t ≤ H, ∀ s, InCorridorBox 0 X Xr W v s → ∀ c,
      |assembledDrift (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s (writerCoord c)| ≤ Fw c)
    (close : ∀ ω ∈ cap, ∀ c,
      |(E.supportHistory ω).state 0 (writerCoord c)|+Fw c*H+b (.inl c)<writerCap W v c)
    (Zbar dZ : Fin N → ℝ) (hbar : ∀ i, 0 ≤ Zbar i)
    (supports : ∀ ω ∈ cap, ∀ t ≤ H, ∀ s, InCorridorBox 0 X Xr W v s → ∀ i,
      |assembledInputs (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s i-Zbar i| ≤ dZ i)
    (budget : ∀ ω ∈ cap, ∀ c, comparisonBracket E (coordinateRead (innovationCoord c))
      (fun k ↦ haveI := E.ground.probability;
        constRow E.horizon (contrastLoading fav riv j υ c k))
      (fun ω ↦ min ((E.supportHistory ω).hitTime false 0)
        (writerExit E.supportHistory writerCoord (writerCap W v) ω)) H ω ≤ ENNReal.ofReal (V c))
    {S d L d₀ dT bres drep delay : ℝ}
    (hL : L=2*a-S) (he : 0 ≤ d₀) (hT : 0 ≤ dT) (hres : 0 ≤ bres) (hdrep : 0 ≤ drep)
    (interior : 2*(d₀+dT+2*bres)<L) (margin : L+4*(d₀+dT+2*bres)<S)
    (enter : ∀ ω ∈ cap, ∀ i ∈ ({fav,riv}:Set (Fin N)),
      |mindActivity ((E.supportHistory ω).state 0) i-S/2| ≤ d₀)
    (reference : normalizedTarget E.mind.activity.σ E.mind.activity.g Zbar fav=(S+d)/2 ∧
      normalizedTarget E.mind.activity.σ E.mind.activity.g Zbar riv=(S-d)/2)
    (targetBill : comparisonTargetError E.mind.activity.σ Zbar dZ fav ≤ dT ∧
      comparisonTargetError E.mind.activity.σ Zbar dZ riv ≤ dT)
    (residualBill : b (.inr fav) ≤ bres ∧ b (.inr riv) ≤ bres)
    (exclude : ∀ ω ∈ cap, ∀ s : PhysicalState N n T Λ, InCorridorBox 0 X Xr W v s.val →
      (∀ i, i ∉ ({fav,riv}:Set (Fin N)) → mindActivity s.val i ≤
        max (mindActivity ((E.supportHistory ω).state 0) i)
          (normalizedTarget E.mind.activity.σ E.mind.activity.g Zbar i+
            comparisonTargetError E.mind.activity.σ Zbar dZ i)+2*b (.inr i)) →
      ∀ i, i ∉ ({fav,riv}:Set (Fin N)) → (E.supportHistory ω).reads.guards false s i<0)
    (slot : Ω → ℕ) (ell : Fin N → ℝ) (band : Set (Fin N)) (I : Set ℝ)
    (F : ℝ → ℝ) (LF : ℝ≥0) (lip : LipschitzOnWith LF F (Ici 0))
    (scale : F L ∈ Icc (1/2:ℝ) 1)
    (range : ∀ k ∈ band, ell k ∈ Icc (1/2:ℝ) 1)
    (bin : Icc (F L-(2*LF*(d₀+dT+2*bres)+drep))
      (F L+(2*LF*(d₀+dT+2*bres)+drep)) ⊆ I)
    (report : ∀ ω ∈ cap, ∀ t w,
      (((E.supportHistory ω).native H false).search 0).event=some (t,w) →
      w ∈ ({fav,riv}:Set (Fin N)) →
      ∃ tr k, E.supportRecord R false (slot ω) ω=(tr,Sum.inl k) ∧ k ∈ band ∧
        t ≤ tr ∧ tr ≤ t+delay ∧
        |ell k-F (|mindActivity ((E.supportHistory ω).state t) fav-
          mindActivity ((E.supportHistory ω).state t) riv|)| ≤ drep)
    (slot_measurable : Measurable slot) (bin_measurable : MeasurableSet I)
    (priced : min 1 (ε+∑ c,bracketPrice (b c) (V c))+
      ScalarExit.blockBill E.mind.activity.ν d υ (L+2*(d₀+dT+2*bres)) H h<1) :
    let ε := min 1 (ε+∑ c,bracketPrice (b c) (V c))+ScalarExit.blockBill E.mind.activity.ν d υ (L+2*(d₀+dT+2*bres)) H h
    let πp := ScalarExit.probability (E.mind.activity.ν/(4*υ^2)) d
      (-L-2*(d₀+dT+2*bres)) (L-2*(d₀+dT+2*bres)) 0
    let D := feeCompleted E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) slot band delay ∩
      (feeRating E R slot ell) ⁻¹' I
    let C := {ω | (feeAnswerRecord E R (fun _ ↦ fav) (fun _ ↦ riv) (fun _ ↦ 0) ω).2=Sum.inl fav}
    let Q := feeRating E R slot ell
    let DQ := (2*LF*(d₀+dT+2*bres)+drep+ε/2)/(1-ε)
    0 < F L-min 1 ((πp+ε)/(1-ε))-DQ →
      0<E.ground.μ.real D ∧ 0 < (∫ ω in D,Q ω ∂E.ground.μ)/E.ground.μ.real D-
        E.ground.μ.real (D ∩ C)/E.ground.μ.real D := by
  have hh := own_finite_intervals E hH fav riv j υ R h hHR hh hfr hυ hax hxr
    Fw b V hF hb hV hpos cap hcapm hcap read start rstart xcap coeff close Zbar dZ hbar supports budget
    hL he hT hres hdrep interior margin enter reference targetBill residualBill exclude
    slot ell band I F LF lip scale range bin report slot_measurable bin_measurable priced
  dsimp only
  intro strict
  exact ⟨hh.2.1,strict.trans_le hh.2.2.2.2.2.1⟩

end
end MindFormal.CountableScopeRepair
