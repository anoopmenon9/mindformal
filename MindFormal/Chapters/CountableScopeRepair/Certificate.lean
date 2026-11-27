import MindFormal.Chapters.CountableScopeRepair.Residuals
import MindFormal.Example.LeadConfidence.Coordinates
import MindFormal.Equations.ComparisonLoad
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
namespace MindFormal.CountableScopeRepair
noncomputable section
open LeadConfidence Set MeasureTheory ProbabilityTheory ItoFiltration Transactions
open scoped NNReal ENNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Countable J] [DecidableEq J]

/-- OC1.13: the stopped bracket event closes the actual full writer box.
The supports are bounded on the coefficient box, and fraction subtraction
then gives the target error on the actual run. No closure or path error is
an assumption. The original own loading may depend on the whole state. -/
theorem own_coefficient_certificate (E : NativeHistory Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon) (fav riv : Fin N) (j : J) (υ : ℝ)
    {a X Xr W v : ℝ} (hax : a ≤ X) (hxr : X ≤ Xr)
    (F : WriterIndex N n T → ℝ) (b V : InnovationIndex N n T → ℝ)
    (hF : ∀ c, 0 ≤ F c) (hb : ∀ c, 0 ≤ b c) (hV : ∀ c, 0 ≤ V c)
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
        ((E.supportHistory ω).pulse t) s (writerCoord c)| ≤ F c)
    (close : ∀ ω ∈ cap, ∀ c,
      |(E.supportHistory ω).state 0 (writerCoord c)|+F c*H+b (.inl c)<writerCap W v c)
    (Zbar dZ : Fin N → ℝ) (hbar : ∀ i, 0 ≤ Zbar i)
    (supports : ∀ ω ∈ cap, ∀ t ≤ H, ∀ s, InCorridorBox 0 X Xr W v s → ∀ i,
      |assembledInputs (E.supportHistory ω).data ((E.supportHistory ω).input t)
        ((E.supportHistory ω).pulse t) s i-Zbar i| ≤ dZ i)
    (budget : ∀ ω ∈ cap, ∀ c, comparisonBracket E (coordinateRead (innovationCoord c))
      (fun k ↦ haveI := E.ground.probability;
        constRow E.horizon (contrastLoading fav riv j υ c k))
      (fun ω ↦ min ((E.supportHistory ω).hitTime false 0)
        (writerExit E.supportHistory writerCoord (writerCap W v) ω)) H ω ≤ ENNReal.ofReal (V c)) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1-min 1 (ε+∑ c,bracketPrice (b c) (V c)) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ t ≤ stopTime ((E.supportHistory ω).hitTime false 0) H,
        InCorridorBox 0 X Xr W v ((E.supportHistory ω).state t) ∧
        (∀ i, |(E.supportHistory ω).target i t-normalizedTarget E.mind.activity.σ E.mind.activity.g Zbar i| ≤
          comparisonTargetError E.mind.activity.σ Zbar dZ i) ∧
        ∀ c, |(E.supportHistory ω).driver t (innovationCoord c)-
          ∑' k,contrastLoading fav riv j υ c k*
            BrownianFiltration.continuousSources E.ground.brownian ω k t| ≤ b c := by
  let τ := fun ω ↦ min ((E.supportHistory ω).hitTime false 0)
    (writerExit E.supportHistory writerCoord (writerCap W v) ω)
  have hτ : IsStoppingTime E.ground.filtration τ :=
    (first_native_stopping E).min (writerExit_stopping E writerCoord (writerCap W v))
  obtain ⟨good,hm,hgc,hmass,hnoise⟩ := residual_bracket_event E innovationCoord
    (contrastLoading fav riv j υ) j (by intro c k hkj; cases c <;> simp [contrastLoading, hkj]) τ hτ hH b V hV hb hpos cap hcapm hcap budget
  refine ⟨good,hm,hgc,hmass,fun ω hω ↦ ?_⟩
  have hωc := hgc hω
  have raw (t : ℝ≥0) (ht : t ≤ H)
      (ha : (t:WithTop ℝ≥0) ≤ (E.supportHistory ω).hitTime false 0)
      (hw : (t:WithTop ℝ≥0) ≤ writerExit E.supportHistory writerCoord (writerCap W v) ω) :=
    (hnoise ω hω).2 t ht (le_min ha hw)
  have closed := decision_box_closure E.supportHistory ω H fav riv hax hxr F
    (fun c ↦ b (.inl c)) (fun i ↦ b (.inr i)) hF (fun c ↦ hb (.inl c))
    (read ω hωc) (start ω hωc) (rstart ω hωc)
    (by simpa only [E.data_native, EquationInstance.drift] using xcap ω hωc)
    (coeff ω hωc) (fun t ht ha hw ↦ by
      refine ⟨fun c ↦ ?_,fun i hi ↦ ?_⟩
      · simpa only [innovationCoord,Sum.elim_inl,contrast_sum_writer,sub_zero] using raw t ht ha hw (.inl c)
      · have hf : i ≠ fav := fun he ↦ hi (by simp [he])
        have hr : i ≠ riv := fun he ↦ hi (by simp [he])
        simpa [innovationCoord,contrast_sum,hf,hr] using raw t ht ha hw (.inr i))
    (close ω hωc)
  intro t ht
  have htH : t ≤ H := ht.trans (WithTop.coe_le_coe.mp (by rw [coe_stopTime]; exact min_le_left _ _))
  have hta : (t:WithTop ℝ≥0) ≤ (E.supportHistory ω).hitTime false 0 :=
    (WithTop.coe_le_coe.mpr ht).trans (by rw [coe_stopTime]; exact min_le_right _ _)
  have htw := (WithTop.coe_le_coe.mpr ht).trans closed.1.le
  refine ⟨(closed.2 t ht).1,?_,raw t htH hta htw⟩
  intro i
  have hbound := comparison_target_bound (g := E.mind.activity.g) E.mind.activity.σ_pos _ Zbar dZ
    (fun k ↦ (E.supportHistory ω).data.transform.nonneg _) hbar
    (supports ω hωc t htH _ (closed.2 t ht).1) i
  unfold PhysicalGlobalData.target
  unfold MindFormal.assembledInputs
  simp only [E.data_native, EquationInstance.drift]
  simpa only [E.data_native, EquationInstance.drift] using hbound

end
end MindFormal.CountableScopeRepair
