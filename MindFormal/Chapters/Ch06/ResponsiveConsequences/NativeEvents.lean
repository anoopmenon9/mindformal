import MindFormal.Equations.NativeRaceCertificate
import MindFormal.Chapters.Ch11.ReachablePassage.Certificate
import MindFormal.Chapters.Ch06.ResponsiveConsequences.Perturbation
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- The source's transverse crossing estimate, proved from native attainment
and first-race exclusion. The read error may be zero. Qualification includes
both IV guards (their minimum), and dominance includes the actual score race. -/
theorem transverse_native {N : ℕ} {guard score ref : ℝ → Fin N → ℝ}
    {release H τ ε m : ℝ} (S : NativeSearch guard score release H) (w : Fin N)
    (hm : 0 < m) (he : 0 ≤ ε)
    (fits : release ≤ τ+2*ε/m ∧ τ+2*ε/m ≤ H)
    (error : ∀ t ∈ Icc release H, ∀ j, |guard t j-ref t j| ≤ ε)
    (slope_before : ∀ t ∈ Ico release τ, ref t w ≤ -m*(τ-t))
    (slope_after : ∀ t ∈ Icc τ (τ+2*ε/m), m*(t-τ) ≤ ref t w)
    (earlier : ∀ t ∈ Ico release (τ-2*ε/m), ∀ j, j ≠ w → ref t j+ε < 0)
    (dominance : ∀ t ∈ Icc (τ-2*ε/m) (τ+2*ε/m), ∀ j, j ≠ w →
      0 ≤ guard t j → 0 ≤ guard t w ∧ score t j < score t w) :
    ∃ t ∈ Icc (τ-2*ε/m) (τ+2*ε/m), S.event = some (t,w) ∧ |t-τ| ≤ 2*ε/m := by
  have hrad : 0 ≤ 2*ε/m := div_nonneg (by positivity) hm.le
  have hmrad : m*(2*ε/m) = 2*ε := by field_simp
  have hbefore : ∀ t, release ≤ t → t < τ-2*ε/m → ∀ j, guard t j < 0 := by
    intro t hrt htl j
    have htH : t ∈ Icc release H := ⟨hrt,htl.le.trans ((by linarith :
      τ-2*ε/m ≤ τ+2*ε/m).trans fits.2)⟩
    have ha := (abs_le.mp (error t htH j)).2
    by_cases hj : j = w
    · subst j
      have hb := slope_before t ⟨hrt,by linarith⟩
      have hc : m*(2*ε/m) < m*(τ-t) :=
        mul_lt_mul_of_pos_left (by linarith) hm
      linarith
    · linarith [earlier t ⟨hrt,htl⟩ j hj]
  have hqual : 0 ≤ guard (τ+2*ε/m) w := by
    have ha := (abs_le.mp (error _ ⟨fits.1,fits.2⟩ w)).1
    have hb := slope_after _ ⟨by linarith,le_rfl⟩
    linarith
  obtain ⟨t,ht,hevent⟩ := native_first_certificate S w fits.1 fits.2 hbefore hqual dominance
  refine ⟨t,ht,hevent,abs_le.mpr ?_⟩
  constructor <;> linarith [ht.1,ht.2]

/-- A strictly qualified released selection inherits exactly the release
clock. It need not be the only qualifying content: the score margin fixes it. -/
theorem released_native {N : ℕ} {guard score : ℝ → Fin N → ℝ}
    {release H : ℝ} (S : NativeSearch guard score release H) (w : Fin N)
    (hH : release ≤ H) (qualifies : 0 ≤ guard release w)
    (dominance : ∀ j, j ≠ w → 0 ≤ guard release j → score release j < score release w) :
    S.event = some (release,w) := by
  obtain ⟨t,ht,he⟩ := native_first_certificate S w (L := release) (U := release) le_rfl hH
    (fun t hr ht ↦ False.elim ((not_lt_of_ge hr) ht)) qualifies
    (fun t ht j hj hq ↦ by
      have he : t = release := le_antisymm ht.2 ht.1
      subst t; exact ⟨qualifies,dominance j hj hq⟩)
  have heq : t = release := le_antisymm ht.2 ht.1
  simpa only [heq] using he

/-- The changed focus support is priced by both ends of every interval. -/
theorem pulse_interval_bill {K : ℕ} (start finish start' finish' : Fin K → ℝ)
    (pause : ℝ) (hfinish : ∀ j, finish j = start j+pause)
    (hfinish' : ∀ j, finish' j = start' j+pause) :
    (∑ j, (|start j-start' j|+|finish j-finish' j|)) = 2*∑ j, |start j-start' j| := by
  simp_rw [hfinish,hfinish',add_sub_add_right_eq_sub]
  rw [Finset.sum_add_distrib]
  ring

/-- SR13's response/mode charge uses only completed prefix shifts. The
response-statistics estimate is precisely its source-granted causal hold. -/
theorem responsive_bill {Fmode Lu Lret dstream dt inputCost modeCost : ℝ}
    (hLu : 0 ≤ Lu) (input : inputCost ≤ dstream+Lret*dt)
    (mode : modeCost ≤ 2*Fmode*dt) :
    Lu*inputCost+modeCost ≤ Lu*dstream+(2*Fmode+Lu*Lret)*dt := by
  have hh := mul_le_mul_of_nonneg_left input hLu
  linarith

end
end MindFormal.ResponsiveConsequences
