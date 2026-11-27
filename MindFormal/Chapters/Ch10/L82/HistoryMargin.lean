import MindFormal.Chapters.Ch10.L82.HistoryEnergy

set_option linter.style.header false
set_option linter.style.whitespace false

/-! Finite native-read margins at D7's equality-on convention.
The enclosure event remains an explicit conditional scope in these support
lemmas. In particular this file does not supply any of the seven acquired
references, their episode statistics, or their complete enclosure events. -/
namespace MindFormal.Logic.L82
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open ItoFiltration

def historyBudget {H : ℝ} (nu d0 : ℝ) (d : ℝ → ℝ) (t : HorizonTime H) : ℝ :=
  2*Real.exp (-nu*t)*(d0+nu*(∫ s in (0:ℝ)..(t:ℝ),Real.exp (nu*s)*d s))

theorem historyBudget_convolution {H : ℝ} (nu d0 : ℝ) (d : ℝ → ℝ)
    (t : HorizonTime H) :
    historyBudget nu d0 d t = 2*Real.exp (-nu*t)*d0+
      2*nu*(∫ s in (0:ℝ)..(t:ℝ),Real.exp (-nu*((t:ℝ)-s))*d s) := by
  rw [historyBudget,← mismatch_convolution nu d t]
  ring

theorem historyBudget_nonnegative {H nu d0 : ℝ} (hnu : 0 ≤ nu) (hd0 : 0 ≤ d0)
    (d : ℝ → ℝ) (hn : ∀ s ∈ Icc (0:ℝ) H,0 ≤ d s) (t : HorizonTime H) :
    0 ≤ historyBudget nu d0 d t := by
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    (add_nonneg hd0 (mul_nonneg hnu (weighted_integral_nonnegative d hn t)))

theorem decay_growth (nu t : ℝ) : Real.exp (-nu*t)*Real.exp (nu*t)=1 := by
  rw [← Real.exp_add,show -nu*t+nu*t=0 by ring,Real.exp_zero]

/-- Crossing to the other side of D7's bar costs at least the reference
distance. The strict reference clearance excludes a reference tie. -/
theorem disagreement_cost {a r bar : ℝ} (h : ¬ (bar ≤ a ↔ bar ≤ r)) :
    |r-bar| ≤ |a-r| := by
  by_cases hr : bar ≤ r
  · have ha : a < bar := lt_of_not_ge fun ha ↦ h ⟨fun _ ↦ hr,fun _ ↦ ha⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hr),abs_of_neg (by linarith : a-r<0)]
    linarith
  · have ha : bar ≤ a := by
      by_contra han
      exact h ⟨fun hba ↦ (han hba).elim,fun hbr ↦ (hr hbr).elim⟩
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hr)),
      abs_of_nonneg (by linarith : 0 ≤ a-r)]
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def readDisagreement (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (t : HorizonTime (E.horizon:ℝ)) (bar reference : ℝ) : Set Ω :=
  {ω | ¬ (bar ≤ mindActivity ((ownGlobal E ω).state t) i ↔ bar ≤ reference)}

/-- On the actual enclosure event, disagreement forces the original
weighted innovation to reach the exact margin threshold. Compactness pays
for the supremum, so no strict/weak crossing convention is silently changed. -/
theorem own_disagreement_implies_excursion
    (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (referenceTarget : ℝ → ℝ)
    (hreference : IntervalIntegrable referenceTarget volume 0 (E.horizon:ℝ))
    (referenceStart : ℝ) (hstartRef : 0 ≤ referenceStart)
    (htargetRef : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),0 ≤ referenceTarget s)
    (d : ℝ → ℝ) (hd : IntervalIntegrable d volume 0 (E.horizon:ℝ))
    (hn : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),0 ≤ d s)
    (t : HorizonTime (E.horizon:ℝ)) {d0 bar : ℝ} (hd0 : 0 ≤ d0) :
    let r := referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
      referenceTarget hreference t
    let b := Real.exp (E.mind.activity.ν*t)*
      (|r-bar|-historyBudget E.mind.activity.ν d0 d t)/2
    ∀ᵐ ω ∂E.ground.μ,
      |mindActivity (E.start.state ω).val i-referenceStart| ≤ d0 →
      (∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),
        |ownCompleteTarget E i ω s-referenceTarget s| ≤ d s) →
      ω ∈ readDisagreement E i t bar r →
        ∃ s ≤ (t:ℝ).toNNReal,b ≤ |ownWeightedActivity E i s ω| := by
  have := E.ground.probability
  dsimp only
  filter_upwards [own_history_Z_formula E i,
    (itoVecCont_spec E.bridge.brownian E.horizon (weightedActivityRow E i)).1]
    with ω hZ hc hs ht hwrong
  by_contra hno
  change Continuous (fun s ↦ ownWeightedActivity E i s ω) at hc
  obtain ⟨smax,hsmax,hmax⟩ := (isCompact_Icc (a := (0:ℝ≥0))
    (b := (t:ℝ).toNNReal)).exists_isMaxOn
      (nonempty_Icc.mpr (by positivity)) hc.abs.continuousOn
  have hstrict : |ownWeightedActivity E i smax ω| <
      Real.exp (E.mind.activity.ν*t)*
        (|referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
          referenceTarget hreference t-bar|-historyBudget E.mind.activity.ν d0 d t)/2 :=
    lt_of_not_ge fun h ↦ hno ⟨smax,hsmax.2,h⟩
  have hnoise : ∀ s : HorizonTime (E.horizon:ℝ),s ≤ t →
      |ownWeightedActivity E i (s:ℝ).toNNReal ω| ≤
        |ownWeightedActivity E i smax ω| := by
    intro s hst
    exact hmax ⟨by positivity,Real.toNNReal_le_toNNReal hst⟩
  have herr := own_reference_error_of_identity E i referenceTarget hreference referenceStart
    hstartRef htargetRef d hd hn t hd0 (abs_nonneg _) ω hZ hs ht hnoise
  have hcost := disagreement_cost (show ¬ (bar ≤
    mindActivity ((ownGlobal E ω).state t) i ↔ bar ≤
      referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
        referenceTarget hreference t) from hwrong)
  have hscale := mul_lt_mul_of_pos_left hstrict
    (show 0 < 2*Real.exp (-E.mind.activity.ν*t) by positivity)
  have hcancel := decay_growth E.mind.activity.ν (t:ℝ)
  have halg : 2*Real.exp (-E.mind.activity.ν*t)*
      (Real.exp (E.mind.activity.ν*t)*
        (|referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
          referenceTarget hreference t-bar|-historyBudget E.mind.activity.ν d0 d t)/2) =
      |referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
        referenceTarget hreference t-bar|-historyBudget E.mind.activity.ν d0 d t := by
    calc
      _ = (Real.exp (-E.mind.activity.ν*t)*Real.exp (E.mind.activity.ν*t))*
          (|referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
            referenceTarget hreference t-bar|-historyBudget E.mind.activity.ν d0 d t) := by ring
      _ = _ := by rw [hcancel,one_mul]
  rw [halg] at hscale
  dsimp only [historyBudget] at hscale
  linarith

/-- LM1.6 in its energy form, conditional only on the expressly stated
entering/complete-target enclosure. No independence from that event is used. -/
theorem own_disagreement_bound
    (E : StateExperiment Ω N n T Λ J) (i : Fin N)
    (referenceTarget : ℝ → ℝ)
    (hreference : IntervalIntegrable referenceTarget volume 0 (E.horizon:ℝ))
    (referenceStart : ℝ) (hstartRef : 0 ≤ referenceStart)
    (htargetRef : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),0 ≤ referenceTarget s)
    (d : ℝ → ℝ) (hd : IntervalIntegrable d volume 0 (E.horizon:ℝ))
    (hn : ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),0 ≤ d s)
    (t : HorizonTime (E.horizon:ℝ)) {d0 bar G εenv : ℝ} (hd0 : 0 ≤ d0)
    (hG : ∀ z ∈ instanceArgumentDomain,
      ∑ j,(E.mind.amplitude z (.inr (.inl i)) j)^2 ≤ G^2)
    (hV : 0 < activityEnergy E.mind.activity.ν G (t:ℝ).toNNReal)
    (A : Set Ω) (hmass : E.ground.μ.real Aᶜ ≤ εenv)
    (henv : ∀ᵐ ω ∂E.ground.μ,ω ∈ A →
      |mindActivity (E.start.state ω).val i-referenceStart| ≤ d0 ∧
      ∀ s ∈ Icc (0:ℝ) (E.horizon:ℝ),
        |ownCompleteTarget E i ω s-referenceTarget s| ≤ d s)
    (hgap : historyBudget E.mind.activity.ν d0 d t <
      |referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
        referenceTarget hreference t-bar|) :
    let r := referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
      referenceTarget hreference t
    let b := Real.exp (E.mind.activity.ν*t)*
      (|r-bar|-historyBudget E.mind.activity.ν d0 d t)/2
    E.ground.μ.real (readDisagreement E i t bar r) ≤ εenv+
      2*Real.exp (-b^2/(2*activityEnergy E.mind.activity.ν G (t:ℝ).toNNReal)) := by
  have := E.ground.probability
  dsimp only
  let r := referenceActivity E.horizon.coe_nonneg E.mind.activity.ν referenceStart
    referenceTarget hreference t
  let b := Real.exp (E.mind.activity.ν*t)*
    (|r-bar|-historyBudget E.mind.activity.ν d0 d t)/2
  let hit : Set Ω := {ω | ∃ s ≤ (t:ℝ).toNNReal,b ≤ |ownWeightedActivity E i s ω|}
  have hb : 0 < b := div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr hgap)) (by norm_num)
  have htH : (t:ℝ).toNNReal ≤ E.horizon := Real.toNNReal_le_iff_le_coe.mpr t.property.2
  have htail := own_weighted_tail E i hG _ htH hb hV
  have htailR : E.ground.μ.real hit ≤
      2*Real.exp (-b^2/(2*activityEnergy E.mind.activity.ν G (t:ℝ).toNNReal)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail
    simpa only [Measure.real,hit,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Real.exp _)] using h
  have hsub : E.ground.μ (readDisagreement E i t bar r) ≤ E.ground.μ (Aᶜ ∪ hit) := by
    apply measure_mono_ae
    filter_upwards [henv,own_disagreement_implies_excursion E i referenceTarget hreference
      referenceStart hstartRef htargetRef d hd hn t hd0] with ω he hi hw
    by_cases hA : ω ∈ A
    · exact Or.inr (hi (he hA).1 (he hA).2 hw)
    · exact Or.inl hA
  have hsubR := ENNReal.toReal_mono (measure_ne_top E.ground.μ (Aᶜ ∪ hit)) hsub
  exact hsubR.trans ((measureReal_union_le Aᶜ hit).trans (add_le_add hmass htailR))

end
end MindFormal.Logic.L82
