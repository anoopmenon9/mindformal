import MindFormal.Chapters.Ch03.RetainedWindows
import MindFormal.Chapters.Ch03.PromptFutureEvent
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.StateExperiment
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J] (E : StateExperiment Ω N n T Λ J)

/-- Complete-pool retained-reference bounds imply the next uncensored
native answer on the same path, including its actual remaining release.
This pathwise lemma is used only after FR8 constructs its innovation event. -/
theorem retained_answer_from_increments {Ht : ℝ≥0} (B : OwnBox E Ht)
    {ω : Ω} (hgood : E.own.data.toPhysicalNoiseData.Good ω) (hstream : ω ∈ B.stream)
    (p H : ℝ≥0) (hpH : p+H ≤ Ht)
    (hbox : ∀ t ∈ Icc (0 : ℝ) (p+H : ℝ≥0),
      InCorridorBox (E.start.state ω).val B.X B.Xr B.ρW B.ρv
        ((E.supportHistory ω).state t))
    (b : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hinnov : ∀ s ∈ Icc p (p+H), ∀ c,
      |(E.supportHistory ω).driver s c-(E.supportHistory ω).driver p c| < b c)
    (Z d z aMinus aPlus zMinus zPlus : Fin N → ℝ)
    (d0 dT e h rminus rplus : ℝ) (k : ℕ) (winner : Fin N)
    (hZ : 0 ≤ Z) (hz : 0 ≤ z)
    (hpar : 0 ≤ d0 ∧ 0 ≤ dT ∧ 0 < e ∧ 0 ≤ rminus)
    (hout : E.mind.reads.outputs winner=true)
    (hstart : ∀ i, |mindActivity ((E.supportHistory ω).state p) i-z i| ≤ d0)
    (phaseInputs : Set (Fin N → ℝ))
    (hphaseInputs : ∀ hist, ChronologicalHistory hist → ∀ t ∈ Icc (p : ℝ) (p+H : ℝ≥0),
      strictPastInput E.world.world t hist ω ∈ phaseInputs)
    (hcoeff : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ phaseInputs →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs E.mind.drift u q s i-Z i| ≤ d i)
    (hbill : ∀ i, comparisonTargetError E.mind.activity.σ Z d i ≤ dT)
    (hbudget : ∀ i, d0+dT+2*b (.inr (.inl i)) ≤ e)
    (hendpoints : ∀ i,
      aMinus i ≤ normalizedTarget E.mind.activity.σ E.mind.activity.g Z i ∧
      normalizedTarget E.mind.activity.σ E.mind.activity.g Z i ≤ aPlus i ∧
      zMinus i ≤ z i ∧ z i ≤ zPlus i ∧ zPlus i < h-e)
    (hreach : h+e < aMinus winner)
    (hU : max rplus (passageTime E.mind.activity.ν (aMinus winner) (zMinus winner) (h+e)) ≤ H)
    (hrelease : (p : ℝ)+rminus ≤ ((E.supportHistory ω).native (p+H) false).release k ∧
      ((E.supportHistory ω).native (p+H) false).release k ≤ (p : ℝ)+rplus)
    (hread : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val → ∀ i,
      0 ≤ E.mind.reads.guards false s i ↔
        E.mind.reads.outputs i=true ∧ h ≤ mindActivity s.val i)
    (hrivals : ∀ j, j ≠ winner → E.mind.reads.outputs j=true →
      (max rplus (passageTime E.mind.activity.ν (aMinus winner) (zMinus winner) (h+e)) : WithTop ℝ) <
        extendedPassageTime E.mind.activity.ν (aPlus j) (zPlus j) (h-e)) :
    ∃ t ∈ Icc
      ((p : ℝ)+max rminus (passageTime E.mind.activity.ν (aPlus winner) (zPlus winner) (h-e)))
      ((p : ℝ)+max rplus (passageTime E.mind.activity.ν (aMinus winner) (zMinus winner) (h+e))),
      (E.supportHistory ω).event false k=some (t,winner) := by
  let G := E.supportHistory ω
  let a := normalizedTarget E.mind.activity.σ E.mind.activity.g Z
  let U := max rplus (passageTime E.mind.activity.ν (aMinus winner) (zMinus winner) (h+e))
  have hU0 : 0 ≤ U := hpar.2.2.2.trans (by linarith [hrelease.1,hrelease.2] : rminus ≤ rplus) |>.trans (le_max_left _ _)
  have hphase (t : ℝ) (ht : t ∈ Icc (p : ℝ) (p+U)) (i : Fin N) :
      |mindActivity (G.state t) i-referenceActivity E.mind.activity.ν (a i) (z i) (t-p)| ≤ e := by
    have htH : t ≤ (p+H : ℝ≥0) := by exact_mod_cast (show t ≤ (p : ℝ)+(H : ℝ) by linarith [ht.2])
    have ht0 : 0 ≤ t := p.coe_nonneg.trans ht.1
    have hb0 : 0 ≤ b (.inr (.inl i)) := by
      have hh := hinnov p ⟨le_rfl,le_add_of_nonneg_right H.coe_nonneg⟩ (.inr (.inl i))
      simpa only [sub_self,abs_zero] using hh.le
    have htar (s : ℝ) (hs : s ∈ Ioc (p : ℝ) t) : |G.target i s-a i| ≤ dT := by
      have hs0 : 0 ≤ s := p.coe_nonneg.trans hs.1.le
      have hsH : s ≤ Ht := hs.2.trans (htH.trans (by exact_mod_cast hpH))
      have hh := hcoeff _ (B.start_mem ω hstream) _ (hbox s ⟨hs0,hs.2.trans htH⟩)
        (G.input s) (G.pulse s) (G.input_nonneg s)
        (E.input_mem_of_history_bound hgood hs0
          (fun hist hh ↦ hphaseInputs hist hh s ⟨hs.1.le,hs.2.trans htH⟩)) (G.pulse_mem s)
      exact (comparison_target_bound E.mind.activity.σ_pos (G.J s) Z d
        (fun i ↦ E.mind.drift.transform.nonneg _) hZ hh i).trans (hbill i)
    have hn (s : ℝ) (hs : s ∈ Icc (p : ℝ) t) :
        |G.driver s.toNNReal (.inr (.inl i))-G.driver (p : ℝ).toNNReal (.inr (.inl i))| ≤ b (.inr (.inl i)) := by
      rw [Real.toNNReal_coe]
      exact (hinnov s.toNNReal ⟨by exact_mod_cast hs.1.trans (Real.le_coe_toNNReal s),
        Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans htH)⟩ _).le
    have hx := G.phase_activity_error i p.coe_nonneg ht.1 (hz i) (le_max_right _ _)
      hpar.1 hpar.2.1 hb0 (hstart i) htar hn
    change |mindActivity (G.state t) i-referenceActivity E.mind.activity.ν (a i) (z i) (t-p)| ≤
      d0*Real.exp (-E.mind.activity.ν*(t-p))+dT*(1-Real.exp (-E.mind.activity.ν*(t-p)))+
        2*b (.inr (.inl i)) at hx
    have hdt : 0 ≤ t-(p : ℝ) := sub_nonneg.mpr ht.1
    have he1 : Real.exp (-E.mind.activity.ν*(t-p)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr E.mind.activity.ν_pos.le) hdt)
    have he0 := Real.exp_pos (-E.mind.activity.ν*(t-p))
    nlinarith [hbudget i,mul_nonneg hpar.1 (sub_nonneg.mpr he1),mul_nonneg hpar.2.1 he0.le]
  obtain ⟨t,ht,he⟩ := retained_own_native_window ((G.native (p+H) false).search k)
    (fun t i ↦ mindActivity (G.state t) i) E.mind.reads.outputs winner aMinus aPlus zMinus zPlus
    E.mind.activity.ν_pos hpar.2.2.1 hpar.2.2.2 hrelease hout
    (fun i ↦ (hendpoints i).2.2.2.2)
    (fun i ↦ (hendpoints i).2.2.1.trans (hendpoints i).2.2.2.1)
    (fun i ↦ (hendpoints i).1.trans (hendpoints i).2.1) hreach
    (by exact_mod_cast (show (p : ℝ)+U ≤ (p : ℝ)+(H : ℝ) by linarith))
    (by
      intro t ht i
      exact hread _ (B.start_mem ω hstream) (G.realPath t)
        (hbox t ⟨p.coe_nonneg.trans ht.1,by exact_mod_cast (show t ≤ (p : ℝ)+(H : ℝ) by linarith [ht.2])⟩) i)
    (by
      intro t ht i
      have hx := abs_le.mp (hphase t ht i)
      have hl := referenceActivity_mono_parameters E.mind.activity.ν_pos.le (sub_nonneg.mpr ht.1)
        (hendpoints i).1 (hendpoints i).2.2.1
      have hu := referenceActivity_mono_parameters E.mind.activity.ν_pos.le (sub_nonneg.mpr ht.1)
        (hendpoints i).2.1 (hendpoints i).2.2.2.1
      constructor <;> linarith)
    hrivals
  exact ⟨t,ht,native_event_global G (p+H) false k he⟩

end
end MindFormal.StateExperiment
