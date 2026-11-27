import MindFormal.Chapters.Ch13.DescribedAnswers
import MindFormal.Chapters.Ch13.DescribedClock
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.DescribedChoice
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
open MathFin.ItoIntegralL2 (timeMeasure)

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def errorSize (d0 b residual inputBill L : ℝ) (H : ℝ≥0) : ℝ :=
  2*(d0+b+(residual+inputBill))*Real.exp (2*L*H)

def excursionBill (b : ℝ) (G : innovationIndex N n T → ℝ) (_H : ℝ≥0) : ℝ :=
  ∑ i,2*Real.exp (-b^2/(2*(G i)))

/-- Finite continuation on the original experiment. Primitive reference,
coefficient, read, input and geometry controls are checked on each preparation
set. Attained cuts, full enclosures, native answers and their joint price are
derived. The carry condition concerns arbitrary physical states in the
preceding reference tube, rather than an assumed actual prefix. -/
theorem native_sequence (E : StateExperiment Ω N n T Λ J) (M : ℕ)
    (endTime : ℝ≥0) (hend : endTime ≤ E.horizon)
    (H : Fin M → ℝ≥0) (cap : ℕ → ℝ≥0) (hcap0 : cap 0=0)
    (hcap : ∀ k : Fin M, cap k+H k ≤ endTime)
    (hstep : ∀ k : Fin M, cap k+H k ≤ cap (k+1))
    (R : ∀ k, Ω → FrozenReference E.mind.drift (H k))
    (A : Fin M → Set Ω) (hA : ∀ k, MeasurableSet (A k))
    (ε : Fin M → ℝ) (hε : ∀ k, 1-ε k ≤ E.ground.μ.real (A k))
    (d0 b L residual inputBill room : Fin M → ℝ)
    (range : Fin M → ℝ≥0) (hrange : ∀ k, 0 < range k)
    (hd0 : ∀ k, 0 ≤ d0 k) (hb : ∀ k, 0 < b k) (hL : ∀ k, 0 ≤ L k)
    (hresidual : ∀ k, 0 ≤ residual k) (hinputBill : ∀ k, 0 ≤ inputBill k)
    (hinitial : ∀ h : 0 < M, ∀ ω ∈ A ⟨0,h⟩,
      ‖(E.supportHistory ω).state 0-(R ⟨0,h⟩ ω).start.val‖ ≤ d0 ⟨0,h⟩)
    (hcarry : ∀ k : Fin M, ∀ hk : k.val+1 < M, ∀ ω ∈ A ⟨k.val+1,hk⟩,
      ∀ t : HorizonTime (H k),
      (queryCutValue E (k.val+1) ω : ℝ)=(queryCutValue E k ω : ℝ)+t →
      ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R k ω).path t‖ ≤ errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
      ‖x.val-(R ⟨k.val+1,hk⟩ ω).start.val‖ ≤ d0 ⟨k.val+1,hk⟩)
    (m : Fin M → Ω → ℝ → ℝ)
    (hm : ∀ k, ∀ ω ∈ A k, IntervalIntegrable (m k ω) volume 0 (H k : ℝ))
    (hbudget : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      (∫ s in (0 : ℝ)..(t : ℝ),m k ω s) ≤ residual k+inputBill k)
    (hlocal : ∀ k, ∀ ω ∈ A k, ∀ hist, ChronologicalHistory hist →
      ∀ t : HorizonTime (H k), ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R k ω).path t‖ ≤ room k → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) →
      ‖assembledDrift E.mind.drift
        (strictPastInput E.world.world ((queryCutValue E k ω : ℝ)+t) hist ω) q x.val-
        frozenForcing E.mind.drift (H k).coe_nonneg (R k ω).input (R k ω).mode (R k ω).path t‖ ≤
        L k*‖x.val-(R k ω).path t‖+m k ω t)
    (hgeometry : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      room k+‖(R k ω).path t-(R k ω).start.val‖+d0 k < range k)
    (G : Fin M → innovationIndex N n T → ℝ)
    (hV : ∀ k i, 0 < G k i)
    (hloading : ∀ k, ∀ ω ∈ A k,
      ∀ s0 : PhysicalState N n T Λ, ‖s0.val-(R k ω).start.val‖ ≤ d0 k →
      ∀ x : ℝ≥0 → PhysicalState N n T Λ,
      ∀ hist : ℝ≥0 → FiniteActionHistory (Fin N), (∀ s, ChronologicalHistory (hist s)) →
      ∀ q : ℝ≥0 → Fin N → ℝ, (∀ s i, q s i ∈ ({0,1} : Set ℝ)) → ∀ i,
      (∫⁻ s in Ioc 0 E.horizon,
        if (queryCutValue E k ω : WithTop ℝ≥0) < s ∧
          (s : WithTop ℝ≥0) ≤ (queryCutValue E k ω : WithTop ℝ≥0)+H k ∧
          ‖(x s).val-s0.val‖ ≤ range k
        then ∑ j, ‖E.mind.amplitude
          ((x s).val,strictPastInput E.world.world s (hist s) ω,q s) (innovationRow i) j‖ₑ^2
        else 0 ∂timeMeasure) ≤ ENNReal.ofReal (G k i))
    (hroom : ∀ k, errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < room k)
    (LO : Fin M → ℝ) (hLO : ∀ k, 0 ≤ LO k)
    (hread : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k), ∀ x : PhysicalState N n T Λ,
      ‖x.val-(R k ω).path t‖ ≤ room k → ∀ i,
      |E.mind.reads.scores false x i-referenceScore E (R k ω) t i| ≤
        LO k*‖x.val-(R k ω).path t‖)
    (lower upper : Fin M → Ω → ℝ) (hlower : ∀ k ω, 0 ≤ lower k ω)
    (hwindow : ∀ k ω, lower k ω ≤ upper k ω) (hupper : ∀ k ω, upper k ω ≤ H k)
    (hpause : ∀ k : Fin M, ∀ ω, queryPause E k ≤ upper k ω)
    (answers : Fin M → Ω → Set (Fin N)) (qualifier : Fin M → Ω → Fin N)
    (houtput : ∀ k, ∀ ω ∈ A k, E.mind.reads.outputs (qualifier k ω)=true)
    (hbefore : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k),
      queryPause E k ≤ (t : ℝ) → (t : ℝ) < lower k ω →
      ∀ i, E.mind.reads.outputs i=true →
        referenceScore E (R k ω) t i+
          LO k*errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) < E.mind.reads.actionBar)
    (hqual : ∀ k, ∀ ω ∈ A k,
      E.mind.reads.actionBar ≤ referenceScore E (R k ω)
        ⟨upper k ω,(hlower k ω).trans (hwindow k ω),hupper k ω⟩ (qualifier k ω)-
          LO k*errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k))
    (houtside : ∀ k, ∀ ω ∈ A k, ∀ t : HorizonTime (H k), (t : ℝ) ∈ Icc (lower k ω) (upper k ω) →
      ∀ i, i ∉ answers k ω → E.mind.reads.outputs i=true →
      E.mind.reads.actionBar ≤ referenceScore E (R k ω) t i+
        LO k*errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) →
      ∃ w, E.mind.reads.outputs w=true ∧
        referenceScore E (R k ω) t i+LO k*errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) <
          referenceScore E (R k ω) t w-LO k*errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k)) :
    ∃ good : Set Ω, MeasurableSet good ∧
      1-min 1 (∑ k,min 1 (ε k+excursionBill (b k) (G k) (H k))) ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k : Fin M,
        ω ∈ A k ∧
        (∀ t : HorizonTime (H k),
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ ≤
            errorSize (d0 k) (b k) (residual k) (inputBill k) (L k) (H k) ∧
          ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R k ω).path t‖ < room k) ∧
        ∃ t ∈ Icc ((queryCutValue E k ω : ℝ)+lower k ω) ((queryCutValue E k ω : ℝ)+upper k ω),
          ∃ w ∈ answers k ω, E.supportRecord endTime false k ω=(t,Sum.inl w) := by
  classical
  have := E.ground.probability
  let enter := fun k : Fin M ↦ {ω | ω ∈ A k ∧
    queryCut E k ω=(queryCutValue E k ω : WithTop ℝ≥0) ∧
    queryCutValue E k ω ≤ cap k ∧
    ‖(E.supportHistory ω).state (queryCutValue E k ω)-(R k ω).start.val‖ ≤ d0 k}
  have phases (k : Fin M) := phase_event E (queryCut_stopping E k)
    (queryCutValue E k) (H k) (range k) (hrange k) (enter k)
    (fun _ h ↦ h.2.1) (fun ω h ↦ ((add_le_add h.2.2.1 le_rfl).trans (hcap k)).trans hend)
    (R k) (d0 k) (b k) (L k) (residual k) (inputBill k) (room k)
    (hd0 k) (hb k) (hL k) (hresidual k) (hinputBill k) (fun _ h ↦ h.2.2.2)
    (m k) (fun ω h ↦ hm k ω h.1) (fun ω h ↦ hbudget k ω h.1)
    (fun ω h ↦ hlocal k ω h.1) (fun ω h ↦ hgeometry k ω h.1) (G k) (hV k)
    (fun ω h ↦ hloading k ω h.1) (hroom k)
  choose phaseGood phaseMeas phaseProb phasePath using phases
  let joint := fun k ↦ A k ∩ phaseGood k
  have jointMeas (k) : MeasurableSet (joint k) := (hA k).inter (phaseMeas k)
  have phaseFail (k) : E.ground.μ.real (phaseGood k)ᶜ ≤ excursionBill (b k) (G k) (H k) := by
    have hh := probReal_add_probReal_compl (μ := E.ground.μ) (phaseMeas k)
    have hp := phaseProb k
    have hmin := min_le_right (1 : ℝ) (excursionBill (b k) (G k) (H k))
    change 1-min 1 (excursionBill (b k) (G k) (H k)) ≤ _ at hp
    linarith
  have jointFail (k) : E.ground.μ.real (joint k)ᶜ ≤ min 1 (ε k+excursionBill (b k) (G k) (H k)) := by
    apply le_min
    · exact measureReal_le_one
    · have ha := probReal_add_probReal_compl (μ := E.ground.μ) (hA k)
      have hf : E.ground.μ.real (A k)ᶜ ≤ ε k := by linarith [hε k]
      change E.ground.μ.real (A k ∩ phaseGood k)ᶜ ≤ _
      rw [compl_inter]
      exact (measureReal_union_le _ _).trans (add_le_add hf (phaseFail k))
  obtain ⟨good,hgm,_,hg,hprob⟩ := finite_certificate_event E.ground.μ univ MeasurableSet.univ
    (ε := 0) (by simp) (fun k ↦ (joint k)ᶜ)
    (fun k ↦ min 1 (ε k+excursionBill (b k) (G k) (H k))) jointFail
    (Q := fun _ ↦ True) (by simp)
  refine ⟨good,hgm,by simpa only [zero_add] using hprob,?_⟩
  intro ω hω
  have hjoint (k : Fin M) : ω ∈ joint k := by
    exact Classical.not_not.mp ((hg ω hω).2 k)
  have hfinish : ∀ k : ℕ, ∀ hk : k < M,
      queryCut E k ω=(queryCutValue E k ω : WithTop ℝ≥0) ∧
      queryCutValue E k ω ≤ cap k ∧
      (∀ t : HorizonTime (H ⟨k,hk⟩),
        ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R ⟨k,hk⟩ ω).path t‖ ≤
          errorSize (d0 ⟨k,hk⟩) (b ⟨k,hk⟩) (residual ⟨k,hk⟩) (inputBill ⟨k,hk⟩) (L ⟨k,hk⟩) (H ⟨k,hk⟩) ∧
        ‖(E.supportHistory ω).state ((queryCutValue E k ω : ℝ)+t)-(R ⟨k,hk⟩ ω).path t‖ < room ⟨k,hk⟩) ∧
      ∃ t ∈ Icc ((queryCutValue E k ω : ℝ)+lower ⟨k,hk⟩ ω) ((queryCutValue E k ω : ℝ)+upper ⟨k,hk⟩ ω),
        ∃ w ∈ answers ⟨k,hk⟩ ω, E.supportRecord endTime false k ω=(t,Sum.inl w) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let j : Fin M := ⟨k,hk⟩
      have hAj : ω ∈ A j := (hjoint j).1
      have henter : ω ∈ enter j ∧
          ((E.supportHistory ω).native endTime false).release k=
            (queryCutValue E k ω : ℝ)+queryPause E k := by
        cases k with
        | zero =>
          refine ⟨⟨hAj,?_,?_,?_⟩,?_⟩
          · simp [j,queryCut,queryCutValue]
          · simp [j,queryCutValue,hcap0]
          · simpa only [j,Fin.val_mk,queryCutValue,ite_true,NNReal.coe_zero] using hinitial hk ω hAj
          · simpa only [queryCutValue,queryPause,ite_true,NNReal.coe_zero,zero_add] using
              ((E.supportHistory ω).native endTime false).initial_release
        | succ l =>
          obtain ⟨_,hpc,hpath,t,ht,w,_,he⟩ := ih l (by omega) (by omega)
          obtain ⟨ht0,hv,hcut,hrel⟩ := queryCut_next E endTime l he
          have hreal : (queryCutValue E (l+1) ω : ℝ)=t := by rw [hv,Real.coe_toNNReal _ ht0]
          have hpc' : queryCutValue E (l+1) ω ≤ cap (l+1) := by
            have hh : t ≤ (cap l : ℝ)+H ⟨l,by omega⟩ := by
              have hp' : (queryCutValue E l ω : ℝ) ≤ cap l := by exact_mod_cast hpc
              linarith [ht.2,hupper ⟨l,by omega⟩ ω]
            have hc' : (cap l : ℝ)+H ⟨l,by omega⟩ ≤ cap (l+1) := by exact_mod_cast hstep ⟨l,by omega⟩
            exact_mod_cast (show (queryCutValue E (l+1) ω : ℝ) ≤ cap (l+1) by linarith)
          have hu : t-(queryCutValue E l ω : ℝ) ∈ Icc (0 : ℝ) (H ⟨l,by omega⟩ : ℝ) := by
            constructor <;> linarith [ht.1,ht.2,hlower ⟨l,by omega⟩ ω,hupper ⟨l,by omega⟩ ω]
          let u : HorizonTime (H ⟨l,by omega⟩) := ⟨t-(queryCutValue E l ω : ℝ),hu⟩
          have htu : (queryCutValue E l ω : ℝ)+(u : ℝ)=t := by dsimp only [u]; ring
          have hstart := hcarry ⟨l,by omega⟩ hk ω hAj u
            (by rw [hreal,← htu]) ((E.supportHistory ω).realPath t)
            (by
              change ‖(E.supportHistory ω).state t-(R ⟨l,by omega⟩ ω).path u‖ ≤ _
              simpa only [htu] using (hpath u).1)
          refine ⟨⟨hAj,hcut.trans (congrArg (fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) hv.symm),hpc',?_⟩,?_⟩
          · change ‖(E.supportHistory ω).state (queryCutValue E (l+1) ω : ℝ)-(R ⟨l+1,hk⟩ ω).start.val‖ ≤ _
            rw [hreal]
            exact hstart
          · rw [hrel,hreal]
      have hpath := (phasePath j ω (hjoint j).2).2 henter.1
      have herr := phase_score_error E (R j ω) (queryCutValue E j ω) ω (hLO j) hpath
        (hread j ω hAj)
      have hpH : queryCutValue E j ω+H j ≤ endTime :=
        (add_le_add henter.1.2.2.1 le_rfl).trans (hcap j)
      have hpa : 0 ≤ queryPause E j := by
        unfold queryPause
        split_ifs
        · exact le_rfl
        · exact (E.own.data.toPhysicalNoiseData.pause_pos false).le
      obtain ⟨t,ht,w,hw,he⟩ := reference_answers E endTime (H j) (queryCutValue E j ω) j ω
        (R j ω) _ (lower j ω) (upper j ω) (queryPause E j)
        (hlower j ω) (hwindow j ω) (hupper j ω) hpa (hpause j ω) hpH henter.2
        (answers j ω) (qualifier j ω) (houtput j ω hAj) herr (hbefore j ω hAj) (hqual j ω hAj) (houtside j ω hAj)
      exact ⟨henter.1.2.1,henter.1.2.2.1,hpath,t,ht,w,hw,he⟩
  intro k
  exact ⟨(hjoint k).1,(hfinish k k.isLt).2.2⟩

end
end MindFormal.DescribedChoice
