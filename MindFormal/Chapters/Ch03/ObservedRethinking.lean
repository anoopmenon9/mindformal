import MindFormal.Chapters.Ch03.RetainedAnswerRun
import MindFormal.Chapters.Ch03.ConditionalMeans
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]
/-- FR1--FR12 on the original experiment. Initial category identification,
conditional row prices, range closure, final acts, change gap and the
uncensored mean bound are derived in sequence. Complete-pool references,
retained starts and native remaining-release bounds are the entry's
application conditions; no group identification or race certificate is
supplied. The time read agrees with actual elapsed time on completed
answers. FR11 requires their almost sure completion. -/
theorem StateExperiment.rethinking_on_own_noise
    (E : StateExperiment Ω N n T Λ J) {Ht : ℝ≥0} (B : OwnBox E Ht)
    (P : Set Ω) (ratingSlot : ℕ) (delay : ℝ≥0) (past : CoordinateIndex (Fin N) n T Λ → ℝ)
    (hprep : ∀ ω ∈ P, E.own.data.toPhysicalNoiseData.Good ω ∧ ω ∈ B.stream ∧
      E.nativePromptValue ratingSlot delay ω ≤ Ht ∧ ∀ s ≤ E.nativePromptValue ratingSlot delay ω, ∀ c, |(E.supportHistory ω).driver s c| ≤ past c)
    (hpast : ∀ c, past c ≤ B.allowance c)
    (A : Fin N) (rivals : Finset (Fin N)) (hne : rivals.Nonempty)
    (Z d : Ω → Fin N → ℝ) (d0 dT e : Ω → ℝ) (h : ℝ)
    (hZ : ∀ ω ∈ P, ∀ i, 0 ≤ Z ω i)
    (hout : E.mind.reads.outputs A=true)
    (hparam : ∀ ω ∈ P, 0 ≤ d0 ω ∧ 0 ≤ dT ω ∧ 0 < e ω ∧ e ω < h ∧
      h+e ω < normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A)
    (htime : ∀ ω ∈ P, passageTime E.mind.activity.ν
      (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A) 0 (h+e ω) ≤ E.nativePromptValue ratingSlot delay ω)
    (hstart : ∀ ω ∈ P, ∀ s0 ∈ B.starts, ∀ i, |mindActivity s0.val i| ≤ d0 ω)
    (phaseInputs : Ω → Set (Fin N → ℝ))
    (hphaseInputs : ∀ ω ∈ P, ∀ hist, ChronologicalHistory hist →
      ∀ t ∈ Icc (0 : ℝ) (E.nativePromptValue ratingSlot delay ω), strictPastInput E.world.world t hist ω ∈ phaseInputs ω)
    (hcoeff : ∀ ω ∈ P, ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ phaseInputs ω →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs E.mind.drift u q s i-Z ω i| ≤ d ω i)
    (htargetBill : ∀ ω ∈ P, ∀ i,
      comparisonTargetError E.mind.activity.σ (Z ω) (d ω) i ≤ dT ω)
    (hbudget : ∀ ω ∈ P, ∀ i, d0 ω+dT ω+2*past (.inr (.inl i)) ≤ e ω)
    (hread : ∀ s0 ∈ B.starts, ∀ s : PhysicalState N n T Λ,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s.val → ∀ i,
      0 ≤ E.mind.reads.guards false s i ↔
        E.mind.reads.outputs i=true ∧ h ≤ mindActivity s.val i)
    (hother : ∀ ω ∈ P, ∀ t ∈ Icc (0 : ℝ) (passageTime E.mind.activity.ν
      (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A) 0 (h+e ω)),
      ∀ j, j ≠ A → E.mind.reads.outputs j=true →
      referenceActivity E.mind.activity.ν
        (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) j) 0 t+e ω < h)
    (family : Ω → Bool) (label : Bool → Fin N) 
    (F : ℝ → ℝ) (hF : Monotone F) (lo hi : Bool → ℝ)
    (hcategory : ∀ ω ∈ P,
      let a := normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω) A
      let b := rivals.sup' hne (normalizedTarget E.mind.activity.σ E.mind.activity.g (Z ω))
      lo (family ω) ≤ h*(1-b/a)-e ω*(1+b/a) ∧
        h*(1-b/a)+e ω*(1+b/a) ≤ hi (family ω))
    (hpreserve : ∀ ω ∈ P, ∀ t,
      (E.supportHistory ω).event false 0=some (t,A) →
      F (mindActivity ((E.supportHistory ω).state t) A-
        rivals.sup' hne (fun j ↦ mindActivity ((E.supportHistory ω).state t) j)) ∈
          Icc (F (lo (family ω))) (F (hi (family ω))) →
      ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label (family ω)))
    {K : Type*} [Fintype K] (Φ : MindState (Fin N) n T Λ → K → ℝ)
    (hΦ : Continuous Φ) (R : ℝ≥0) (futureH : Bool → ℝ≥0)
    (hfutureH : ∀ g, 0 < futureH g) (hHt : Ht ≤ E.horizon)
    (hPm : MeasurableSet P) (εpre : ℝ) (hεpre : 0 ≤ εpre)
    (hpreFailure : E.ground.μ.real Pᶜ ≤ εpre)
    (hgroup : ∀ g, MeasurableSet (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})))
    (hgroupPos : ∀ g, 0 < E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})))
    (hknown : ∀ g, MeasurableSet[(E.isStoppingTime_nativePrompt ratingSlot delay).measurableSpace]
      (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}) ∩ P))
    (hlabel : Function.Injective label)
    (future Gload : Bool → CoordinateIndex (Fin N) n T Λ → ℝ)
    (hfuture : ∀ g c, 0 < future g c)
    (hfinish : ∀ ω ∈ P, ∀ g, (E.nativePromptValue ratingSlot delay ω)+futureH g ≤ Ht)
    (hallow : ∀ g c, past c+future g c < B.allowance c)
    (hinside : ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s → ‖Φ s‖ < R)
    (hcap : ∀ g, ∀ ω ∈ ({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}) ∩ P, ∀ hist, ChronologicalHistory hist →
      ∀ s ∈ Ioc (0 : ℝ≥0) E.horizon,
      E.nativePrompt ratingSlot delay ω < s →
      (s : WithTop ℝ≥0) ≤ E.nativePrompt ratingSlot delay ω+futureH g →
      ∀ x : PhysicalState N n T Λ, ‖Φ x.val‖ ≤ R → ∀ q : Fin N → ℝ,
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ c,
      ∑ j, (E.mind.amplitude (x.val,strictPastInput E.world.world s hist ω,q) c j)^2 ≤ (Gload g c)^2)
    (alternative : Fin N) (hneAlt : alternative ≠ A)
    (fZ fd fz : Ω → Fin N → ℝ) (fD0 fDT : Ω → ℝ)
    (aMinus aPlus zMinus zPlus : Bool → Fin N → ℝ)
    (fe rminus rplus : Bool → ℝ)
    (hfZ : ∀ ω ∈ P, 0 ≤ fZ ω) (hfz : ∀ ω ∈ P, 0 ≤ fz ω)
    (hfpar : ∀ g, 0 < fe g ∧ 0 ≤ rminus g)
    (hfD : ∀ ω ∈ P, 0 ≤ fD0 ω ∧ 0 ≤ fDT ω)
    (hfout : ∀ g : Bool, E.mind.reads.outputs ((if g then A else alternative))=true)
    (hfstart : ∀ ω ∈ P, ∀ i,
      |mindActivity ((E.supportHistory ω).state ((E.nativePromptValue ratingSlot delay ω))) i-fz ω i| ≤ fD0 ω)
    (fInputs : Ω → Set (Fin N → ℝ))
    (hfInputs : ∀ ω ∈ P, ∀ hist, ChronologicalHistory hist →
      ∀ t ∈ Icc ((E.nativePromptValue ratingSlot delay ω) : ℝ) ((E.nativePromptValue ratingSlot delay ω)+futureH (family ω) : ℝ≥0),
      strictPastInput E.world.world t hist ω ∈ fInputs ω)
    (hfcoeff : ∀ ω ∈ P, ∀ s0 ∈ B.starts, ∀ s,
      InCorridorBox s0.val B.X B.Xr B.ρW B.ρv s →
      ∀ u q : Fin N → ℝ, 0 ≤ u → u ∈ fInputs ω →
      (∀ i, q i ∈ ({0,1} : Set ℝ)) → ∀ i,
      |assembledInputs E.mind.drift u q s i-fZ ω i| ≤ fd ω i)
    (hfbill : ∀ ω ∈ P, ∀ i,
      comparisonTargetError E.mind.activity.σ (fZ ω) (fd ω) i ≤ fDT ω)
    (hfbudget : ∀ ω ∈ P, ∀ i,
      fD0 ω+fDT ω+2*future (family ω) (.inr (.inl i)) ≤ fe (family ω))
    (hfendpoints : ∀ ω ∈ P, ∀ i,
      aMinus (family ω) i ≤ normalizedTarget E.mind.activity.σ E.mind.activity.g (fZ ω) i ∧
      normalizedTarget E.mind.activity.σ E.mind.activity.g (fZ ω) i ≤ aPlus (family ω) i ∧
      zMinus (family ω) i ≤ fz ω i ∧ fz ω i ≤ zPlus (family ω) i ∧
      zPlus (family ω) i < h-fe (family ω))
    (hfreach : ∀ g, h+fe g < aMinus g ((if g then A else alternative)))
    (hfU : ∀ g, (max (rplus g) (passageTime E.mind.activity.ν (aMinus g (if g then A else alternative)) (zMinus g (if g then A else alternative)) (h+fe g))) ≤ futureH g)
    (hfrelease : ∀ ω ∈ P, ∀ g,
      ((E.nativePromptValue ratingSlot delay ω) : ℝ)+rminus g ≤
        ((E.supportHistory ω).native ((E.nativePromptValue ratingSlot delay ω)+futureH g) false).release (ratingSlot+1) ∧
      ((E.supportHistory ω).native ((E.nativePromptValue ratingSlot delay ω)+futureH g) false).release (ratingSlot+1) ≤
        ((E.nativePromptValue ratingSlot delay ω) : ℝ)+rplus g)
    (hfrivals : ∀ g j, j ≠ (if g then A else alternative) → E.mind.reads.outputs j=true →
      ((max (rplus g) (passageTime E.mind.activity.ν (aMinus g (if g then A else alternative)) (zMinus g (if g then A else alternative)) (h+fe g))) : WithTop ℝ) < extendedPassageTime E.mind.activity.ν
        (aPlus g j) (zPlus g j) (h-fe g))
    (hgap : 0 < (max (rminus false) (passageTime E.mind.activity.ν (aPlus false (if false then A else alternative)) (zPlus false (if false then A else alternative)) (h-fe false)))-(max (rplus true) (passageTime E.mind.activity.ν (aMinus true (if true then A else alternative)) (zMinus true (if true then A else alternative)) (h+fe true))))
    (hcompletion : ∀ g, ∀ᵐ ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})),
      ∃ t i, (E.supportHistory ω).event false (ratingSlot+1)=some (t,i) ∧ ((E.nativePromptValue ratingSlot delay ω) : ℝ) ≤ t)
    (hmeanL : Integrable ((fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))))
    (hmeanH : MemLp ((fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) 2 (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))))
    (M : ℝ) (hM : 0 ≤ M)
    (hsecond : (∫ ω, ((fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω)^2 ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))) ≤ M^2)
    (htail : M*Real.sqrt ((min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))+(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true))))) <
      (1-((min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))+(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true))))))*((max (rminus false) (passageTime E.mind.activity.ν (aPlus false (if false then A else alternative)) (zPlus false (if false then A else alternative)) (h-fe false)))-(max (rplus true) (passageTime E.mind.activity.ν (aMinus true (if true then A else alternative)) (zMinus true (if true then A else alternative)) (h+fe true))))) :
    (∀ ω ∈ P, ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label (family ω))) ∧
    (∃ good : Bool → Set Ω, (∀ g, MeasurableSet (good g) ∧ good g ⊆ ({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}) ∩ P ∧
      (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}))).real (good g)ᶜ ≤ (min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future g c) (Gload g c) (futureH g)))) ∧
      ∀ ω ∈ good g, ∃ t ∈ Icc (((E.nativePromptValue ratingSlot delay ω) : ℝ)+(max (rminus g) (passageTime E.mind.activity.ν (aPlus g (if g then A else alternative)) (zPlus g (if g then A else alternative)) (h-fe g)))) (((E.nativePromptValue ratingSlot delay ω) : ℝ)+(max (rplus g) (passageTime E.mind.activity.ν (aMinus g (if g then A else alternative)) (zMinus g (if g then A else alternative)) (h+fe g)))),
        (E.supportHistory ω).event false (ratingSlot+1)=some (t,(if g then A else alternative))) ∧
      1-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true)))) ≤
        (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j}-
          (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j} ∧
      (1-((min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))+(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true))))))*((max (rminus false) (passageTime E.mind.activity.ν (aPlus false (if false then A else alternative)) (zPlus false (if false then A else alternative)) (h-fe false)))-(max (rplus true) (passageTime E.mind.activity.ν (aMinus true (if true then A else alternative)) (zMinus true (if true then A else alternative)) (h+fe true))))-M*Real.sqrt ((min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))+(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true))))) ≤
        (∫ ω, (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))-
          (∫ ω, (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))) ∧
      (∫ ω, (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))) <
        (∫ ω, (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))) ∧
      0 < 1-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true)))) ∧
      (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j} <
        (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j}) := by
  have := E.ground.probability
  have hid := E.initial_rating_on_preparation B P (E.nativePromptValue ratingSlot delay) past
    hprep hpast A rivals hne Z d d0 dT e h hZ hout hparam htime hstart phaseInputs hphaseInputs hcoeff htargetBill
    hbudget hread hother family label ratingSlot F hF lo hi hcategory hpreserve
  have hident (ω) (hω : ω ∈ P) := (hid ω hω).choose_spec.2.2.2.2
  refine ⟨hident,?_⟩
  have hgFamily (g : Bool) (ω : Ω) (hω : ω ∈ ({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}) ∩ P) : family ω=g := by
    apply hlabel
    exact Option.some.inj ((hident ω hω.2).symm.trans hω.1)
  have hgood (g : Bool) : ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ ({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}) ∩ P ∧
      (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}))).real goodᶜ ≤ (min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future g c) (Gload g c) (futureH g)))) ∧
      ∀ ω ∈ good, ∃ t ∈ Icc (((E.nativePromptValue ratingSlot delay ω) : ℝ)+(max (rminus g) (passageTime E.mind.activity.ν (aPlus g (if g then A else alternative)) (zPlus g (if g then A else alternative)) (h-fe g)))) (((E.nativePromptValue ratingSlot delay ω) : ℝ)+(max (rplus g) (passageTime E.mind.activity.ν (aMinus g (if g then A else alternative)) (zMinus g (if g then A else alternative)) (h+fe g)))),
        (E.supportHistory ω).event false (ratingSlot+1)=some (t,(if g then A else alternative)) := by
    obtain ⟨good,hgm,hsub,hbudget',hpath⟩ := E.prompt_future_event B hΦ R
      (E.isStoppingTime_nativePrompt ratingSlot delay) (E.nativePromptValue ratingSlot delay)
      (futureH g) (hfutureH g) (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)})) P (hgroup g) hPm (hknown g) (hgroupPos g)
      hεpre hpreFailure hHt past (future g) (Gload g) (hfuture g)
      (by
        intro ω hω
        have hp := hprep ω hω.2
        exact ⟨hp.1,hp.2.1,hfinish ω hω.2 g,
          E.nativePrompt_eq_value_of_label ratingSlot delay hω.1,hp.2.2.2⟩)
      (hallow g) hinside (hcap g)
    refine ⟨good,hgm,hsub,hbudget',?_⟩
    intro ω hω
    have hpr := hprep ω (hsub hω).2
    have hfam := hgFamily g ω (hsub hω)
    have hp := hpath ω hω
    apply E.retained_answer_from_increments B hpr.1 hpr.2.1 ((E.nativePromptValue ratingSlot delay ω)) (futureH g)
      (hfinish ω (hsub hω).2 g) hp.2.1 (future g) hp.2.2
      (fZ ω) (fd ω) (fz ω) (aMinus g) (aPlus g) (zMinus g) (zPlus g)
      (fD0 ω) (fDT ω) (fe g) h (rminus g) (rplus g) (ratingSlot+1) ((if g then A else alternative))
      (hfZ ω (hsub hω).2) (hfz ω (hsub hω).2)
      ⟨(hfD ω (hsub hω).2).1,(hfD ω (hsub hω).2).2,(hfpar g).1,(hfpar g).2⟩
      (hfout g) (hfstart ω (hsub hω).2) (fInputs ω)
      (by simpa only [hfam] using hfInputs ω (hsub hω).2) (hfcoeff ω (hsub hω).2) (hfbill ω (hsub hω).2)
      (by simpa only [hfam] using hfbudget ω (hsub hω).2)
      (by simpa only [hfam] using hfendpoints ω (hsub hω).2)
      (hfreach g) (hfU g) (hfrelease ω (hsub hω).2 g) hread (hfrivals g)
  choose good hgm hsub hbudget' hanswer using hgood
  have hprob (g : Bool) : IsProbabilityMeasure (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}))) := by
    apply cond_isProbabilityMeasure
    intro he
    have hz : E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}))=0 := by change (E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}))).toReal=0; rw [he]; rfl
    linarith [hgroupPos g]
  have := hprob false
  have := hprob true
  have htime (g : Bool) (ω : Ω) (hω : ω ∈ good g) : (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ω ∈ Icc ((max (rminus g) (passageTime E.mind.activity.ν (aPlus g (if g then A else alternative)) (zPlus g (if g then A else alternative)) (h-fe g)))) ((max (rplus g) (passageTime E.mind.activity.ν (aMinus g (if g then A else alternative)) (zMinus g (if g then A else alternative)) (h+fe g)))) := by
    obtain ⟨t,ht,he⟩ := hanswer g ω hω
    have hL0 : 0 ≤ (max (rminus g) (passageTime E.mind.activity.ν (aPlus g (if g then A else alternative)) (zPlus g (if g then A else alternative)) (h-fe g))) := (hfpar g).2.trans (le_max_left _ _)
    change (((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ∈ _
    rw [he]
    simp only [Option.elim_some]
    constructor <;> linarith [ht.1,ht.2]
  have hchange : 1-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true)))) ≤
      (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j}-
        (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))).real {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j} := by
    apply conditional_change_gap _ _ (good false) (good true) {ω | ∃ j, j ≠ A ∧ ((E.supportHistory ω).event false (ratingSlot+1)).map Prod.snd=some j} (hgm false)
      (hbudget' false) (hbudget' true)
    · intro ω hω
      obtain ⟨t,ht,he⟩ := hanswer false ω hω
      exact ⟨alternative,hneAlt,by simp only [he,Option.map_some,Bool.false_eq_true,ite_false]⟩
    · intro ω hω
      rintro ⟨j,hj,he⟩
      obtain ⟨t,ht,ha⟩ := hanswer true ω hω
      have heq : some j=some A := by simpa only [ha,Option.map_some,ite_true] using he.symm
      exact hj (Option.some.inj heq)
  have heTime (g : Bool) : (fun ω ↦ max 0 (((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) =ᵐ[cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label g)}))] (fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) := by
    filter_upwards [hcompletion g] with ω hω
    obtain ⟨t,i,he,hpt⟩ := hω
    simp only [he,Option.elim_some]
    exact max_eq_right (sub_nonneg.mpr hpt)
  have hml : Integrable (fun ω ↦ max 0 (((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)}))) := hmeanL.congr (heTime false).symm
  have hmh : MemLp (fun ω ↦ max 0 (((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) 2 (cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))) := hmeanH.ae_eq (heTime true).symm
  have hsec : (∫ ω, ((fun ω ↦ max 0 (((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) ω)^2 ∂cond E.ground.μ (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)}))) ≤ M^2 := by
    rw [integral_congr_ae ((heTime true).mono fun ω hω ↦ congrArg (fun r : ℝ ↦ r^2) hω)]
    exact hsecond
  have hmean := conditional_pair_mean_bound _ _ (good false) (good true) (hgm false) (hgm true)
    (fun ω ↦ max 0 (((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) (fun ω ↦ max 0 (((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ))) (fun ω ↦ le_max_left _ _) (fun ω ↦ le_max_left _ _) hml hmh
    (hbudget' false) (hbudget' true) hgap.le hM hsec
    (by
      intro ωL hL ωH hH
      have hl := htime false ωL hL
      have hh := htime true ωH hH
      have hL0 : 0 ≤ (max (rminus false) (passageTime E.mind.activity.ν (aPlus false (if false then A else alternative)) (zPlus false (if false then A else alternative)) (h-fe false))) := (hfpar false).2.trans (le_max_left _ _)
      have hH0 : 0 ≤ (max (rminus true) (passageTime E.mind.activity.ν (aPlus true (if true then A else alternative)) (zPlus true (if true then A else alternative)) (h-fe true))) := (hfpar true).2.trans (le_max_left _ _)
      change (max (rminus false) (passageTime E.mind.activity.ν (aPlus false (if false then A else alternative)) (zPlus false (if false then A else alternative)) (h-fe false)))-(max (rplus true) (passageTime E.mind.activity.ν (aMinus true (if true then A else alternative)) (zMinus true (if true then A else alternative)) (h+fe true))) ≤ max 0 ((fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ωL)-max 0 ((fun ω ↦ ((E.supportHistory ω).event false (ratingSlot+1)).elim 0 Prod.fst-((E.nativePromptValue ratingSlot delay ω) : ℝ)) ωH)
      rw [max_eq_right (hL0.trans hl.1),max_eq_right (hH0.trans hh.1)]
      linarith [hl.1,hh.2])
  rw [integral_congr_ae (heTime false),integral_congr_ae (heTime true)] at hmean
  have hpositive : 0 < 1-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))-(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true)))) := by
    have hnonneg := mul_nonneg hM (Real.sqrt_nonneg ((min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label false)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future false c) (Gload false c) (futureH false))))+(min 1 (min 1 (εpre/E.ground.μ.real (({ω | ((E.supportHistory ω).event false ratingSlot).map Prod.snd=some (label true)})))+min 1 (∑ c, StateExperiment.conditionalRowPrice (future true c) (Gload true c) (futureH true))))))
    have hp := (mul_pos_iff_of_pos_right hgap).mp (lt_of_le_of_lt hnonneg htail)
    linarith only [hp]
  exact ⟨good,fun g ↦ ⟨hgm g,hsub g,hbudget' g,hanswer g⟩,hchange,hmean,
    by linarith, hpositive, by linarith⟩

end
end MindFormal
