import MindFormal.Example.A666Repairs.NativePair

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A666Repairs
noncomputable section
open Set MeasureTheory ProbabilityTheory A641Practice A641Practice.Symmetric
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Both independent-source loadings are the conjugate full matrix.
Every signed writer and activity has positive noise; D4 rows stay zero. -/
theorem matrix_transport (noise : ℝ) (e : Fin 6 ≃ Fin 6) (c j : Coord) :
    PageFamily.matrix noise (Relabel.coordinate e c) (Relabel.coordinate e j)=
      PageFamily.matrix noise c j := by
  have he := (Relabel.coordinate (n:=2) (T:=Unit) (Λ:=Unit) e).injective
  rcases c with c | (c | (c | c))
  · change (if Relabel.coordinate e j=Relabel.coordinate e (.inl c) then noise else 0)=_
    simp only [he.eq_iff]
    rfl
  · change (if Relabel.coordinate e j=Relabel.coordinate e (.inr (.inl c)) then noise else 0)=_
    simp only [he.eq_iff]
    rfl
  · change (if Relabel.coordinate e j=Relabel.coordinate e (.inr (.inr (.inl c))) then noise else 0)=_
    simp only [he.eq_iff]
    rfl
  · rfl

theorem reads_scores_transport (noise : ℝ) (first c : Bool)
    (X : PhysicalState 6 2 Unit Unit) (i : Fin 6) :
    (mind noise).reads.scores c
      ⟨semanticState first X.val,Relabel.physical _ _ X.property⟩ i=
      (mind noise).reads.scores c X (encoding first i) := by
  cases c <;> rfl

theorem reads_guards_transport (noise : ℝ) (first c : Bool)
    (X : PhysicalState 6 2 Unit Unit) (i : Fin 6) :
    (mind noise).reads.guards c
      ⟨semanticState first X.val,Relabel.physical _ _ X.property⟩ i=
      (mind noise).reads.guards c X (encoding first i) := by
  have ho : (mind noise).reads.outputs i=(mind noise).reads.outputs (encoding first i) := by
    cases first <;> fin_cases i <;>
      norm_num [encoding,exchange,Equiv.swap_apply_def,mind,A595Carried.Source.withGain,
        withDrive,data,Preparation.data,RationalMind.toInstance]
  cases c
  · change (if _ then _ else _)=(if _ then _ else _)
    rw [ho]
    rfl
  · rfl

variable (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
  (noise : ℝ) (hn : 0 < noise) (changed first : Bool) (H : ℝ≥0)
local notation "E" => experiment B hB noise hn changed H
local notation "P" => nativePreparation B hB noise hn changed first H

theorem native_equation (ω : Ω) (t : ℝ) (ht : 0 ≤ t) (c : Coord) :
    (P).state ω t c=(P).entering.val c+
      (∫ s in (0:ℝ)..t, assembledDrift (P).model.drift
        ((P).input ω s) ((P).mode ω s) ((P).state ω s) c)+(P).driver ω t.toNNReal c+
      (match c with | .inr (.inl i) => (P).push ω t i | _ => 0) := by
  let G := (E).supportHistory ω
  have hd : G.data=(mind noise).drift := rfl
  have he := (E).support_history_equation ω t ht (Relabel.coordinate (encoding first) c)
  have hf (s : ℝ) : assembledDrift (P).model.drift ((P).input ω s) ((P).mode ω s) ((P).state ω s) c=
      assembledDrift G.data (G.input s) (G.pulse s) (G.state s)
        (Relabel.coordinate (encoding first) c) := by
    change assembledDrift (mind noise).drift (G.input s ∘ encoding first)
      (G.pulse s ∘ encoding first) (semanticState first (G.state s)) c=_
    rw [hd]
    cases first
    · exact congrFun (full_equivariance noise (G.state s) (G.input s) (G.pulse s)) c
    · simp only [encoding,ite_true,Function.comp_id,Equiv.coe_refl,semanticState,
        Relabel.state_refl,Relabel.coordinate_refl]
  simp_rw [hf]
  have hi : G.state 0=initial.val := actual_initial B hB noise hn changed H ω
  dsimp only at he
  rw [hi] at he
  rcases c with c | (c | (c | c)) <;> exact he

theorem native_clocks (ω : Ω) (K : ℝ≥0) (c : Bool) :
    ∃ S : PrioritySchedule (P).rank
      (fun t i ↦ (P).model.reads.guards c ((P).path ω t) i)
      (fun t i ↦ (P).model.reads.scores c ((P).path ω t) i) (K:ℝ) ((P).model.pause c),
      ∀ k, (S.search k).event=(P).event ω K c k := by
  let G := (E).supportHistory ω
  have hg : (fun t i ↦ (P).model.reads.guards c ((P).path ω t) i)=
      (fun t i ↦ G.reads.guards c (G.realPath t) (encoding first i)) := by
    funext t i
    exact reads_guards_transport noise first c (G.realPath t) i
  have hs : (fun t i ↦ (P).model.reads.scores c ((P).path ω t) i)=
      (fun t i ↦ G.reads.scores c (G.realPath t) (encoding first i)) := by
    funext t i
    exact reads_scores_transport noise first c (G.realPath t) i
  rw [hg,hs]
  exact ⟨transportSchedule (encoding first) (G.native K c),fun _ ↦ rfl⟩

theorem native_innovations :
    ∀ᵐ ω ∂(P).ground.μ, ∀ t ≤ H, ∀ c,
      (P).driver ω t c=loadedSum (PageFamily.matrix noise c) (P).ground.brownian t ω := by
  let C : ConstantInstanceNoise (E).mind := ⟨PageFamily.matrix noise,amplitude_eq noise⟩
  filter_upwards [(E).ownPath_constant C,physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData]
    with ω hw hg t ht c
  change ((E).supportHistory ω).driver t (Relabel.coordinate (encoding first) c)=_
  rw [(E).own_driver_eq hg,hw t (by simpa [experiment,A595Carried.episodeExperiment,
    A595Carried.EpisodeCalendar.boundary] using ht)]
  change (∑ j, PageFamily.matrix noise (Relabel.coordinate (encoding first) c) j*
      B.brownian j t ω)=
    ∑ j, PageFamily.matrix noise c j*B.brownian (Relabel.coordinate (encoding first) j) t ω
  rw [← (Relabel.coordinate (encoding first)).sum_comp
    (fun j ↦ PageFamily.matrix noise (Relabel.coordinate (encoding first) c) j*B.brownian j t ω)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [matrix_transport]

theorem native_valid : (P).Valid H := by
  refine ⟨?_,native_equation B hB noise hn changed first H,?_,
    native_clocks B hB noise hn changed first H,?_,native_innovations B hB noise hn changed first H⟩
  · intro ω
    change semanticState first (((E).supportHistory ω).state 0)=semanticState first initial.val
    rw [actual_initial B hB noise hn changed H ω]
  · intro ω i
    exact physicalGlobal_reflection_field ((E).supportHistory ω) (encoding first i)
  · intro ω K t ht i
    change ((E).supportHistory ω).pulse t (encoding first i)=_
    rw [physicalGlobal_native_focus_field ((E).supportHistory ω) K t ht]
    unfold nativeFocusPulse
    congr 1
    apply propext
    simp only [nativePreparation,semanticEvent,
      transported_event (encoding first)]
    rfl

end
end MindFormal.A666Repairs
