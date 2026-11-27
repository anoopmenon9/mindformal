import MindFormal.Chapters.Ch17.A640Standards.HistoryDirections
import MindFormal.Example.A654StandardsWhole.HistoryVerdicts

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld GivenCompleteHistory
open scoped NNReal

namespace History
variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

def PairSettings (j k : Fin 5) : Prop :=
  {data (rateChoice j) (residueChoice j) (startChoice j) with
    rate := fun _ ↦ rateChoice k} = data (rateChoice k) (residueChoice k) (startChoice k) ∧
  (trial G hG j).start = (trial G hG k).start ∧
  (trial G hG j).world.world = (trial G hG k).world.world

def Live (j : Fin 5) : Prop :=
  let I := mind (rate_positive j) (residueChoice j) (startChoice j)
  I.gain (fun _ _ ↦ 0) < I.gain (fun _ _ ↦ 1) ∧ I.η 0 < I.η 1 ∧
  I.drive 0 0 0 < I.drive 0 1 0 ∧
  (∀ z i, 0 < I.amplitude z (.inr (.inl i)) ()) ∧
  (∀ z i j, 0 < I.amplitude z (.inl (i,j)) ()) ∧
  ∀ z i b, 0 < I.amplitude z (.inr (.inr (.inl (i,b,())))) ()

/-- Primitive preparation and one internally constructed joint event.
All comparisons use the same fixed awareness convention, bar 1/2 and unit 1.
Rate pairs differ in D4's rate alone; read-time pairs use one ongoing path. -/
def NativeEpisodeWitnesses : Prop :=
  rateChoice 0 < rateChoice 1 ∧ rateChoice 2 < rateChoice 3 ∧
  PairSettings G hG 0 1 ∧ PairSettings G hG 2 3 ∧
  (∀ j, (data (rateChoice j) (residueChoice j) (startChoice j)).Admissible ∧ Live j) ∧
  ∃ good : Set Ω, MeasurableSet good ∧ 19 / 20 ≤ G.μ.real good ∧
    ∀ ω ∈ good,
      (∀ j, TrialEnclosed G hG j ω ∧
        (∀ t ∈ Icc (0 : ℝ) 3, ∀ c,
          (history G hG j ω).state t c = (history G hG j ω).state 0 c +
            (∫ s in (0 : ℝ)..t, assembledDrift (history G hG j ω).data
              ((history G hG j ω).input s) ((history G hG j ω).pulse s)
              ((history G hG j ω).state s) c) +
            (history G hG j ω).driver t.toNNReal c +
            (match c with | .inr (.inl i) => (history G hG j ω).realPush t i | _ => 0)) ∧
        ∀ t ∈ Icc (0 : ℝ) 3, trace G hG j ω t =
          expConv (rateChoice j) 10 (read G hG j ω) t) ∧
      (1 / 2 < read G hG 0 ω 3 ∧ read G hG 1 ω 3 < 1 / 2 ∧
        read G hG 2 ω 3 < 1 / 2 ∧ 1 / 2 < read G hG 3 ω 3 ∧
        read G hG 0 ω 0 < 1 / 2 ∧ 1 / 2 < read G hG 4 ω 0 ∧ read G hG 4 ω 3 < 1 / 2) ∧
      read G hG 1 ω 3 < read G hG 0 ω 3 ∧
      read G hG 2 ω 3 < read G hG 3 ω 3 ∧
      read G hG 0 ω 0 < read G hG 0 ω 3 ∧
      read G hG 4 ω 3 < read G hG 4 ω 0

theorem native_episode_witnesses : NativeEpisodeWitnesses G hG := by
  refine ⟨by norm_num [rateChoice],by norm_num [rateChoice],⟨rfl,rfl,rfl⟩,
    ⟨rfl,rfl,rfl⟩,fun j ↦ ⟨admissible (rate_positive j),
      mechanisms (rate_positive j) (residueChoice j) (startChoice j)⟩,?_⟩
  obtain ⟨good,hm,hp,hg⟩ := trials_event G hG
  refine ⟨good,hm,hp,fun ω hω ↦ ?_⟩
  have hv := read_verdicts G hG (hg ω hω)
  refine ⟨fun j ↦ ⟨hg ω hω j,?_,?_⟩,hv,?_,?_,?_,?_⟩
  · intro t ht c
    have he := (trial G hG j).support_history_equation ω t ht.1 c
    dsimp only at he
    convert he using 1
    rcases c with ij | (i | (v | r)) <;> rfl
  · intro t ht
    have hh := physical_trace_convolution (history G hG j ω) 0 ()
      (by
        change (0 : ℝ) < (rateChoice j : ℝ)
        exact_mod_cast rate_positive j) ht.1
    rw [initial_trace] at hh
    exact hh
  all_goals linarith [hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,
    hv.2.2.2.2.1,hv.2.2.2.2.2.1,hv.2.2.2.2.2.2]

end History

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (G : EquationGround Ω Unit) (hG : CompletedEquationGround G)

/-- P: actual D4 reweighting and opposed finite native rate/read directions.
H: admitted complete histories and an original completed Brownian ground;
the explicit trials retain moving writers, both value kinds, focus and returns.
C: one event of mass at least 19/20; the bar and entering preparation are fixed
within each intervention, and no universal episode direction follows. -/
@[clause "19.22" 59]
theorem result_19_22_59_L655 :
    (∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (t : ℝ≥0),
      mindTrace (E.observed.path a t ω) i l =
        Real.exp (-(E.observed.member a).rate l * t) *
          mindTrace (E.observed.path a 0 ω) i l +
        (E.observed.member a).rate l * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-(E.observed.member a).rate l * ((t : ℝ) - s)) *
            mindActivity (state E.observed a ω s) i) ∧
    History.NativeEpisodeWitnesses G hG :=
  ⟨GivenHistoryDynamics.trace_convolution E,History.native_episode_witnesses G hG⟩

/-- P: actual D4 and two times of one increasing and one decreasing native
episode for the same independently fixed bar 1/2. H: the original finite
Brownian ground and explicit admitted preparations. C: the episode continues
through time 3, including its moving writers, focus, complete clocks and returns;
one shared event pays every history comparison. -/
@[clause "19.22" 62]
theorem result_19_22_62_L655 :
    (∀ᵐ ω ∂μ, ∀ a (i : Fin (N a)) (l : Λ a) (t : ℝ≥0),
      mindTrace (E.observed.path a t ω) i l =
        Real.exp (-(E.observed.member a).rate l * t) *
          mindTrace (E.observed.path a 0 ω) i l +
        (E.observed.member a).rate l * ∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-(E.observed.member a).rate l * ((t : ℝ) - s)) *
            mindActivity (state E.observed a ω s) i) ∧
    History.NativeEpisodeWitnesses G hG :=
  ⟨GivenHistoryDynamics.trace_convolution E,History.native_episode_witnesses G hG⟩

end
end MindFormal.A654StandardsWhole
