import MindFormal.Example.A617Judgment.EpisodeNoise
import MindFormal.Tools.A617Judgment.EpisodeEventCoupling
set_option linter.style.header false

/-! One measurable NC1 event: the original activity and relation innovations
and the full N+2N² Poisson occupation family. The clock marginal is primitive
world data. Neither independence of these events nor a path enclosure is an input. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Episodes PageReductions.Flat Matrix
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω] {N M : ℕ} [NeZero N] [NeZero M]
    (P : Parameters) (G : EquationGround Ω (Coord N)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) G)
local notation "E" => experimentWorld P G hG H W

omit [NeZero N] in
/-- Every conclusion on this event concerns the same original native run and
one chronological episode clock. The two noise blocks and every corrector
are charged once in precisely the displayed capped sum. -/
theorem embedded_occupation_noise_event
    (Q : Generator (Fin M)) (hir : Q.Irreducible) (d : Fin M → ℝ)
    (hd : d ᵥ* Q.Q = 0) (hds : ∑ i, d i = 1)
    {A : ℝ} (hA : 0 ≤ A) (t : ℝ≥0) (ht : 0 < t) (htH : t ≤ H)
    (K : ℕ) (hK : (t : ℝ) < K) (initial : Fin M)
    (q : ℝ≥0) (hq : 0 < (q : ℝ)) (hcap : ∀ i, -(q : ℝ) ≤ Q.Q i i)
    (clock : Ω → Clock.Space (Fin M → Fin M))
    (hc : MeasurePreserving clock G.μ (Clock.law q (Q.markLaw q hq hcap)))
    (z : Forcing (Fin M) → ℝ) (hz : ∀ j, 0 < z j)
    {bx bw : ℝ} (hbx : 0 < bx) (hbw : 0 < bw) :
    ∃ S : Set Ω, MeasurableSet S ∧
      1 - min 1 (tubePrice N P.sx P.sW bx bw t +
        ∑ j, 16*(q : ℝ)*(Quadratic.bound (Quadratic.normalizedSolution Q d
          P.activity.ν P.rate A (forcing j)) A)^2*t/(z j)^2) ≤ G.μ.real S ∧
      ∀ ω ∈ S, (E).own.data.toPhysicalNoiseData.Good ω ∧ Clock.Simple (clock ω) ∧
        (∀ j s, s ∈ Icc 0 (t : ℝ) →
          |∫ a in 0..s, Quadratic.path (forcing j) P.activity.ν P.rate A
            (Clock.world (clock ω) K initial)
            (Clock.world (clock ω) K initial a) a -
              Quadratic.average Q d P.activity.ν P.rate A (forcing j)| ≤
            2*Quadratic.bound (Quadratic.normalizedSolution Q d
              P.activity.ν P.rate A (forcing j)) A+z j) ∧
        (∀ s ∈ Icc (0:ℝ) t, ∀ i,
          |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) ∧
        (∀ s ∈ Icc (0:ℝ) t, ∀ i j,
          |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw) := by
  let := G.probability
  obtain ⟨B,hB,hpB,hnoise⟩ := tube_event P G hG H W hbx hbw t ht htH
  obtain ⟨C,hC,hpC,hocc⟩ := Quadratic.finite_occupation_event Q hir d hd hds forcing
    P.activity.ν_pos P.rate_pos hA (show 0 < (t : ℝ) from ht) K hK initial
    q hq hcap z hz
  have hpre : MeasurableSet (clock ⁻¹' C) := hc.measurable hC
  have hmass := hc.measureReal_preimage hC.nullMeasurableSet
  have hpair := pair_event_mass G.μ B (clock ⁻¹' C) hB hpre
    ((sub_le_sub_left (min_le_right 1 _) 1).trans hpB)
    (show 1 - (∑ j, 16*(q : ℝ)*(Quadratic.bound (Quadratic.normalizedSolution Q d
      P.activity.ν P.rate A (forcing j)) A)^2*t/(z j)^2) ≤
      G.μ.real (clock ⁻¹' C) from by
        rw [hmass]
        exact (sub_le_sub_left (min_le_right 1 _) 1).trans hpC)
  have ha : ∀ᵐ ω ∂G.μ, (E).own.data.toPhysicalNoiseData.Good ω ∧
      (ω ∈ B →
        (∀ s ∈ Icc (0:ℝ) t, ∀ i,
          |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) ∧
        (∀ s ∈ Icc (0:ℝ) t, ∀ i j,
          |((E).supportHistory ω).driver s.toNNReal (.inl (i,j))| ≤ bw)) := by
    filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData,hnoise]
      with ω hg hn
    exact ⟨hg,hn⟩
  obtain ⟨S,hS,he,hpoint⟩ := event_restrict_ae G.μ
    (fun s hs ↦ G.filtration.le 0 _ (hG s hs)) (B ∩ clock ⁻¹' C) (hB.inter hpre) _ ha
  refine ⟨S,hS,?_,?_⟩
  · rw [he]
    exact hpair
  · intro ω hω
    obtain ⟨⟨hb,hcω⟩,hg,hn⟩ := hpoint ω hω
    obtain ⟨hs,ho⟩ := hocc (clock ω) hcω
    exact ⟨hg,hs,ho,(hn hb).1,(hn hb).2⟩

end
end MindFormal.A617Judgment.EpisodeFamily
