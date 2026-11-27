import MindFormal.Chapters.Ch12.ConditionalNewsChain.Balances
import MindFormal.Chapters.Ch12.JudgmentMargins.Native
set_option linter.style.header false

/-! Unrestricted original-noise versions. Instantaneous identities quantify
the complete EquationInstance and state. The finite read uses the printed
valid stopped enclosure, and the native writer uses the given complete
experiment on its original countable Brownian ground. -/
namespace MindFormal.ConditionalNewsChain
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype Λ]
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

structure WorldConditions (M : EquationInstance N n T Λ J) (Q : JointTable A B I)
    (a : A) (b : B) : Prop where
  reduction : ∀ i, Q.posterior a b i = Q.latest b i
  normalized : ∀ i, Q.prior a i * Q.likelihood a b i /
    (∑ k, Q.prior a k * Q.likelihood a b k) = Q.latest b i
  marginals : ∀ i, Q.marginal i = ∑ c, Q.latestFrequency c * Q.latest c i
  unit_table : ∑ i, Q.latest b i = 1
  activity : ∀ (s : MindState (Fin N) n T Λ) (χ : ℝ), 0 < χ →
    ∀ label : I → Fin N,
      (∀ i, mindActivity s (label i) / χ = Q.posterior a b i) ↔
        ∀ i, mindActivity s (label i) = χ * Q.latest b i
  complete_support : ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ)
    (χ : ℝ), 0 < χ → ∀ (label : I → Fin N) i,
      let Z := assembledInputs M.drift u q s
      normalizedTarget M.activity.σ M.activity.g Z (label i) / χ = Q.posterior a b i ↔
        if Q.latest b i = 0 then Z (label i) / pool M.activity.σ Z ≤ M.activity.g
        else Z (label i) / pool M.activity.σ Z = M.activity.g + χ * Q.latest b i

theorem world_conditions (M : EquationInstance N n T Λ J) (Q : JointTable A B I)
    (h : Q.LatestSufficient) (a : A) (b : B) (hab : 0 < Q.cell a b) :
    WorldConditions M Q a b := by
  refine ⟨h a b hab, ?_, Q.total_probability,
    Q.latest_sum b (lt_of_lt_of_le hab (Q.cell_le_latestFrequency a b)), ?_, ?_⟩
  · intro i
    exact (Q.sufficient_reduction h a b hab i).2.1
  · intro s χ hχ label
    simp_rw [h a b hab]
    exact SupportRead.calibration_iff hχ _ _
  · intro u q s χ hχ label i
    rw [h a b hab i]
    exact SupportRead.settled_calibration_iff hχ
      (div_nonneg (Q.latestMass_nonneg b i)
        (le_trans (Finset.sum_nonneg fun i _ ↦ Q.nonneg a b i)
          (Q.cell_le_latestFrequency a b))) _ _

/-- The complete II, III, D4 and I coefficients. These functions take the
actual u,q,s; neither a latest-news table nor a computed posterior is an
additional argument to any writer or to its entering state. -/
structure Mechanism (M : EquationInstance N n T Λ J) : Prop where
  learning : LearningConditions M
  row : ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) i j,
    assembledDrift M.drift u q s (.inl (i,j)) = currentGain M.drift u s *
      (M.presence (mindTrace s j) *
        ((1 - M.drift.β) * M.drift.drive (u i) (q i) (mindValue s i) +
          M.drift.β * mindActivity s i) -
        ((1 - M.drift.β) * M.presence (mindTrace s j) *
          (∑ l, mindActivity s l * mindRelation s i l) +
          M.drift.β * mindActivity s i * mindRelation s i j))
  value : ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) i v a,
    assembledDrift M.drift u q s (.inr (.inr (.inl (i,v,a)))) =
      M.presence (mindTrace s i) * M.drift.η v * M.response
        (fun v' ↦ M.drift.reward u v' +
          ∑ j, (assembledPresenceRate M.drift s j - M.presence (mindTrace s j) / M.τ a) *
            mindValue s j v' a) v
  trace : ∀ (s : MindState (Fin N) n T Λ) i,
    assembledPresenceRate M.drift s i = ∑ l, M.drift.presenceDerivative (mindTrace s i) l *
      M.drift.rate l * (mindActivity s i - mindTrace s i l)
  activity : ∀ (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) i,
    assembledDrift M.drift u q s (.inr (.inl i)) = M.activity.ν *
      (normalizedTarget M.activity.σ M.activity.g (assembledInputs M.drift u q s) i -
        mindActivity s i)

theorem mechanism (M : EquationInstance N n T Λ J) : Mechanism M := by
  exact ⟨learning_conditions M, Judgment.row_rank_one M.drift, fun _ _ _ _ _ _ ↦ rfl,
    fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

def enteredObstruction (σ g χ : ℝ) (Z Z' : Fin N → ℝ) (i : Fin N)
    (Jminus pminus pplus : ℝ) : ℝ :=
  (Jminus - pminus) + pminus - pplus +
    ((Z' i - Z i) - (g + χ * Jminus) * (pool σ Z' - pool σ Z)) /
      (χ * (pool σ Z + (pool σ Z' - pool σ Z)))

theorem full_endpoint_error (M : EquationInstance N n T Λ J)
    (u q u' q' : Fin N → ℝ) (s s' : MindState (Fin N) n T Λ)
    (χ pminus pplus : ℝ) (hχ : 0 < χ) (i : Fin N)
    (hm : mindActivity s i = normalizedTarget M.activity.σ M.activity.g
      (assembledInputs M.drift u q s) i)
    (hp : mindActivity s' i = normalizedTarget M.activity.σ M.activity.g
      (assembledInputs M.drift u' q' s') i)
    (ha : 0 ≤ assembledInputs M.drift u q s i /
      pool M.activity.σ (assembledInputs M.drift u q s) - M.activity.g)
    (ha' : 0 ≤ assembledInputs M.drift u' q' s' i /
      pool M.activity.σ (assembledInputs M.drift u' q' s') - M.activity.g) :
    let Z := assembledInputs M.drift u q s
    let Z' := assembledInputs M.drift u' q' s'
    mindActivity s' i / χ - pplus =
      enteredObstruction M.activity.σ M.activity.g χ Z Z' i (mindActivity s i / χ) pminus pplus ∧
    (mindActivity s' i / χ = pplus ↔
      enteredObstruction M.activity.σ M.activity.g χ Z Z' i
        (mindActivity s i / χ) pminus pplus = 0) := by
  have hZ := fun j ↦ M.drift.transform.nonneg
    (rawInput (fun j ↦ M.drift.drive (u j) (q j) (mindValue s j))
      (fun j ↦ M.drift.residue (mindTrace s j)) (mindRelation s) (mindActivity s) j)
  have hZ' := fun j ↦ M.drift.transform.nonneg
    (rawInput (fun j ↦ M.drift.drive (u' j) (q' j) (mindValue s' j))
      (fun j ↦ M.drift.residue (mindTrace s' j)) (mindRelation s') (mindActivity s') j)
  have hP := pool_pos _ _ M.activity.σ_pos hZ
  have hP' := pool_pos _ _ M.activity.σ_pos hZ'
  have hread : endpointRead M.activity.σ M.activity.g χ (assembledInputs M.drift u q s) i =
      mindActivity s i / χ := by
    rw [hm]
    rfl
  have hread' : endpointRead M.activity.σ M.activity.g χ (assembledInputs M.drift u' q' s') i =
      mindActivity s' i / χ := by
    rw [hp]
    rfl
  have he := endpoint_error M.activity.σ M.activity.σ M.activity.g χ hχ.ne'
    (assembledInputs M.drift u q s) (assembledInputs M.drift u' q' s') i
    hP.ne' hP'.ne' ha ha' pminus pplus
  have hi := endpoint_match_iff M.activity.σ M.activity.σ M.activity.g χ hχ.ne'
    (assembledInputs M.drift u q s) (assembledInputs M.drift u' q' s') i
    hP.ne' hP'.ne' ha ha' pminus pplus
  simp only [endpointObstruction, hread, hread'] at he hi
  exact ⟨he, hi⟩

theorem full_clipped_test (M : EquationInstance N n T Λ J)
    (u q u' q' : Fin N → ℝ) (s s' : MindState (Fin N) n T Λ)
    (χ pplus : ℝ) (hχ : 0 < χ) (i : Fin N)
    (hp : mindActivity s' i = normalizedTarget M.activity.σ M.activity.g
      (assembledInputs M.drift u' q' s') i) :
    let Z := assembledInputs M.drift u q s
    let Z' := assembledInputs M.drift u' q' s'
    mindActivity s' i / χ = pplus ↔
      max ((Z i + (Z' i - Z i)) /
        (pool M.activity.σ Z + (pool M.activity.σ Z' - pool M.activity.σ Z)) -
          M.activity.g) 0 = χ * pplus := by
  rw [hp]
  exact clipped_match_iff _ _ _ _ hχ.ne' _ _ i pplus

def ReadConclusions (R : JudgmentMargins.Run Ω N n T Λ J)
    (μ : Measure Ω) (δ χ : ℝ) : Prop :=
    ∃ good : Set Ω, MeasurableSet good ∧ 1 - δ ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t ≤ R.horizon, ∀ i,
        |R.read χ ω t i - R.reference ω t i / χ| ≤ R.error ω t i / χ ∧
        (∀ target, (∀ k < (R.comparison ω).cells,
          normalizedTarget R.mind.activity.σ R.mind.activity.g
            ((R.comparison ω).load k) i = target) → ∀ p,
          R.reference ω t i / χ - p =
            Real.exp (-R.mind.activity.ν * t) * ((R.comparison ω).start i / χ - p) +
              (1 - Real.exp (-R.mind.activity.ν * t)) * (target / χ - p)) ∧
        (∀ p, |R.read χ ω t i - p| ≤
          |R.reference ω t i / χ - p| + R.error ω t i / χ) ∧
        (∀ p, |R.reference ω t i / χ - p| - R.error ω t i / χ ≤
          |R.read χ ω t i - p|) ∧
        (∀ p, R.error ω t i / χ < |R.reference ω t i / χ - p| →
          (0 < R.read χ ω t i - p ↔ 0 < R.reference ω t i / χ - p) ∧
          (R.read χ ω t i - p < 0 ↔ R.reference ω t i / χ - p < 0))

omit [Fintype Λ] in
/-- U17 at the supplied valid UC3 stopped enclosure. J has no finiteness
instance. The error is the complete initial/load/pool/reflection bill. -/
theorem full_finite_read (R : JudgmentMargins.Run Ω N n T Λ J)
    (μ : Measure Ω) (δ χ : ℝ) (hχ : 0 < χ) (hv : R.ValidEnclosure μ δ) :
    ReadConclusions R μ δ χ := by
  obtain ⟨good, hm, hp, he⟩ := hv
  refine ⟨good, hm, hp, fun ω hω t ht i ↦ ?_⟩
  have herr := he ω hω t ht i
  refine ⟨R.read_error hχ herr, ?_, ?_, ?_, ?_⟩
  · intro target hc p
    have hr : R.reference ω t i = referenceActivity R.mind.activity.ν target
        ((R.comparison ω).start i) t := by
      exact piecewise_constant _ _ _ _ _
        ⟨t.coe_nonneg, by exact_mod_cast ht⟩ _ _
          (R.comparison ω).first (R.comparison ω).last _ hc
    rw [hr]
    exact entering_error_identity _ _ _ _ _ _ hχ.ne'
  · intro p
    exact read_error_total hχ herr
  · intro p
    exact read_error_lower hχ herr
  · intro p hmargin
    exact read_error_sign hχ herr hmargin

section Native
open ItoFiltration
variable {Agent : Type*} [Fintype Agent] [Countable J]
  {Ns ns : Agent → ℕ} {Vs Ls : Agent → Type*}
  [∀ a, Fintype (Vs a)] [∀ a, Fintype (Ls a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
  {W : J → ℝ≥0 → Ω → ℝ} {hW : BrownianFiltration μ ℱ W}

omit [Countable J] in
/-- The actual native entering state, full stopped drift, normal push and
countable original innovation. No table-dependent state replacement occurs. -/
theorem native_writer_increment
    (E : GroupsWorld.CompleteExperiment (A := Agent) (N := Ns) (n := ns)
      (V := Vs) (Λ := Ls) hW) (k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ a (t : ℝ≥0), t ≤ k → ∀ c,
      E.observed.path a (min t ((E.equations.window k).time ω)) ω c -
        E.observed.path a 0 ω c =
        driftPath ((E.equations.window k).drift a) k t ω c +
          E.observed.push a (min t ((E.equations.window k).time ω)) ω c +
          GroupsWorld.rowCont hW k ((E.equations.window k).rows a c) t ω := by
  filter_upwards [(E.equations.window k).equation] with ω he
  intro a t ht c
  have hh := congrFun (he a t ht) c
  dsimp only [Pi.add_apply] at hh
  linarith

end Native
end
end MindFormal.ConditionalNewsChain
