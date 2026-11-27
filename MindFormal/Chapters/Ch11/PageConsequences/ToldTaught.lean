import MindFormal.Chapters.Ch11.PageReductions.ToldTaught
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory PageRole PageFamily
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The complete physical experiment determines its state, both native
records, returned input and focus. An annotation cannot change any of them. -/
theorem same_experiment {N n : ℕ} {T Λ J : Type*}
    [Fintype T] [Fintype Λ] [Fintype J]
    (E F : StateExperiment Ω N n T Λ J) (same : E = F) :
    ∀ ω t H c k, (E.supportHistory ω).state t = (F.supportHistory ω).state t ∧
      (E.supportHistory ω).input t = (F.supportHistory ω).input t ∧
      (E.supportHistory ω).pulse t = (F.supportHistory ω).pulse t ∧
      E.supportRecord H c k ω = F.supportRecord H c k ω := by
  subst F
  simp

/-- Part 7's told/taught comparison uses two complete eleven-content
positive-noise experiments and the common answer-and-copy task. Deleting
the demonstrations yields silence; adding them yields the first native
correct-role act and awareness of its new literal. All writers and returns
remain in both experiments. Silence counts as failure. -/
theorem told_taught (π : Equiv.Perm (Fin 11))
    (B : EquationGround Ω (Coord 11)) (hB : CompletedEquationGround B) :
    let told := experimentWorld (parameters π) B hB allEnd (world π none B)
    let taught := experimentWorld (parameters π) B hB allEnd (world π (some true) B)
    let success := fun E : StateExperiment Ω 11 2 Unit Unit (Coord 11) ↦
      {ω | ∃ n τ, τ ∈ Icc (acquisitionEnd : ℝ) (acquisitionEnd+queryLength : ℝ≥0) ∧
        E.supportRecord allEnd false n ω = (τ,Sum.inl (π (roleName true))) ∧
        π (novelName true) ∈ E.aware ω (τ+queryLength) (parameters π).awareness}
    let ε := 264*Real.exp (-125000)
    (type_of% (PageReductions.told_taught_pair π B hB)) ∧
    B.μ.real (success told) ≤ ε ∧
    1-ε ≤ B.μ.real (success taught) ∧
    B.μ.real (success told) < B.μ.real (success taught) := by
  classical
  intro told taught success ε
  let : IsProbabilityMeasure B.μ := B.probability
  obtain ⟨g0,hm0,hp0,hg0⟩ := no_demo_guarantee π B hB
  obtain ⟨g1,hm1,hp1,hg1⟩ := concrete_role_guarantee π B hB true (ε := 0) le_rfl
  have hs0 : success told ⊆ g0ᶜ := by
    rintro ω ⟨n,τ,ht,he,_⟩ hω
    exact (hg0 ω hω).2 n τ _ ht he
  have hs1 : g1 ⊆ success taught := by
    intro ω hω
    obtain ⟨n,τ,ht,he,_,ha,_,_⟩ := hg1 ω hω
    exact ⟨n,τ,ht,he,ha⟩
  have h0 : B.μ.real (success told) ≤ ε := by
    have hc := probReal_add_probReal_compl (μ := B.μ) hm0
    exact (measureReal_mono hs0).trans (by dsimp [ε]; linarith)
  have h1 : 1-ε ≤ B.μ.real (success taught) := by
    have hp : 1-ε ≤ B.μ.real g1 := by simpa only [sub_zero] using hp1
    exact hp.trans (measureReal_mono hs1)
  have hε : ε < 1/2 := by
    dsimp [ε]
    rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp (125000 : ℝ)
    linarith
  exact ⟨PageReductions.told_taught_pair π B hB,h0,h1,by linarith⟩

end
end MindFormal.PageConsequences
