import MindFormal.Example.A617Choice.Embedding
import MindFormal.Example.A617Choice.Countercases

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.DescriptionFamily
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def catalogueStart {N : ℕ} (k : Fin N) : PhysicalState N 2 Unit Unit :=
  entered (fun i ↦ if i = k then 3 else 0) 0 0
    (fun i ↦ by change 0 ≤ if i = k then 3 else 0; split_ifs <;> norm_num) le_rfl

theorem catalogue_start_winner {N : ℕ} (hN : 2 ≤ N) (k : Fin N)
    {e s : ℝ} (he : 0 < e) (hs : 0 < s) (convex activityOnly c : Bool) :
    NativeWinner ((mind (parameters N hN he hs) convex activityOnly).reads.guards c
      (catalogueStart k))
      ((mind (parameters N hN he hs) convex activityOnly).reads.scores c
        (catalogueStart k)) k := by
  have hg : ((mind (parameters N hN he hs) convex activityOnly).reads.guards c
      (catalogueStart k)) k = 3 := by
    cases c <;> cases activityOnly <;>
      simp [PhysicalNativeReads.guards, physicalReadState, mind, parameters,
        catalogueStart, entered, score, mindActivity, mindValue]
  have hscores (i) : ((mind (parameters N hN he hs) convex activityOnly).reads.scores c
      (catalogueStart k)) i = if i = k then 3 else 0 := by
    cases c <;> cases activityOnly <;>
      simp [PhysicalNativeReads.scores, physicalReadState, mind, parameters,
        catalogueStart, entered, score, mindActivity, mindValue]
  refine ⟨by rw [hg]; norm_num, ?_, ?_⟩
  · intro i _
    simp only [hscores, ite_true]
    split_ifs <;> norm_num
  · intro i _ hi
    by_cases hik : i = k
    · subst i; rfl
    · simp [hscores, hik] at hi

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- Every simultaneously feasible finite target catalogue is realized
at the actual received field of one continuing DW1.9 mind. Three outside
coordinates carry positive support. Initial gates, causal returns and a
positive high-probability continuation window are conclusions. -/
theorem catalogue_native (activity : ActivityParameters) {χ : ℝ} (hχ : 0 < χ)
    (j : I → ℝ) (hj : ∀ i, 0 ≤ j i)
    (hf : (∑ i, (activity.g + χ * j i)) < 1)
    {s limit : ℝ} (hs : 0 < s) (hlimit : 0 < limit)
    (G : EquationGround Ω (Coord (Fintype.card (I ⊕ Fin 3))))
    (hG : CompletedEquationGround G) :
    let N := Fintype.card (I ⊕ Fin 3)
    let hN : 2 ≤ N := by simp [N, Fintype.card_sum]
    let code := Fintype.equivFin (I ⊕ Fin 3)
    let k := code (.inr 0)
    ∃ e : ℝ, ∃ he : 0 < e, e < limit ∧ ∃ u : Fin N → ℝ, ∃ hu : 0 ≤ u,
      (∀ i, 0 < u i) ∧
      let P := {parameters N hN he hs with activity := activity}
      let E := experiment P false false (catalogueStart k) u hu G hG
      (∀ᵐ ω ∂G.μ, ∀ i, (E.supportHistory ω).target (code (.inl i)) 0 / χ = j i) ∧
      (∀ ω (H : ℝ≥0),
        (((E.supportHistory ω).native H true).search 0).event = some (0, k) ∧
        (((E.supportHistory ω).native H false).search 0).event = some (0, k)) ∧
      (∀ᵐ ω ∂G.μ, ∀ t : ℝ, 0 < t → t ≤ 1 →
        (E.supportHistory ω).input t k = u k + e) ∧
      (∀ {r ε : ℝ}, 0 < r → 0 < ε →
        ∃ H : ℝ≥0, 0 < H ∧ H ≤ 1 ∧ ∃ good : Set Ω,
          MeasurableSet good ∧ 1 - ε ≤ G.μ.real good ∧
          ∀ ω ∈ good, ∀ t : ℝ≥0, t ≤ H →
            ‖(E.supportHistory ω).state t - (catalogueStart k).val‖ < r) := by
  dsimp only
  let N := Fintype.card (I ⊕ Fin 3)
  have hN : 2 ≤ N := by simp [N, Fintype.card_sum]
  let code := Fintype.equivFin (I ⊕ Fin 3)
  let k := code (.inr 0)
  obtain ⟨P₀, hP₀, z, hz, hpool, ht⟩ := finite_catalogue activity.σ_pos
    activity.g_pos hχ j hj hf
  let zf : Fin N → ℝ := fun i ↦ z (code.symm i)
  have hzf (i) : 0 < zf i := hz _
  have hW (i l) : mindRelation (catalogueStart k).val i l = 0 := rfl
  have hw := catalogue_start_winner hN k (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 1 by norm_num) false false
  obtain ⟨e, he, helim, u, hu, hupos, hJ, hn, hr, hshort⟩ :=
    source_embedding hN activity zf hzf (catalogueStart k) hW false false k k
      (hw true) (hw false) hs hlimit G hG
  refine ⟨e, he, helim, u, hu, hupos, ?_, hn, hr, hshort⟩
  filter_upwards [hJ] with ω hω i
  change normalizedTarget activity.σ activity.g
    (((experiment _ false false (catalogueStart k) u hu G hG).supportHistory ω).J 0)
      (code (.inl i)) / χ = j i
  rw [hω]
  have hp : pool activity.σ zf = pool activity.σ z := by
    unfold pool
    congr 1
    exact Equiv.sum_comp code.symm z
  simpa only [normalizedTarget, hp, zf, Equiv.symm_apply_apply] using ht i

/-- Three feasible reads can cross their printed probabilities twice,
decrease on an increasing probability list, and fail affinity. -/
theorem catalogue_shape_counterexample :
    let p : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
    let j : Fin 3 → ℝ := ![3 / 5, 1 / 10, 4 / 5]
    (∀ i, 0 ≤ j i) ∧ (∑ i, ((1 / 100 : ℝ) + (1 / 10) * j i)) < 1 ∧
    p 0 < j 0 ∧ j 1 < p 1 ∧ p 2 < j 2 ∧
    j 1 < j 0 ∧ j 0 + j 2 ≠ 2 * j 1 := by
  norm_num [Fin.sum_univ_succ, Fin.forall_fin_succ]

end
end MindFormal.A617Choice.DescriptionFamily
