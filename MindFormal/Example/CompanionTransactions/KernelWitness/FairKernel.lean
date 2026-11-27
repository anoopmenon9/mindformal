import MindFormal.Example.CompanionTransactions.KernelWitness.FirstHit
import MindFormal.Tools.CompanionTransactions.FairFlag
import MindFormal.Run.CompanionTransactions.MarkovQuotient

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionTransactions.KernelWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Parameters) (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)

/-- The quotient flag is the ACTUAL first native act by the integer cut.
Hidden physical coordinates continue after this absorbing record flag. -/
def nativeFlag (C : RevealedCoins G) (n : ℕ) (ω : Ω) : Bool :=
  decide ((global P G hG (coinWorld P G C) ω).hitTime false 0 ≤ (n : ℝ≥0))

theorem nativeFlag_false (C : RevealedCoins G) (n : ℕ) (ω : Ω) :
    nativeFlag P G hG C n ω = false ↔
      (global P G hG (coinWorld P G C) ω).finiteEvent n false 0 = none := by
  simp only [nativeFlag,decide_eq_false_iff_not]
  rw [physicalGlobal_hitTime_le]
  simp

theorem nativeFlag_absorbs (C : RevealedCoins G) (n : ℕ) (ω : Ω)
    (h : nativeFlag P G hG C n ω = true) : nativeFlag P G hG C (n+1) ω = true := by
  simp only [nativeFlag,decide_eq_true_eq] at h ⊢
  exact h.trans (by exact_mod_cast (Nat.le_succ n))

theorem nativeFlag_atoms (C : RevealedCoins G) (n : ℕ) (x : Bool) :
    MeasurableSet[G.filtration n] {ω | nativeFlag P G hG C n ω = x} := by
  have ht : IsStoppingTime G.filtration
      (fun ω ↦ (global P G hG (coinWorld P G C) ω).hitTime false 0) :=
    (physicalBrownian_adapted_stopping
      (data P G hG (coinWorld P G C)).toPhysicalNoiseData).2.2.2.2 false 0
  cases x
  · simpa only [nativeFlag,decide_eq_false_iff_not,Set.compl_ofPred] using (ht n).compl
  · simpa only [nativeFlag,decide_eq_true_eq] using ht n

theorem event_label_zero (C : RevealedCoins G) (ω : Ω) (H : ℝ≥0)
    {t : ℝ} {i : Fin 2}
    (he : (global P G hG (coinWorld P G C) ω).finiteEvent H false 0 = some (t, i)) :
    i = 0 := by
  let R := global P G hG (coinWorld P G C) ω
  have hn : ((R.native H false).search 0).event = some (t,i) :=
    (physicalGlobal_native_event R H false 0).trans he
  have hg := ((R.native H false).search 0).attained t i hn |>.2.2
  rw [native_guard P G hG C ω t i] at hg
  by_contra hi
  rw [ite_eq_right hi] at hg
  norm_num at hg

theorem nativeFlag_retains (C : RevealedCoins G) (n : ℕ) (ω : Ω) :
    nativeFlag P G hG C n ω = true ↔
      ∃ t : ℝ, (global P G hG (coinWorld P G C) ω).finiteEvent n false 0 = some (t,0) := by
  simp only [nativeFlag,decide_eq_true_eq]
  rw [physicalGlobal_hitTime_le]
  constructor
  · intro hn
    cases he : (global P G hG (coinWorld P G C) ω).finiteEvent n false 0 with
    | none => exact False.elim (hn he)
    | some p =>
      have hi := event_label_zero P G hG C ω n he
      exact ⟨p.1,congrArg some (Prod.ext rfl hi)⟩
  · rintro ⟨t,ht⟩ hn
    rw [hn] at ht
    cases ht

theorem ae_nativeFlag_prefix (C : RevealedCoins G) :
    ∀ᵐ ω ∂G.μ, ∀ n : ℕ, nativeFlag P G hG C n ω = prefixFlag C.bit n ω := by
  filter_upwards [ae_integer_none P G hG C] with ω hω n
  have he : nativeFlag P G hG C n ω = false ↔ prefixFlag C.bit n ω = false := by
    rw [nativeFlag_false,hω n,prefixFlag_false]
  cases hF : nativeFlag P G hG C n ω <;> cases hB : prefixFlag C.bit n ω <;> simp_all

theorem earlier_coin_measurable (C : RevealedCoins G) (n j : ℕ) (hj : j < n) :
    Measurable[G.filtration n] (C.bit j) := by
  apply (C.measurable j).mono (G.filtration.mono ?_) le_rfl
  change (j : ℝ)+1/4 ≤ n
  have he : (j : ℝ)+1 ≤ n := by exact_mod_cast hj
  linarith

/-- Full-past conditional transitions, derived from the actual first
record and primitive fresh coins. This is the exact two-state kernel. -/
theorem native_joint (C : FairCoins G) (n : ℕ) (D : Set Ω)
    (hD : MeasurableSet[G.filtration n] D) (x y : Bool) :
    G.μ ((D ∩ {ω | nativeFlag P G hG C.toRevealedCoins n ω = x}) ∩
      {ω | nativeFlag P G hG C.toRevealedCoins (n+1) ω = y}) =
      G.μ (D ∩ {ω | nativeFlag P G hG C.toRevealedCoins n ω = x}) * fairFlagKernel x y := by
  have he := ae_nativeFlag_prefix P G hG C.toRevealedCoins
  calc
    _ = G.μ ((D ∩ {ω | prefixFlag C.bit n ω = x}) ∩
        {ω | prefixFlag C.bit (n+1) ω = y}) := by
      apply measure_congr
      filter_upwards [he] with ω hω
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,hω n,hω (n+1)]
    _ = G.μ (D ∩ {ω | prefixFlag C.bit n ω = x}) * fairFlagKernel x y :=
      fairFlag_joint G.μ (integerPast G.filtration) C.bit
        (earlier_coin_measurable G C.toRevealedCoins) C.fresh n D hD x y
    _ = _ := by
      congr 1
      apply measure_congr
      filter_upwards [he] with ω hω
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,hω n]

theorem native_certificate (C : FairCoins G) :
    FiniteMarkovCertificate G.μ (integerPast G.filtration)
      (nativeFlag P G hG C.toRevealedCoins) fairFlagKernel where
  atoms := nativeFlag_atoms P G hG C.toRevealedCoins
  stochastic := fairFlagKernel_stochastic
  transition := by
    intro n D hD y
    let F := nativeFlag P G hG C.toRevealedCoins
    have he : D ∩ {ω | F (n+1) ω = y} =
        ((D ∩ {ω | F n ω = false}) ∩ {ω | F (n+1) ω = y}) ∪
        ((D ∩ {ω | F n ω = true}) ∩ {ω | F (n+1) ω = y}) := by
      ext ω
      cases hF : F n ω <;> simp [hF]
    have hd : Disjoint ((D ∩ {ω | F n ω = false}) ∩ {ω | F (n+1) ω = y})
        ((D ∩ {ω | F n ω = true}) ∩ {ω | F (n+1) ω = y}) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq] at h1 h2
      rw [h1.1.2] at h2
      simp at h2
    have hm : MeasurableSet ((D ∩ {ω | F n ω = true}) ∩ {ω | F (n+1) ω = y}) :=
      ((G.filtration.le n D hD).inter
        (G.filtration.le n _ (nativeFlag_atoms P G hG C.toRevealedCoins n true))).inter
          (G.filtration.le ((n+1 : ℕ) : ℝ≥0) _
            (nativeFlag_atoms P G hG C.toRevealedCoins (n+1) y))
    change G.μ (D ∩ {ω | F (n+1) ω = y}) = ∑ x, G.μ (D ∩ {ω | F n ω = x}) * _
    rw [he,measure_union hd hm,native_joint P G hG C n D hD false y,
      native_joint P G hG C n D hD true y,Fintype.sum_bool]
    exact add_comm _ _

theorem native_probability (C : FairCoins G) (n : ℕ) :
    G.μ.real {ω | nativeFlag P G hG C.toRevealedCoins n ω = true} = 1-(1/2 : ℝ)^n := by
  let : IsProbabilityMeasure G.μ := G.probability
  calc
    _ = G.μ.real {ω | prefixFlag C.bit n ω = true} := by
      apply measureReal_congr
      filter_upwards [ae_nativeFlag_prefix P G hG C.toRevealedCoins] with ω hω
      simp only [hω n]
    _ = _ := prefixFlag_probability C.bit
      (fun j ↦ (C.measurable j).mono (G.filtration.le _) le_rfl) C.independent C.fair n

/-- The failed-trial control changes only world coins. It keeps the same
mind, all three positive original loadings, clocks and full reflected run. -/
theorem all_failure_control :
    (∀ᵐ ω ∂G.μ, (∀ t : ℝ, (global P G hG (coinWorld P G (failedCoins G)) ω).input t = 0) ∧
      ∀ n : ℕ, nativeFlag P G hG (failedCoins G) n ω = false) ∧
    G.μ {ω | ∃ n : ℕ, nativeFlag P G hG (failedCoins G) n ω = true} = 0 := by
  have hflag : ∀ᵐ ω ∂G.μ, ∀ n : ℕ, nativeFlag P G hG (failedCoins G) n ω = false := by
    filter_upwards [ae_nativeFlag_prefix P G hG (failedCoins G)] with ω hω n
    rw [hω n,prefixFlag_false]
    exact fun _ _ ↦ rfl
  refine ⟨?_,?_⟩
  · filter_upwards [hflag,ae_fields P G hG (coinWorld P G (failedCoins G))] with ω hf hω
    refine ⟨fun t ↦ ?_,hf⟩
    change (global P G hG (coinWorld P G (failedCoins G)) ω).read (max t 0) _ = 0
    rw [hω.2,failedWorld_zero]
  · have he : {ω | ∃ n : ℕ, nativeFlag P G hG (failedCoins G) n ω = true} =ᵐ[G.μ]
        (∅ : Set Ω) := by
      filter_upwards [hflag] with ω hω
      change (∃ n : ℕ, nativeFlag P G hG (failedCoins G) n ω = true) = False
      simp [hω]
    rw [measure_congr he,measure_empty]

end
end MindFormal.CompanionTransactions.KernelWitness
