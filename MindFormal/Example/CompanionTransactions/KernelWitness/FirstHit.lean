import MindFormal.Example.CompanionTransactions.KernelWitness.Contrast
import MindFormal.Example.CompanionTransactions.KernelWitness.CoinWorld

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionTransactions.KernelWitness
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Parameters) (G : EquationGround Ω (Fin 3)) (hG : CompletedEquationGround G)
  (C : RevealedCoins G)

theorem native_guard (ω : Ω) (t : ℝ) (i : Fin 2) :
    (global P G hG (coinWorld P G C) ω).reads.guards false
      ((global P G hG (coinWorld P G C) ω).realPath t) i =
      if i = 0 then difference ((global P G hG (coinWorld P G C) ω).state t) else -1 := by
  change (if i == 0 then
    (mindValue ((global P G hG (coinWorld P G C) ω).state t) i 0 () -
      mindValue ((global P G hG (coinWorld P G C) ω).state t) i 1 ()) - 0 else -1) = _
  fin_cases i <;> simp [difference]

theorem input_read (ω : Ω)
    (hr : ∀ t h, (global P G hG (coinWorld P G C) ω).read t h = coinRead C.bit t h ω)
    (H : ℝ≥0) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    (global P G hG (coinWorld P G C) ω).input t =
      coinRead C.bit t (actionPast t
        (((global P G hG (coinWorld P G C) ω).toFinite H).coupledHistory false).val) ω := by
  rw [physicalGlobal_input_eq _ H t ht]
  change (global P G hG (coinWorld P G C) ω).read (max t 0) _ = _
  rw [max_eq_left ht.1,hr]

theorem input_of_none (ω : Ω)
    (hr : ∀ t h, (global P G hG (coinWorld P G C) ω).read t h = coinRead C.bit t h ω)
    (H : ℝ≥0)
    (hn : (global P G hG (coinWorld P G C) ω).finiteEvent H false 0 = none)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    (global P G hG (coinWorld P G C) ω).input t 0 = coinPulse C.bit t ω ∧
      (global P G hG (coinWorld P G C) ω).input t 1 = 0 := by
  let R := global P G hG (coinWorld P G C) ω
  have hslot : ((R.toFinite H).coupledHistory false).val.val 0 = emptyActionSlot (Fin 2) := by
    rw [(physical_coupled_solution (R.toFinite H)).2 false]
    have hf : (((R.toFinite H).observe (R.toFinite H).coupledPath false).search 0).event =
        none := hn
    simp only [nativeActionHistory,hf]
  have hpast : ((actionPast t ((R.toFinite H).coupledHistory false).val).val 0).2 =
      Sum.inr () := by simp [actionPast,hslot,emptyActionSlot]
  change ((actionPast t (((global P G hG (coinWorld P G C) ω).toFinite H).coupledHistory
    false).val).val 0).2 = Sum.inr () at hpast
  rw [input_read P G hG C ω hr H ht]
  change (if (0 : Fin 2) = 0 ∧ _ then _ else 0) = _ ∧
    (if (1 : Fin 2) = 0 ∧ _ then _ else 0) = 0
  norm_num [hpast]

theorem coinPulse_step (ω : Ω) {j : ℕ} (hj : firstSuccess C.bit j ω) (t : ℝ) :
    coinPulse C.bit t ω = if (reveal j : ℝ) ≤ t then pulseSize j else 0 := by
  split_ifs with ht
  · exact coinPulse_eq C.bit t ω hj ht
  · apply coinPulse_zero
    intro k hk hfirst
    have he := firstSuccess_unique C.bit hfirst hj
    exact ht (he ▸ hk)

/-- The large pulse forces an actual first V hit. Assuming deferral only
inside this contradiction gives the strict-past empty record, hence the
constant pulse, and contradicts the complete native guard at the deadline. -/
theorem hit_of_success (ω : Ω)
    (hr : ∀ t h, (global P G hG (coinWorld P G C) ω).read t h = coinRead C.bit t h ω)
    (hv : ∀ t : ℝ, 0 ≤ t →
      difference ((global P G hG (coinWorld P G C) ω).state t) =
        quadraticFactor (presence (global P G hG (coinWorld P G C) ω)) t *
          (-1 + ∫ s in (0 : ℝ)..t,
            (quadraticFactor (presence (global P G hG (coinWorld P G C) ω)) s)⁻¹ *
              presence (global P G hG (coinWorld P G C) ω) s *
              ((global P G hG (coinWorld P G C) ω).input s 0 -
                (global P G hG (coinWorld P G C) ω).input s 1)))
    {j : ℕ} (hj : firstSuccess C.bit j ω) (H : ℝ≥0) (hH : (j : ℝ)+3/4 ≤ H) :
    (global P G hG (coinWorld P G C) ω).finiteEvent H false 0 ≠ none := by
  intro hn
  let R := global P G hG (coinWorld P G C) ω
  let a : ℝ := (j : ℝ)+1/4
  let b : ℝ := (j : ℝ)+3/4
  let p := presence R
  let A := quadraticFactor p
  let f := fun s ↦ (A s)⁻¹*p s*(R.input s 0-R.input s 1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hb : 0 ≤ b := ha.trans hab
  have hinput (s : ℝ) (hs : s ∈ Icc 0 b) :
      R.input s 0 = (if a ≤ s then pulseSize j else 0) ∧ R.input s 1 = 0 := by
    have hh := input_of_none P G hG C ω hr H hn ⟨hs.1,hs.2.trans hH⟩
    rw [coinPulse_step G C ω hj s] at hh
    exact hh
  have hc : Continuous (fun s ↦ (A s)⁻¹*p s*pulseSize j) := by
    exact (((quadratic_factor_continuous
      (presence_continuous P G hG (coinWorld P G C) ω)).inv₀
      (quadratic_factor_ne_zero p)).mul
        (presence_continuous P G hG (coinWorld P G C) ω)).mul continuous_const
  have hfi : IntervalIntegrable f volume 0 b := by
    have hh : IntervalIntegrable (fun s ↦ (A s)⁻¹*p s*pulseSize j) volume 0 b :=
      hc.intervalIntegrable 0 b
    have hg : IntervalIntegrable ((Ici a).indicator
        (fun s ↦ (A s)⁻¹*p s*pulseSize j)) volume 0 b :=
      ⟨hh.1.indicator measurableSet_Ici,hh.2.indicator measurableSet_Ici⟩
    apply hg.congr
    intro s hs
    rw [uIoc_of_le hb] at hs
    have hi := hinput s ⟨hs.1.le,hs.2⟩
    dsimp [f]
    rw [hi.1,hi.2,sub_zero]
    by_cases has : a ≤ s
    · simp [has]
    · simp [has]
  have hfpos (s : ℝ) (hs : s ∈ Icc 0 b) : 0 ≤ f s := by
    have hi := hinput s hs
    dsimp only [f]
    rw [hi.1,hi.2,sub_zero]
    apply mul_nonneg
    · exact mul_nonneg
        (inv_nonneg.mpr (factor_bounds P G hG (coinWorld P G C) ω hs.1).1.le)
        (presence_bounds P G hG (coinWorld P G C) ω s hs.1).1.le
    · split_ifs
      · exact (pulseSize_pos j).le
      · exact le_rfl
  have hlow (s : ℝ) (hs : s ∈ Icc a b) : (4 : ℝ) ≤ f s := by
    have hs0 := ha.trans hs.1
    have hAs := factor_bounds P G hG (coinWorld P G C) ω hs0
    have hAi : 1/Real.exp 1 ≤ (A s)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hAs.1 hAs.2.2.2.le
    have hps : 1/(1+Real.exp ((j : ℝ)+1)) ≤ p s := by
      apply le_trans _ (presence_bounds P G hG (coinWorld P G C) ω s hs0).2.2
      apply one_div_le_one_div_of_le (by positivity)
      apply add_le_add le_rfl (Real.exp_le_exp.mpr ?_)
      dsimp [b] at hs
      linarith [hs.2]
    have hm : 0 < 1/(1+Real.exp ((j : ℝ)+1)) := by positivity
    have hcj := pulseSize_pos j
    have heq : (1/Real.exp 1)*(1/(1+Real.exp ((j : ℝ)+1)))*pulseSize j = 4 := by
      unfold pulseSize
      field_simp
    rw [← heq]
    have hi := hinput s ⟨hs0,hs.2⟩
    dsimp only [f]
    rw [hi.1,hi.2,ite_eq_left hs.1,sub_zero]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hAi hps hm.le (inv_nonneg.mpr hAs.1.le)) hcj.le
  have h4 : (∫ s in a..b, (4 : ℝ)) ≤ ∫ s in a..b, f s :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hfi.mono_set (by rw [uIcc_of_le hab,uIcc_of_le hb]; exact Icc_subset_Icc ha le_rfl)) hlow
  have hsub : (∫ s in a..b, f s) ≤ ∫ s in (0 : ℝ)..b, f s := by
    apply intervalIntegral.integral_mono_interval ha hab le_rfl _ hfi
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro s hs
    exact hfpos s ⟨hs.1.le,hs.2⟩
  have hi2 : 2 ≤ ∫ s in (0 : ℝ)..b, f s := by
    have he : (∫ s in a..b, (4 : ℝ)) = 2 := by simp [a,b]; ring
    exact he ▸ h4.trans hsub
  have hdpos : 0 < difference (R.state b) := by
    rw [hv b hb]
    exact mul_pos (factor_bounds P G hG (coinWorld P G C) ω hb).1
      (by change 0 < -1+∫ s in (0 : ℝ)..b, f s; linarith)
  have hnone : ((R.native H false).search 0).event = none :=
    (physicalGlobal_native_event R H false 0).trans hn
  have hg := (native_none_iff _).mp hnone b
    (by rw [(R.native H false).initial_release]; exact ⟨hb,hH⟩) 0
  rw [native_guard P G hG C ω b 0,ite_eq_left rfl] at hg
  exact (not_lt_of_ge hdpos.le) hg

theorem none_of_failures (ω : Ω)
    (hr : ∀ t h, (global P G hG (coinWorld P G C) ω).read t h = coinRead C.bit t h ω)
    (hv : ∀ t : ℝ, 0 ≤ t →
      difference ((global P G hG (coinWorld P G C) ω).state t) =
        quadraticFactor (presence (global P G hG (coinWorld P G C) ω)) t *
          (-1 + ∫ s in (0 : ℝ)..t,
            (quadraticFactor (presence (global P G hG (coinWorld P G C) ω)) s)⁻¹ *
              presence (global P G hG (coinWorld P G C) ω) s *
              ((global P G hG (coinWorld P G C) ω).input s 0 -
                (global P G hG (coinWorld P G C) ω).input s 1)))
    (N : ℕ) (hfail : ∀ j < N, C.bit j ω = false) :
    (global P G hG (coinWorld P G C) ω).finiteEvent N false 0 = none := by
  let R := global P G hG (coinWorld P G C) ω
  have hp (s : ℝ) (hs : s ∈ Icc 0 (N : ℝ)) : coinPulse C.bit s ω = 0 := by
    apply coinPulse_zero
    intro j hj hfirst
    have hjN : j < N := by
      by_contra hh
      have he : (N : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_not_gt hh)
      change (j : ℝ)+1/4 ≤ s at hj
      linarith [hs.2]
    have := hfail j hjN
    simp [hfirst.1] at this
  have hu (s : ℝ) (hs : s ∈ Icc 0 (N : ℝ)) : R.input s = 0 := by
    rw [input_read P G hG C ω hr N hs]
    funext i
    change (if _ then coinPulse C.bit s ω else 0) = 0
    rw [hp s hs]
    split_ifs <;> rfl
  rw [← physicalGlobal_native_event R N false 0]
  apply (native_none_iff _).mpr
  intro t ht i
  rw [(R.native ((N : ℝ≥0) : ℝ) false).initial_release] at ht
  rw [native_guard P G hG C ω t i]
  split_ifs
  · have hi : (∫ s in (0 : ℝ)..t,
        (quadraticFactor (presence R) s)⁻¹*presence R s*(R.input s 0-R.input s 1)) = 0 := by
      calc
        _ = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le ht.1] at hs
          dsimp only
          rw [hu s ⟨hs.1,hs.2.trans ht.2⟩]
          simp
        _ = 0 := intervalIntegral.integral_zero
    rw [hv t ht.1,hi]
    have := (factor_bounds P G hG (coinWorld P G C) ω ht.1).1
    nlinarith
  · norm_num

/-- The actual first native record is occupied by integer N exactly when
one of the first N world coins succeeded. Both directions are derived from
the full own-history input and the original contrast equation. -/
theorem ae_integer_none : ∀ᵐ ω ∂G.μ, ∀ N : ℕ,
    (global P G hG (coinWorld P G C) ω).finiteEvent N false 0 = none ↔
      ∀ j < N, C.bit j ω = false := by
  filter_upwards [ae_fields P G hG (coinWorld P G C),
    ae_variation P G hG (coinWorld P G C)] with ω hω hv N
  constructor
  · intro hn j hj
    by_contra hh
    have he : ∃ k, C.bit k ω = true := ⟨j,by cases hb : C.bit j ω <;> simp_all⟩
    let k := Nat.find he
    have hk : firstSuccess C.bit k ω := by
      refine ⟨Nat.find_spec he,fun l hl ↦ ?_⟩
      have hl' := Nat.find_min he hl
      cases hb : C.bit l ω <;> simp_all
    have hkN : k < N := lt_of_le_of_lt (Nat.find_min' he (by
      cases hb : C.bit j ω <;> simp_all)) hj
    have hreal : (k : ℝ)+3/4 ≤ (N : ℝ≥0) := by
      have hh : (k : ℝ)+1 ≤ N := by exact_mod_cast hkN
      exact_mod_cast (show (k : ℝ)+3/4 ≤ N by linarith)
    exact hit_of_success P G hG C ω hω.2 hv hk N hreal hn
  · exact none_of_failures P G hG C ω hω.2 hv N

end
end MindFormal.CompanionTransactions.KernelWitness
