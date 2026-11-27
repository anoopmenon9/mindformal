import MindFormal.Chapters.Ch06.ResponsiveConsequences.ProtectedClocks
import MindFormal.Chapters.Ch06.ResponsiveConsequences.ResponsiveBudget
set_option linter.style.header false
set_option linter.style.whitespace false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- SR13's induction on the existing coupled native construction. Its
hypotheses are coefficient and reference-margin tests on matching causal
prefixes. Neither an event estimate nor a one-step recursion is supplied. -/
theorem native_prefix_recursion {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (H : ℝ≥0) (G : PhysicalGlobalData N n T Λ)
    (τ : Bool → ℕ → ℝ) (w : Bool → ℕ → Fin N)
    (R : ℕ → LearningReference G.data H) (Q : ℕ → ClockHistories N)
    (d0 b L Lu dstream Fmode Lret : ℝ)
    (hd0 : 0 ≤ d0) (hb : 0 ≤ b) (hL : 0 ≤ L) (hLu : 0 ≤ Lu)
    (hstream : 0 ≤ dstream) (hmode : 0 ≤ Fmode) (hret : 0 ≤ Lret)
    (r : ℕ → ℝ) (Lg Ls : ℝ) (hg : 0 ≤ Lg) (hs : 0 ≤ Ls)
    (event : ℕ → ℝ) (C : ℕ → Bool → ℝ)
    (hC : ∀ j c, 0 ≤ C j c) (hgroup : ∀ j, ∑ c, C j c ≤ event j)
    (start : ∀ j, ‖G.start.val-(R j).start.val‖ ≤ d0)
    (driver : ∀ t : HorizonTime (H : ℝ), ‖G.driver ⟨t,t.property.1⟩‖ ≤ b) :
    let D := G.toFinite H
    let P := fun j ↦ (CoupledPrefix.step^[j]) D.flow.initial
    let A := 2*Real.exp (2*L*H)
    let Γ := 2*Fmode+Lu*Lret
    let z := d0+b+Lu*dstream
    let K := timeCoefficient A Γ event
    let δ := fun j ↦ K j*z
    let err := fun j ↦ A*(1+Γ*K j)*z
    let mismatch := fun j t ↦ Lu*‖D.world.input (((P j).history false).val) t-(R j).input t‖+
      Fmode*‖historyPulse (D.pause true) (((P j).history true).val) t-(R j).mode t‖
    (∀ j, err j < r j) →
    (∀ j,
      (∀ c k, k < (P j).count c → (((P j).history c).val.val k).2=Sum.inl (w c k)) →
      (∀ c k, k < (P j).count c → ((Q j c).val.val k)=(τ c k,Sum.inl (w c k))) ∧
      (∀ c k, (P j).count c ≤ k → ((Q j c).val.val k).2=Sum.inr ()) ∧
      (∀ t, (R j).mode t=historyPulse (D.pause true) (Q j true).val t) ∧
      ((∫⁻ t in Ioc (0:ℝ) H, ENNReal.ofReal
        ‖D.world.input (((P j).history false).val) t-(R j).input t‖) ≤
          ENNReal.ofReal (dstream+Lret*prefixTimeError (P j) τ)) ∧
      (∀ t : HorizonTime (H : ℝ), ∀ s, PhysicalMindState s → ‖s-(R j).path t‖ ≤ r j →
        ‖assembledDrift D.data (D.world.input (((P j).history false).val) t)
          (historyPulse (D.pause true) (((P j).history true).val) t) s-
          learningForcing D.data H.coe_nonneg (R j).input (R j).mode (R j).path t‖ ≤
            L*‖s-(R j).path t‖+mismatch j t) ∧
      (∀ c (t : HorizonTime (H : ℝ)) (s : PhysicalState N n T Λ),
        ‖s.val-(R j).path t‖ ≤ r j → ∀ i,
        |D.guard c s i-D.guard c ⟨(R j).path t,(R j).physical t⟩ i| ≤ Lg*‖s.val-(R j).path t‖) ∧
      (∀ c (t : HorizonTime (H : ℝ)) (s : PhysicalState N n T Λ),
        ‖s.val-(R j).path t‖ ≤ r j → ∀ i,
        |D.score c s i-D.score c ⟨(R j).path t,(R j).physical t⟩ i| ≤ Ls*‖s.val-(R j).path t‖) ∧
      (∀ c,
        let k := (P j).count c
        let rbar := referenceRelease D.flow τ c k
        let tbar := τ c k
        let winner := w c k
        (C j c=0 ∧ ∀ t ∈ Icc (max 0 (rbar-δ j)) H, ∀ i,
          D.guard c ((R j).realPath t) i+Lg*err j < 0) ∨
        (C j c=1 ∧ tbar=rbar ∧ rbar+δ j ≤ H ∧
          (∀ t ∈ Icc (max 0 (rbar-δ j)) (rbar+δ j),
            Lg*err j ≤ D.guard c ((R j).realPath t) winner) ∧
          (∀ t ∈ Icc (max 0 (rbar-δ j)) (rbar+δ j), ∀ i, i ≠ winner →
            0 ≤ D.guard c ((R j).realPath t) i+Lg*err j →
              D.score c ((R j).realPath t) i+Ls*err j <
                D.score c ((R j).realPath t) winner-Ls*err j)) ∨
        (∃ m : ℝ, 0 < m ∧ C j c=1+2*Lg/m ∧ rbar ≤ tbar ∧
          let ε := Lg*err j+m*δ j/2
          let rad := 2*ε/m
          0 ≤ tbar-rad ∧ tbar+rad ≤ H ∧
          (∀ t ∈ Ico (max 0 (rbar-δ j)) tbar,
            D.guard c ((R j).realPath t) winner ≤ -m*(tbar-t)) ∧
          (∀ t ∈ Icc tbar (tbar+rad),
            m*(t-tbar) ≤ D.guard c ((R j).realPath t) winner) ∧
          (∀ t ∈ Ico (max 0 (rbar-δ j)) (tbar-rad), ∀ i, i ≠ winner →
            D.guard c ((R j).realPath t) i+ε < 0) ∧
          (∀ t ∈ Icc (tbar-rad) (tbar+rad), ∀ i, i ≠ winner →
            0 ≤ D.guard c ((R j).realPath t) i+Lg*err j →
              Lg*err j ≤ D.guard c ((R j).realPath t) winner ∧
              D.score c ((R j).realPath t) i+Ls*err j <
                D.score c ((R j).realPath t) winner-Ls*err j)))) →
    (∀ j, prefixTimeError (P j) τ ≤ δ j ∧
      (∀ c k, k < (P j).count c → (((P j).history c).val.val k).2=Sum.inl (w c k))) ∧
    ∃ j, 0 < j ∧ j ≤ D.flow.initial.budget+1 ∧
      (P j).history = D.coupledHistory ∧
      prefixTimeError (P j) τ ≤ δ j ∧
      (∀ c k, k < (P j).count c → (((P j).history c).val.val k).2=Sum.inl (w c k)) ∧
      (∑ c : Bool, (P j).count c) ≤
        2+⌊(H : ℝ)/G.pause false⌋₊+⌊(H : ℝ)/G.pause true⌋₊ ∧
      (∀ c k, k < (P j).count c →
        |((((P j).history c).val.val k).1+G.pause c)-(τ c k+G.pause c)| ≤ δ j) ∧
      (∀ t : HorizonTime (H : ℝ), ‖G.state t-(R j).path t‖ ≤ err j ∧
        ‖G.state t-(R j).path t‖ < r j) ∧
      (∀ c, C j c=0) := by
  intro D P A Γ z K δ err mismatch close tests
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hevent : ∀ j, 0 ≤ event j := by
    intro j
    exact (Finset.sum_nonneg fun c _ ↦ hC j c).trans (hgroup j)
  have hK : ∀ j, 0 ≤ K j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      change 0 ≤ (1+event j*(1+A*Γ))*K j+event j*A
      have hj := hevent j
      positivity
  have hδ : ∀ j, 0 ≤ δ j := fun j ↦ mul_nonneg (hK j) hz
  have herr : ∀ j, 0 ≤ err j := fun j ↦
    mul_nonneg (mul_nonneg hA (by nlinarith [mul_nonneg hΓ (hK j)])) hz
  have prefixes : ∀ j, prefixTimeError (P j) τ ≤ δ j ∧
      (∀ c k, k < (P j).count c → (((P j).history c).val.val k).2=Sum.inl (w c k)) := by
   intro j
   induction j with
   | zero =>
    constructor
    · simp [P,prefixTimeError,δ,K,timeCoefficient,CoupledFlow.initial]
    · intro c k hk; exact False.elim (Nat.not_lt_zero k hk)
   | succ j ih =>
    obtain ⟨qslots,qtail,qmode,returned,coeff,guardLip,scoreLip,margins⟩ := tests j ih.2
    have bill := prefix_forcing_budget H D (P j) τ w (Q j) (R j)
      Lu Fmode dstream Lret hLu hmode hstream hret ih.2 qslots qtail qmode returned
    have hmismatch : IntervalIntegrable (mismatch j) volume 0 H := bill.1
    have budget := bill.2
    let Δ := Lu*dstream+Γ*δ j
    have hΔ : 0 ≤ Δ := add_nonneg (mul_nonneg hLu hstream) (mul_nonneg hΓ (hδ j))
    have herr_eq : 2*(d0+b+Δ)*Real.exp (2*L*H)=err j := by
      dsimp [Δ,δ,err,z,A]; ring
    have state := prescribed_bound H D (P j).history (R j) d0 b L Δ (r j)
      hd0 hb hL hΔ (start j) driver (mismatch j) hmismatch (by
        intro t
        have hp := mul_le_mul_of_nonneg_left ih.1 hΓ
        dsimp [Δ]
        linarith [budget t]) coeff (by rw [herr_eq]; exact close j)
    rw [herr_eq] at state
    have reads := physical_read_errors H D (P j).history (R j) hg hs state guardLip scoreLip
    have outcomes (c : Bool) := protected_clock
      ((D.flow.schedule (P j).history c).search ((P j).count c)) (w c ((P j).count c))
      (prefix_release_nonneg (P j) c)
      (hδ j) (herr j) hg hs ((prefix_release_error (P j) τ c).trans ih.1)
      (reads c) (margins c)
    have accepted (c : Bool) (i : Fin N)
        (hi : ((D.flow.schedule (P j).history c).search ((P j).count c)).event=
          some ((P j).nextValue,i)) :
        i=w c ((P j).count c) ∧
          |(P j).nextValue-τ c ((P j).count c)| ≤ C j c*(δ j+err j) := by
      rcases outcomes c with hn | ⟨t,ht,herrt⟩
      · rw [hi] at hn; cases hn.2
      · have hpair := Option.some.inj (hi.symm.trans ht)
        have ht' : (P j).nextValue=t := congrArg Prod.fst hpair
        exact ⟨congrArg Prod.snd hpair,by simpa only [ht'] using herrt⟩
    have hstep : P (j+1)=(P j).step := by
      change (CoupledPrefix.step^[j+1]) D.flow.initial =
        ((CoupledPrefix.step^[j]) D.flow.initial).step
      exact Function.iterate_succ_apply' _ _ _
    rw [hstep]
    refine ⟨?_,prefix_step_labels (P j) w ih.2 (fun c i hi ↦ (accepted c i hi).1)⟩
    have bill := prefix_step_bill (P j) τ (fun c ↦ C j c*(δ j+err j))
      (fun c ↦ mul_nonneg (hC j c) (add_nonneg (hδ j) (herr j)))
      (fun c i hi ↦ (accepted c i hi).2)
    have hsum : (∑ c, C j c*(δ j+err j)) ≤ event j*(δ j+err j) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hgroup j) (add_nonneg (hδ j) (herr j))
    calc
      prefixTimeError (P j).step τ ≤ δ j+event j*(δ j+err j) := by linarith
      _ = δ (j+1) := by dsimp [δ,err,K]; simp only [timeCoefficient]; ring
  refine ⟨prefixes, ?_⟩
  obtain ⟨j,hj,hcap,ht,hnone⟩ := coupled_termination D.flow.initial
  have hrecords : ∀ c, ((P j).history c).val =
      nativeActionHistory (D.flow.schedule (P j).history c) := by
    intro c
    exact ((P j).records_eq c).trans (nativePrefixHistory_complete _ _ (hnone c))
  have heq : (P j).history = D.coupledHistory :=
    coupled_history_unique D.flow _ _ hrecords (physical_coupled_history_spec D)
  refine ⟨j,hj,hcap,heq,(prefixes j).1,(prefixes j).2,?_,?_,?_⟩
  · have hfalse := coupled_count_bound (P j) false
    have htrue := coupled_count_bound (P j) true
    simp only [Fintype.sum_bool]
    change (P j).count false ≤ ⌊(H : ℝ)/G.pause false⌋₊+1 at hfalse
    change (P j).count true ≤ ⌊(H : ℝ)/G.pause true⌋₊+1 at htrue
    omega
  · intro c k hk
    exact (prefix_expiry_error (P j) τ c k hk).trans (prefixes j).1
  obtain ⟨qslots,qtail,qmode,returned,coeff,guardLip,scoreLip,margins⟩ :=
    tests j (prefixes j).2
  have bill := prefix_forcing_budget H D (P j) τ w (Q j) (R j)
    Lu Fmode dstream Lret hLu hmode hstream hret (prefixes j).2 qslots qtail qmode returned
  have hmismatch : IntervalIntegrable (mismatch j) volume 0 H := bill.1
  have budget := bill.2
  let Δ := Lu*dstream+Γ*δ j
  have hΔ : 0 ≤ Δ := add_nonneg (mul_nonneg hLu hstream) (mul_nonneg hΓ (hδ j))
  have herr_eq : 2*(d0+b+Δ)*Real.exp (2*L*H)=err j := by
    dsimp [Δ,δ,err,z,A]; ring
  have bound := prescribed_bound H D (P j).history (R j) d0 b L Δ (r j)
    hd0 hb hL hΔ (start j) driver (mismatch j) hmismatch (by
      intro t
      have hp := mul_le_mul_of_nonneg_left (prefixes j).1 hΓ
      dsimp [Δ]
      linarith [budget t]) coeff
    (by rw [herr_eq]; exact close j)
  rw [herr_eq] at bound
  have reads := physical_read_errors H D (P j).history (R j) hg hs bound guardLip scoreLip
  have terminal : ∀ c, C j c=0 := by
    intro c
    have out := protected_clock
      ((D.flow.schedule (P j).history c).search ((P j).count c)) (w c ((P j).count c))
      (prefix_release_nonneg (P j) c)
      (hδ j) (herr j) hg hs ((prefix_release_error (P j) τ c).trans (prefixes j).1)
      (reads c) (margins c)
    rcases out with h | ⟨t,hit,_⟩
    · exact h.1
    · rw [hnone c] at hit
      cases hit
  refine ⟨?_,terminal⟩
  rw [heq] at bound
  intro t
  have he : G.state t=D.response D.coupledHistory t := by
    exact (physicalGlobal_state_eq G H t t.property).trans
      (Set.IccExtend_val H.coe_nonneg _ t)
  rw [he]
  exact bound t

end
end MindFormal.ResponsiveConsequences
