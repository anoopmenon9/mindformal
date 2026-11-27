import MindFormal.Chapters.Ch06.ResponsiveConsequences.ReferenceCompletion
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.ResponsiveConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- SR13 completed on the original physical run. All prefix state, input,
mode, root, release, expiry and label bounds are derived by the causal
induction. Numerical qualification/earlier/rival tests on completed reference
prefixes identify the terminal comparison with its own native zero-driver
run; neither terminal native consistency nor final discrepancy is a premise. -/
theorem native_completed {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
    (H : ℝ≥0) (G : PhysicalGlobalData N n T Λ)
    (τ : Bool → ℕ → ℝ) (w : Bool → ℕ → Fin N)
    (referenceStart : PhysicalState N n T Λ) (Q : ℕ → ClockHistories N)
    (d0 b L Lu dstream Fmode Lret : ℝ)
    (hd0 : 0 ≤ d0) (hb : 0 ≤ b) (hL : 0 ≤ L) (hLu : 0 ≤ Lu)
    (hstream : 0 ≤ dstream) (hmode : 0 ≤ Fmode) (hret : 0 ≤ Lret)
    (r : ℕ → ℝ) (Lg Ls : ℝ) (hg : 0 ≤ Lg) (hs : 0 ≤ Ls)
    (event : ℕ → ℝ) (C : ℕ → Bool → ℝ)
    (hC : ∀ j c, 0 ≤ C j c) (hgroup : ∀ j, ∑ c, C j c ≤ event j)
    (start : ‖G.start.val-referenceStart.val‖ ≤ d0)
    (driver : ∀ t : HorizonTime (H : ℝ), ‖G.driver ⟨t,t.property.1⟩‖ ≤ b) :
    let Z : PhysicalGlobalData N n T Λ :=
      {G with
        start := referenceStart
        driver := 0
        driver_zero := rfl
        driver_trace := fun _ _ _ ↦ rfl}
    let R := fun j ↦ prefix_reference Z H (Q j)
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
      (∀ c k, (P j).count c ≤ k → (Q j c).val.val k=emptyActionSlot (Fin N)) ∧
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
    (∀ j, (∀ c k, k < (P j).count c →
      (((P j).history c).val.val k).2=Sum.inl (w c k)) →
      ∀ c k, k < (P j).count c →
      let rbar := if k=0 then 0 else τ c (k-1)+G.pause c
      let g := fun t ↦ G.reads.guards c ((R j).realPath t)
      let f := fun t ↦ G.reads.scores c ((R j).realPath t)
      rbar ≤ τ c k ∧ τ c k ≤ H ∧ 0 ≤ g (τ c k) (w c k) ∧
      (∀ t, rbar ≤ t → t < τ c k → ∀ i, g t i < 0) ∧
      (∀ i, i ≠ w c k → 0 ≤ g (τ c k) i → f (τ c k) i < f (τ c k) (w c k))) →
    ∃ j, 0 < j ∧ j ≤ D.flow.initial.budget+1 ∧
      (P j).history=D.coupledHistory ∧ Q j=(Z.toFinite H).coupledHistory ∧
      prefixTimeError (P j) τ ≤ δ j ∧
      (∀ c k, k < (P j).count c →
        (((P j).history c).val.val k).2=Sum.inl (w c k)) ∧
      (∑ c : Bool, (P j).count c) ≤
        2+⌊(H:ℝ)/G.pause false⌋₊+⌊(H:ℝ)/G.pause true⌋₊ ∧
      (∀ c k, k < (P j).count c →
        |((((P j).history c).val.val k).1+G.pause c)-(τ c k+G.pause c)| ≤ δ j) ∧
      (∀ t ∈ Icc (0:ℝ) H, ‖G.state t-Z.state t‖ ≤ err j ∧
        ‖G.state t-Z.state t‖ < r j) := by
  intro Z R D P A Γ z K δ err mismatch close tests past
  have converted (j) (labels : ∀ c k, k < (P j).count c →
      (((P j).history c).val.val k).2=Sum.inl (w c k)) := tests j labels
  have inductionResult := native_prefix_recursion H G τ w R Q d0 b L Lu dstream Fmode Lret
    hd0 hb hL hLu hstream hmode hret r Lg Ls hg hs event C hC hgroup
    (fun _ ↦ start) driver close (by
      intro j labels
      obtain ⟨slots,tail,mode,returned,coeff,gl,sl,margin⟩ := converted j labels
      exact ⟨slots,fun c k hk ↦ congrArg Prod.snd (tail c k hk),
        mode,returned,coeff,gl,sl,margin⟩)
  obtain ⟨j,hj,hcap,history,time,labels,count,expiry,state,terminal⟩ := inductionResult.2
  obtain ⟨slots,tail,_,_,_,_,_,margin⟩ := converted j labels
  have absent (c) : ∀ t ∈ Icc
      (if (P j).count c=0 then 0 else τ c ((P j).count c-1)+G.pause c) H, ∀ i,
      G.reads.guards c ((R j).realPath t) i < 0 := by
    have hzero := terminal c
    rcases margin c with hn | hre | htr
    · intro t ht i
      have hr : referenceRelease D.flow τ c ((P j).count c)=
          (if (P j).count c=0 then 0 else τ c ((P j).count c-1)+G.pause c) := by
        cases hc : (P j).count c <;> simp [referenceRelease] ; rfl
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
      have he : ∀ k, 0 ≤ event k := fun k ↦
        (Finset.sum_nonneg fun c _ ↦ hC k c).trans (hgroup k)
      have hK : ∀ k, 0 ≤ K k := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih => change 0 ≤ (1+event k*(1+A*Γ))*K k+event k*A
                       have hk := he k
                       positivity
      have hz : 0 ≤ z := by dsimp [z]; positivity
      have hδ : 0 ≤ δ j := mul_nonneg (hK j) hz
      have herr : 0 ≤ err j := by
        change 0 ≤ A*(1+Γ*K j)*z
        exact mul_nonneg (mul_nonneg hA (by nlinarith [mul_nonneg hΓ (hK j)])) hz
      have hr0 : 0 ≤ referenceRelease D.flow τ c ((P j).count c) := by
        cases hc : (P j).count c with
        | zero => simp [referenceRelease]
        | succ k =>
          have hslot := slots c k (by omega)
          have htau := (Q j c).property.1 k (w c k) (by rw [hslot])
          rw [hslot] at htau
          change 0 ≤ τ c k+G.pause c
          exact add_nonneg htau (G.pause_pos c).le
      have ht0 : 0 ≤ t := by rw [hr] at hr0; exact hr0.trans ht.1
      have hh := hn.2 t ⟨max_le ht0 (by rw [hr]; linarith [ht.1]),ht.2⟩ i
      exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hg herr)) hh
    · rw [hzero] at hre
      norm_num at hre
    · obtain ⟨m,hm,hCeq,_⟩ := htr
      rw [hzero] at hCeq
      have hp : 0 ≤ 2*Lg/m := by positivity
      linarith
  have complete := prefix_reference_native Z H (Q j) (P j).count τ w slots tail
    (past j labels) absent
  have zsame : ({Z with
      driver := 0
      driver_zero := rfl
      driver_trace := fun _ _ _ ↦ rfl} : PhysicalGlobalData N n T Λ)=Z := rfl
  rw [zsame] at complete
  refine ⟨j,hj,hcap,history,complete.1,time,labels,count,expiry,?_⟩
  intro t ht
  have hh := state ⟨t,ht⟩
  have href : (R j).path ⟨t,ht⟩=Z.state t := by
    rw [← Set.IccExtend_val H.property (R j).path ⟨t,ht⟩]
    exact complete.2 t ht
  simpa only [href] using hh

end
end MindFormal.ResponsiveConsequences
