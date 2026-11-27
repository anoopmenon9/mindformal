import MindFormal.Chapters.Ch11.PageReductions.RolePreparedCertificate
import MindFormal.Example.PageReductions.SplicedCalendar
import MindFormal.Example.PageReductions.RoleFreshInput
set_option linter.style.header false

/-! TR3's complete calendar realization. All targets, stopping clocks,
strict-past worlds, novel timing, and address-copy holds are constructed.
Only the source's original numerical coefficient tests remain conditional. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page Filter
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N K J : ℕ}

set_option maxHeartbeats 600000 in
-- Elaboration must unfold the constructed world and its native state adapters.
theorem role_calendar_certificate (P : Parameters N)
    (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H h hc a0 h0 l blank : ℝ≥0)
    (ha0 : 0 < a0) (hh0 : 0 < h0) (hh : 0 < h) (hhc : 0 < hc)
    (hH : a0 + h0 + (l + blank) + h + hc ≤ H)
    (oldStart oldEnd : Fin K → ℝ) (oldValue : Fin K → Fin N → ℝ)
    (newStart newEnd : Fin J → ℝ) (newValue : Fin J → Fin N → ℝ)
    (ho0 : ∀ k, 0 ≤ oldStart k) (hon : ∀ k, 0 ≤ newStart k)
    (hoo : ∀ k, oldStart k ≤ oldEnd k) (hno : ∀ k, newStart k ≤ newEnd k)
    (hoe : ∀ k, oldEnd k ≤ a0) (hne : ∀ k, newEnd k ≤ l)
    (hod : Pairwise fun k j ↦ Disjoint (Ioc (oldStart k) (oldEnd k)) (Ioc (oldStart j) (oldEnd j)))
    (hnd : Pairwise fun k j ↦ Disjoint (Ioc (newStart k) (newEnd k)) (Ioc (newStart j) (newEnd j)))
    (hsat : P.saturated = false) (hres : P.residue = 0) (cue right : Fin N)
    (hrcue : right ≠ cue) (hright : P.outputs right = true)
    (hwrong : ∀ i, P.outputs i = true → i ≠ right → i ≠ cue)
    (address : Fin N → Fin N) (F : Finset (Fin N)) (f : Fin N) (hf : f ∈ F)
    {U X K0 K1 K2 M bx bw bqx bqw bc bwc b0 sx sw : ℝ}
    (hU : 0 ≤ U)
    (hold : ∀ k i, 0 ≤ oldValue k i ∧ oldValue k i ≤ U)
    (hnew : ∀ k i, 0 ≤ newValue k i ∧ newValue k i ≤ U)
    (hfresh : ∀ k i, i ∈ F → oldValue k i = 0)
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hM : 0 ≤ M)
    (hbx : 0 < bx) (hbw : 0 < bw) (hbqx : 0 < bqx) (hbqw : 0 < bqw)
    (hbc : 0 < bc) (hbwc : 0 < bwc) (hb0 : 0 < b0)
    (hnx : ∀ i, P.noise (.inr (.inl i)) = sx)
    (hnw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (hn : ∀ i ∈ F, ∀ j ∈ F, ∀ c,
      P.noise (ContentPermutation.coord (Equiv.swap i j) c) = P.noise c)
    (hs : ∀ i ∈ F, ∀ j ∈ F, ∀ c,
      P.source (ContentPermutation.coord (Equiv.swap i j) c) = P.source c)
    (hshared : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F,
      P.source (.inl (i, j)) = P.source (.inl (i, k)))
    (hX : 1 - P.activity.g + 2 * (bx + bqx + bc) < X) (hatt : X < P.attention) :
    let W0 := Calendar.world P B oldStart oldEnd oldValue (fun k i ↦ (hold k i).1)
    let E0 := experimentWorld P B hB H W0
    let τ0 := Preparation.preparationTime E0 f a0 h0
    let hτ0 := Preparation.preparationTime_stopping E0 f a0 h0
    let holdMax : ∀ k i, 0 ≤ oldValue k i ∧ oldValue k i ≤ max P.activity.σ U :=
      fun k i ↦ ⟨(hold k i).1,(hold k i).2.trans (le_max_right _ _)⟩
    let hnewMax : ∀ k i, 0 ≤ newValue k i ∧ newValue k i ≤ max P.activity.σ U :=
      fun k i ↦ ⟨(hnew k i).1,(hnew k i).2.trans (le_max_right _ _)⟩
    let W := Role.delayedWorld P B τ0 hτ0 oldStart oldEnd oldValue newStart newEnd newValue
      (l+blank) cue address (max P.activity.σ U) (le_max_left _ _) holdMax hnewMax
    let T := fun ω ↦ τ0 ω+(l+blank)
    let a := fun ω ↦ τ0 ω+l
    let cap := a0+h0+(l+blank)
    let cut := fun ω ↦ pulseCut (Role.splice oldStart newStart (τ0 ω)) (Role.splice oldEnd newEnd
      (τ0 ω))
    let inputJump := pulseJump (Sum.elim oldValue newValue)
    let targetJump := pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (Sum.elim
      oldValue newValue k))
    ∀ (_hclose : ∀ ω, ∀ t ∈ Icc (0:ℝ) (T ω), ∀ i j, firstOrderMatrix P (cut ω) inputJump
      targetJump i j t+
      linkError P U X K0 (jumpVariation (cut ω) targetJump (T ω)) bx bw (T ω) < K0)
    (_hrow : ∀ ω, ∀ i, ∑ j, |firstOrderMatrix P (cut ω) inputJump targetJump i j (T ω)| ≤ M)
    (_hL : Query.rate N P.activity.σ M < 1)
    (_hqclose : K0+P.gain*h*Query.force P P.activity.σ X K1+bqw < K1)
    (_ha : ∀ ω, ((a ω):ℝ) ≤ (T ω)-P.pause false)
    (_hLc : Query.blankRate P K0 < 1)
    (_hready : ∀ ω, ∀ t ∈ Icc (((T ω):ℝ)-P.pause false) (T ω),
      Query.blankError P X K0 (2*bx) (t-(a ω)) < P.action)
    (_hleft : ∀ ω, ∀ i, P.outputs i = true → i ≠ right →
      max (firstOrderMatrix P (cut ω) inputJump targetJump i cue (T
        ω)/(4*P.activity.σ)-P.activity.g) 0+
        M*Query.rate N P.activity.σ M/(2*P.activity.σ)+
        Query.pathPrice P X
          (Query.relationError P X K1 (linkError P U X K0 (jumpVariation (cut ω) targetJump (T
            ω)) bx bw (T ω)) bqw h)
          M bqx (Query.blankError P X K0 (2*bx) ((T ω)-(a ω))) < P.action)
    (_hr : ∀ ω, P.action < firstOrderMatrix P (cut ω) inputJump targetJump right cue (T
      ω)/(4*P.activity.σ)-
      P.activity.g-Query.fixedPrice P M-
      Query.latePrice P X
        (Query.relationError P X K1 (linkError P U X K0 (jumpVariation (cut ω) targetJump (T ω))
          bx bw (T ω)) bqw h)
        M bqx h)
    (_hcclose : K1+P.gain*hc*Query.force P P.activity.σ X K2+bwc < K2)
    (_hv : N*K2*X < P.activity.σ) (_hA : 0 < Query.copyTarget P K2 X)
    (_hmargin : P.awareness < Query.copyTarget P K2 X*(1-Real.exp (-P.activity.ν*hc))-4*bc)
    (_hpreClose : ∀ t ∈ Icc (0:ℝ) (a0+h0), ∀ i j,
      firstOrderMatrix P (pulseCut oldStart oldEnd) (pulseJump oldValue)
          (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (oldValue k))) i j t+
        linkError P U X K0
          (jumpVariation (pulseCut oldStart oldEnd)
            (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (oldValue k))) (a0+h0))
          bx bw (a0+h0) < K0) ,
    let E := experimentWorld P B hB H W
    let τ0 := Preparation.preparationTime (experimentWorld P B hB H W0) f a0 h0
    let v := Preparation.driftPrice P (Preparation.freshCeiling P K0 X bx) K0 X
    ∃ A : Set Ω, MeasurableSet A ∧
      1-min 1 (min 1 (tubePrice N sx sw bx bw cap)+
        min 1 (tubePrice N sx sw bqx bqw h)+min 1 (tubePrice N sx sw bc bwc hc)+
        2*Real.exp (-(b0^2/(2*sw^2*a0)))+
        2*Preparation.normalCDF ((b0+v*a0+v*h0)/(sw*Real.sqrt h0))-1) ≤ B.μ.real A ∧
      ∀ᵐ ω ∂B.μ, ω ∈ A →
        τ0 ω ≤ T ω ∧
        (∀ i ∈ F, ∀ j ∈ F, mindRelation ((E.supportHistory ω).state (τ0 ω)) i j = 0) ∧
        ∃ n : ℕ, ∃ τ : ℝ,
          τ ∈ Icc ((T ω):ℝ) ((T ω)+h) ∧ E.supportRecord H false n ω = (τ,Sum.inl right) ∧
          (∀ m s i, E.supportRecord H false m ω = (s,Sum.inl i) → ((T ω):ℝ) ≤ s → τ ≤ s) ∧
          P.awareness < mindActivity ((E.supportHistory ω).state (τ+hc)) (address right) := by
  dsimp only
  intro hclose hrow hL hqclose ha hLc hready hleft hr hcclose hv hA hmargin hpreClose
  let W0 := Calendar.world P B oldStart oldEnd oldValue (fun k i ↦ (hold k i).1)
  let E0 := experimentWorld P B hB H W0
  let τ0 := Preparation.preparationTime E0 f a0 h0
  let hτ0 := Preparation.preparationTime_stopping E0 f a0 h0
  let holdMax : ∀ k i, 0 ≤ oldValue k i ∧ oldValue k i ≤ max P.activity.σ U :=
    fun k i ↦ ⟨(hold k i).1,(hold k i).2.trans (le_max_right _ _)⟩
  let hnewMax : ∀ k i, 0 ≤ newValue k i ∧ newValue k i ≤ max P.activity.σ U :=
    fun k i ↦ ⟨(hnew k i).1,(hnew k i).2.trans (le_max_right _ _)⟩
  let W := Role.delayedWorld P B τ0 hτ0 oldStart oldEnd oldValue newStart newEnd newValue
      (l+blank) cue address (max P.activity.σ U) (le_max_left _ _) holdMax hnewMax
  let T := fun ω ↦ τ0 ω+(l+blank)
  let a := fun ω ↦ τ0 ω+l
  let cap := a0+h0+(l+blank)
  let cut := fun ω ↦ pulseCut (Role.splice oldStart newStart (τ0 ω)) (Role.splice oldEnd newEnd
    (τ0 ω))
  let inputJump := pulseJump (Sum.elim oldValue newValue)
  let targetJump := pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (Sum.elim
    oldValue newValue k))
  have hτbounds := Preparation.preparationTime_bounds E0 f a0 h0
  have hcap : 0 < cap := by dsimp [cap]; positivity
  have hTc : ∀ ω, T ω ≤ cap := fun ω ↦ add_le_add (hτbounds ω).2 le_rfl
  have hT := Roles.stopping_add_delay B τ0 hτ0 (l+blank)
  have hab := fun ω ↦ Role.splice_order oldStart oldEnd newStart newEnd (τ0 ω) hoo hno
  have hdis := fun ω ↦ Role.splice_disjoint oldStart oldEnd newStart newEnd (τ0 ω) hod hnd
    (fun k ↦ (hoe k).trans (by exact_mod_cast (hτbounds ω).1)) hon
  have hcut : ∀ ω k, 0 ≤ cut ω k := by
    intro ω k
    unfold cut pulseCut
    split_ifs
    · exact (Role.splice_nonneg oldStart newStart (τ0 ω).coe_nonneg ho0 hon k.1).trans (hab ω k.1)
    · exact Role.splice_nonneg oldStart newStart (τ0 ω).coe_nonneg ho0 hon k.1
  have hvals : ∀ k i, 0 ≤ Sum.elim oldValue newValue k i ∧ Sum.elim oldValue newValue k i ≤ U := by
    intro k i
    cases k with
    | inl k => exact hold k i
    | inr k => exact hnew k i
  have hworld : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0:ℝ) (T ω) →
      ∀ hist, ChronologicalHistory hist → strictPastInput W.world s hist ω = stepSignal (cut ω)
        inputJump s := by
    exact Eventually.of_forall fun ω ↦ Eventually.of_forall fun s ht hist _ ↦
      Role.delayed_training P B τ0 hτ0 oldStart oldEnd oldValue newStart newEnd newValue
        (l+blank) cue address (max P.activity.σ U) (le_max_left _ _) holdMax hnewMax hoo hno hod hnd
        (fun ω k ↦ (hoe k).trans (by exact_mod_cast (hτbounds ω).1)) hon s hist ω ht.2
  apply role_prepared_certificate P B hB H h hc cap T a hT hcap hTc hh hhc hH
    W cut inputJump targetJump hcut hsat hres cue right hrcue hright hwrong
    hU hK0 hK1 hK2 hM hbx hbw hbqx hbqw hbc hbwc hnx hnw hX hatt
    (fun ω s _ i ↦ pulse_bounds _ _ _ hU (hab ω) (hdis ω) hvals s i)
    (fun ω s _ i ↦ congrFun (pulse_model _ _ _ P.activity.g_pos.le (hab ω) (hdis ω) s) i)
    hworld _ _ hclose hrow hL hqclose ha hLc hready hleft hr address _ hcclose hv hA hmargin
    W0 a0 h0 ha0 hh0 (le_add_of_nonneg_right (show (0:ℝ≥0) ≤ l+blank from zero_le))
    (pulseCut oldStart oldEnd) (pulseJump oldValue)
    (pulseJump (fun k ↦ normalizedTarget P.activity.σ P.activity.g (oldValue k)))
    (by
      intro k
      unfold pulseCut
      split_ifs
      · exact (ho0 k.1).trans (hoo k.1)
      · exact ho0 k.1)
    F f hf hb0 hn hs hshared
    (fun s _ i ↦ pulse_bounds _ _ _ hU hoo hod hold s i)
    (fun s _ i ↦ congrFun (pulse_model _ _ _ P.activity.g_pos.le hoo hod s) i)
    (Eventually.of_forall fun ω ↦ Eventually.of_forall fun s _ hist _ ↦
      Calendar.world_read P B oldStart oldEnd oldValue (fun k i ↦ (hold k i).1) hoo hod s hist ω)
    _ hpreClose _ (fun ω ↦ le_add_of_nonneg_right (show (0:ℝ≥0) ≤ l+blank from zero_le))
  · exact Eventually.of_forall fun ω s ht hist _ ↦ by
      rw [Role.delayed_loading P B τ0 hτ0 oldStart oldEnd oldValue newStart newEnd newValue
        (l+blank) cue address (max P.activity.σ U) (le_max_left _ _) holdMax hnewMax hno hnd s
          hist ω
        (by have ht1 : (τ0 ω:ℝ)+l < s := ht.1; linarith [l.coe_nonneg]) ht.2]
      exact pulse_zero _ _ _ hno (by
        intro k hk
        have he := hne k
        have ht1 : (τ0 ω:ℝ)+l < s := ht.1
        linarith [hk.2])
  · exact Eventually.of_forall fun ω s ht hist _ ↦
      ⟨fun i ↦ Role.delayed_query_bound P B τ0 hτ0 oldStart oldEnd oldValue newStart newEnd newValue
        (l+blank) cue address (max P.activity.σ U) (le_max_left _ _) holdMax hnewMax
          (l+blank).coe_nonneg s hist ω ht.1 i,
       fun hbefore ↦ Role.delayed_cue P B τ0 hτ0 oldStart oldEnd oldValue newStart newEnd newValue
        (l+blank) cue address (max P.activity.σ U) (le_max_left _ _) holdMax hnewMax
          (l+blank).coe_nonneg s hist ω ht.1 hbefore⟩
  · exact Eventually.of_forall fun ω hist hhist n t role hn ht hfirst s hs ↦
      Role.delayed_copy P B τ0 hτ0 oldStart oldEnd oldValue newStart newEnd newValue
        (l+blank) cue address (max P.activity.σ U) (le_max_left _ _) holdMax hnewMax
          (l+blank).coe_nonneg hist ω hhist hn ht hs.1 hfirst
  · exact Eventually.of_forall fun ω s _ hist _ i hi ↦ by
      rw [Calendar.world_read P B oldStart oldEnd oldValue (fun k i ↦ (hold k i).1) hoo hod s
        hist ω,
        pulse_steps _ _ _ hoo]
      simp only [hfresh _ i hi,ite_self,Finset.sum_const_zero]
  · exact Eventually.of_forall fun ω s ht hist hist' _ _ ↦
      Role.delayed_prefix P B τ0 hτ0 oldStart oldEnd oldValue newStart newEnd newValue
        (l+blank) cue address (max P.activity.σ U) (le_max_left _ _) holdMax hnewMax s hist hist'
          ω ht.2.le

end
end MindFormal.PageReductions.Flat
