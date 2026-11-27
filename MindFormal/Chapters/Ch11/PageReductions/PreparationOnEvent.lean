import MindFormal.Chapters.Ch11.PageReductions.FlatCertificate
import MindFormal.Chapters.Ch11.PageReductions.FreshBounds
import MindFormal.Example.PageReductions.PreparationIncrement
import MindFormal.Example.PageReductions.ZeroPreparation
import MindFormal.Example.PageReductions.ZeroReturnBill
set_option linter.style.header false

/-! TR3 R3 on the original admitted experiment: the full writer, fresh
activity, whole mutual block and finite readiness bill. This composition lemma retains an already
  billed event; the final
constructor discharges its tube premise, so readiness charges it only once. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory ContentPermutation Filter Page
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

theorem readiness_on_event (P : Flat.Parameters N)
    (B : EquationGround Ω (Flat.Coord N)) (hB : CompletedEquationGround B)
    (H a h : ℝ≥0) (ha : 0 < a) (hh : 0 < h) (hH : a + h ≤ H)
    (W : ConstructedWorld (Flat.mind P) B) {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k)
    (hsat : P.saturated = false) (hres : P.residue = 0)
    (F : Finset (Fin N)) (f : Fin N) (hf : f ∈ F)
    {U X K0 bx bw b0 sw : ℝ} (hU : 0 ≤ U) (hK : 0 ≤ K0)
    (hbx : 0 < bx) (hb0 : 0 < b0)
    (hnw : ∀ i j, P.noise (.inl (i, j)) = sw)
    (hn : ∀ i ∈ F, ∀ j ∈ F, ∀ c, P.noise (coord (Equiv.swap i j) c) = P.noise c)
    (hs : ∀ i ∈ F, ∀ j ∈ F, ∀ c, P.source (coord (Equiv.swap i j) c) = P.source c)
    (hshared : ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F,
      P.source (.inl (i, j)) = P.source (.inl (i, k)))
    (hX : 1 - P.activity.g + 2 * bx < X) (hbar : X < P.attention)
    (hu : ∀ s ∈ Icc (0 : ℝ) (a + h), ∀ i,
      0 ≤ stepSignal cut inputJump s i ∧ stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc (0 : ℝ) (a + h), ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hworld : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) (a + h) →
      ∀ hist, ChronologicalHistory hist → strictPastInput W.world s hist ω =
        stepSignal cut inputJump s)
    (hfresh : ∀ᵐ ω ∂B.μ, ∀ s ∈ Icc (0 : ℝ) (a + h), ∀ hist,
      ChronologicalHistory hist → ∀ i ∈ F, strictPastInput W.world s hist ω i = 0)
    (hclose : ∀ t ∈ Icc (0 : ℝ) (a + h), ∀ i j,
      Flat.firstOrderMatrix P cut inputJump targetJump i j t + Flat.linkError P U X K0
        (jumpVariation cut targetJump (a + h)) bx bw (a + h) < K0)
    (A : Set Ω) (hA : MeasurableSet A) {e : ℝ} (hp : 1 - e ≤ B.μ.real A)
    (hnoise : ∀ᵐ ω ∂B.μ, ω ∈ A →
      (∀ s ∈ Icc (0 : ℝ) (a + h), ∀ i,
        |((Flat.experimentWorld P B hB H W).supportHistory ω).driver s.toNNReal (.inr (.inl i))|
          ≤ bx) ∧
      (∀ s ∈ Icc (0 : ℝ) (a + h), ∀ i j,
        |((Flat.experimentWorld P B hB H W).supportHistory ω).driver s.toNNReal (.inl (i, j))| ≤
          bw)) :
    let E := Flat.experimentWorld P B hB H W
    let d := freshCeiling P K0 X bx
    let v := driftPrice P d K0 X
    ∃ C : Set Ω, MeasurableSet C ∧ C ⊆ A ∧
      1-min 1 (e+
        2*Real.exp (-(b0^2/(2*sw^2*a)))+
        2*normalCDF ((b0+v*a+v*h)/(sw*Real.sqrt h))-1) ≤ B.μ.real C ∧
      ∀ᵐ ω ∂B.μ, ω ∈ C → ∀ i ∈ F, ∀ j ∈ F,
        mindRelation ((E.supportHistory ω).state (preparationTime E f a h ω)) i j = 0 := by
  let E := Flat.experimentWorld P B hB H W
  let d := freshCeiling P K0 X bx
  let v := driftPrice P d K0 X
  have := B.probability
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hσ := P.activity.σ_pos
  have hg := P.gain_pos
  have hd : 0 ≤ d := by unfold d freshCeiling; positivity
  have hv : 0 ≤ v := by
    have hβ := P.β_pos.le
    have hε : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
    unfold v driftPrice
    positivity
  have hsw : 0 < sw := by simpa only [hnw] using P.noise_pos (.inl (f,f))
  have hcap := Flat.prefix_certificate P B hB H W (a+h) cut inputJump targetJump hc
    hsat hres hU hbx.le hK hX hbar hu hmodel hworld hclose
  have hin : ∀ᵐ ω ∂B.μ, ∀ t ∈ Icc (0:ℝ) (a+h), ∀ i ∈ F,
      (E.supportHistory ω).input t i = 0 := by
    filter_upwards [hfresh,physicalBrownian_good_ae E.own.data.toPhysicalNoiseData]
      with ω hu hg t ht i hi
    rw [Flat.input_from_native_history P B hB H W ω hg (a+h) t ht]
    exact hu t ht _ (((E.supportHistory ω).toFinite (a+h)).coupledHistory false).property i hi
  have hmove : ∀ᵐ ω ∂B.μ, ω ∈ A →
      |scalar E f a ω-sw*B.brownian (P.source (.inl (f,f))) a ω| ≤ v*a ∧
      ∀ t ≤ h, |scalar E f (a+t) ω-scalar E f a ω-
        sw*(B.brownian (P.source (.inl (f,f))) (a+t) ω-
          B.brownian (P.source (.inl (f,f))) a ω)| ≤ v*t := by
    filter_upwards [hnoise,hcap,hin,own_relation_driver P B hB H W f]
      with ω hn hc hi hw hω
    obtain ⟨hx,hw'⟩ := hn hω
    have hcaps := Flat.activity_trace_caps P B hB H W ω hbx.le hX.le hx
    have hq := Flat.quiet_pulse P B hB H W ω hbx.le hX.le hbar hx
    have hW := fun t ht i j ↦ (hc hx hw' t ht).1 i j |>.le
    have hfresh' := fresh_bounds P hres B hB H W ω hK hbx.le hX.le hbar f
      (fun t ht ↦ hi t ht f hf) hx hW
    let R := E.supportHistory ω
    change ∀ t ≤ H, R.driver t (.inl (f,f)) =
      P.noise (.inl (f,f))*B.brownian (P.source (.inl (f,f))) t ω at hw
    have hinc {b t : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) (ht : t ≤ a+h) :
        |mindRelation (R.state t) f f-mindRelation (R.state b) f f-
          (R.driver t.toNNReal (.inl (f,f))-R.driver b.toNNReal (.inl (f,f)))| ≤ v*(t-b) :=
      fresh_increment P hsat R rfl hb hbt f
        (fun s hs i ↦ (hcaps s ⟨hb.trans hs.1,hs.2.trans ht⟩ i).1.2)
        (fun s hs ↦ hW s ⟨hb.trans hs.1,hs.2.trans ht⟩)
        (fun s hs ↦ (hfresh' s ⟨hb.trans hs.1,hs.2.trans ht⟩).1)
        (fun s hs ↦ (hfresh' s ⟨hb.trans hs.1,hs.2.trans ht⟩).2)
        (fun s hs ↦ hi s ⟨hb.trans hs.1.le,hs.2.trans ht⟩ f hf)
        (fun s hs ↦ hq s ⟨hb.trans hs.1.le,hs.2.trans ht⟩)
    have hz : R.state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
    constructor
    · have he := hinc (b := 0) (t := a) le_rfl a.coe_nonneg (le_add_of_nonneg_right h.coe_nonneg)
      simpa only
        [scalar,Real.toNNReal_coe,Real.toNNReal_zero,hz,mindRelation,Pi.zero_apply,sub_zero,
        R.driver_zero,hw a ((le_self_add : a ≤ a+h).trans hH),hnw] using he
    · intro t ht
      have htH : a+t ≤ H := (add_le_add le_rfl ht).trans hH
      have he := hinc (b := a) (t := a+t) a.coe_nonneg (le_add_of_nonneg_right t.coe_nonneg)
        (by exact_mod_cast add_le_add le_rfl ht)
      simp only [← NNReal.coe_add,Real.toNNReal_coe,hw (a+t) htH,
        hw a ((le_self_add : a ≤ a+h).trans hH),hnw] at he
      simp only [NNReal.coe_add,add_sub_cancel_left] at he
      simpa only [scalar,R,mul_sub,NNReal.coe_add] using he
  let hit := {ω | ∃ t ≤ a+h, a ≤ t ∧ scalar E f t ω = 0}
  have hmhit : MeasurableSet hit := by
    have he : hit = {ω | firstZero (scalar E f) a ω ≤ a+h} :=
      Set.ext fun ω ↦ (firstZero_le_iff (scalar_continuous E f ω) a (a+h)).symm
    rw [he]
    exact B.filtration.le (a+h) _ (firstZero_stopping (scalar_adapted E f)
      (scalar_continuous E f) a (a+h))
  have hbill := zero_return_bill E.bridge.brownian hB (P.source (.inl (f,f)))
    (scalar E f) (scalar_adapted E f) (scalar_continuous E f) a h ha hh hsw hv hb0 A hA hp hmove
  refine ⟨A ∩ hit,hA.inter hmhit,Set.inter_subset_left,?_,?_⟩
  · have he := probReal_add_probReal_compl (μ := B.μ) (hA.inter hmhit)
    change B.μ.real (A ∩ hit)ᶜ ≤ _ at hbill
    simp only [v,d] at hbill
    linarith
  · have hsym : ∀ᵐ ω ∂B.μ, ∀ i ∈ F, ∀ j ∈ F,
        (∀ t ∈ Icc (0:ℝ) (a+h), ∀ k,
          |(E.supportHistory ω).driver t.toNNReal (.inr (.inl k))| ≤ bx) →
        ∀ t ∈ Icc (0:ℝ) (a+h), state (Equiv.swap i j) ((E.supportHistory ω).state t) =
          (E.supportHistory ω).state t := by
      simp only [Filter.eventually_all]
      intro i hi j hj
      apply preparation_symmetry P B hB H (a+h) hH W (Equiv.swap i j) (hn i hi j hj) (hs i hi j hj)
      · filter_upwards [hfresh] with ω hu t ht hist hh k
        by_cases hki : k = i
        · subst k
          simp only [Equiv.swap_apply_left]
          rw [hu t ht hist hh j hj,hu t ht hist hh i hi]
        by_cases hkj : k = j
        · subst k
          simp only [Equiv.swap_apply_right]
          rw [hu t ht hist hh i hi,hu t ht hist hh j hj]
        rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
      · exact hbx.le
      · exact hX.le
      · exact hbar
    have hsame : ∀ᵐ ω ∂B.μ, ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, ∀ t ≤ H,
        (E.supportHistory ω).driver t (.inl (i,j)) = (E.supportHistory ω).driver t (.inl (i,k))
          := by
      simp only [Filter.eventually_all]
      intro i hi j hj k hk
      exact equal_relation_drivers P B hB H W i j i k (by rw [hnw,hnw]) (hshared i hi j hj k hk)
    filter_upwards [hnoise,hsym,hsame] with ω hn hs hw hω
    exact preparationTime_zero P E ω rfl F f hf a h
      (by rw [physicalGlobal_state_zero]; rfl)
      (fun i hi j hj ↦ hs i hi j hj (hn hω.1).1)
      (fun i hi j hj k hk t ht ↦ by
        simpa only [Real.coe_toNNReal t ht.1] using hw i hi j hj k hk t.toNNReal
          ((Real.toNNReal_le_iff_le_coe.mpr ht.2).trans hH)) hω.2

end
end MindFormal.PageReductions.Preparation
