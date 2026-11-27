import MindFormal.Chapters.Ch17.PayNative
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ReceiptCue
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def selectedCredit (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j o : Fin N) (a : T) (t : ℝ) : ℝ :=
  Replay.eligibility G i j t*Replay.cueRate G o a t*Replay.cueValue G ell o a t

/-- G12 retains other horizons, the rest of the interval, all background
primary experience, entering values, actual activity and the signed noise.
It assumes the source's excitation bounds, never a score or pass certificate. -/
theorem secondary_margin (G : PhysicalGlobalData N n T Λ)
    (identity_response : ∀ z, G.data.response z = z)
    (ell : T → Fin n → ℝ) (i j o : Fin N) (χ : ℝ) (a : T)
    {H u v c f s d bv : ℝ} (hH : 0 ≤ H) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ H)
    (hc : 0 ≤ c) (hf : 0 ≤ f) (hs : 0 ≤ s)
    (hcue : IntervalIntegrable (Replay.cueDensity G ell i j o) volume 0 H)
    (hrest : IntervalIntegrable (Replay.restDensity G ell i j o) volume 0 H)
    (hselected : IntervalIntegrable (selectedCredit G ell i j o a) volume 0 H)
    (positive : ∀ t ∈ Icc u v,
      c ≤ Replay.eligibility G i j t ∧ f ≤ Replay.cueRate G o a t ∧
        s ≤ Replay.cueValue G ell o a t)
    (background : -d ≤ χ*(G.x H i-G.x H j)+Replay.values G ell i j 0+
      ((∫ t in (0 : ℝ)..H, Replay.cueDensity G ell i j o t)-
        (∫ t in u..v, selectedCredit G ell i j o a t))+
      (∫ t in (0 : ℝ)..H, Replay.restDensity G ell i j o t))
    (noise : |Transactions.ownershipNoise G ell i j H| ≤ bv) :
    (v-u)*c*f*s-d ≤ χ*(G.x H i-G.x H j)+Replay.values G ell i j 0+
      (∫ t in (0 : ℝ)..H, Replay.eligibility G i j t*Replay.surprise G ell t) ∧
    (v-u)*c*f*s-d-bv ≤ Replay.score G χ ell i j H := by
  have hsel : (v-u)*c*f*s ≤ ∫ t in u..v, selectedCredit G ell i j o a t := by
    have hshift : IntervalIntegrable (fun t ↦ selectedCredit G ell i j o a (u+t)) volume 0 (v-u) := by
      have hsub := hselected.mono_set (by
        rw [uIcc_of_le huv,uIcc_of_le hH]
        exact Icc_subset_Icc hu hv)
      convert hsub.comp_add_left u using 1
      ring_nf
    have h := Replay.growth_bound (sub_nonneg.mpr huv) hc hf hs
      (E := fun t ↦ Replay.eligibility G i j (u+t))
      (F := fun t ↦ Replay.cueRate G o a (u+t))
      (S := fun t ↦ Replay.cueValue G ell o a (u+t))
      (fun t ht ↦ positive (u+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩) hshift
    have he := intervalIntegral.integral_comp_add_left
      (selectedCredit G ell i j o a) u (a := 0) (b := v-u)
    simp only [add_zero,add_sub_cancel] at he
    exact he ▸ h
  have hcredit : (∫ t in (0 : ℝ)..H, Replay.eligibility G i j t*Replay.surprise G ell t) =
      (∫ t in (0 : ℝ)..H, Replay.cueDensity G ell i j o t)+
        (∫ t in (0 : ℝ)..H, Replay.restDensity G ell i j o t) := by
    simp_rw [Replay.secondary_density G identity_response ell i j o]
    exact intervalIntegral.integral_add hcue hrest
  have he := Replay.value_accounting G ell i j hH
  have hn := (abs_le.mp noise).1
  constructor
  · rw [hcredit]
    linarith
  · dsimp only [Replay.score]
    linarith

/-- G12's full conditions derive the original native pass, with every rival,
absolute qualification and the actual computed eligibility release included.
The selected receipt bank keeps changing; ordinary primary input remains in
all background terms. A nonprimary cue adds no primary reward channel. -/
theorem native_passing {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (E : StateExperiment Ω N n T Λ J) (ω : Ω) (H : ℝ≥0) (k : ℕ) (R χ : ℝ)
    (ell : T → Fin n → ℝ) (i o : Fin N) (a : T)
    (u v c f s d bv : Fin N → ℝ) (absolute : ℝ → ℝ)
    (activityFloor absoluteNoise : ℝ) :
    let G := E.supportHistory ω
    ∀ (_domain : R ∈ Icc 0 (H : ℝ))
      (_released : NumericalCode.readTime E ω H k ≤ R)
      (_early : ∀ t, NumericalCode.readTime E ω H k ≤ t → t < R →
        ∀ j, G.reads.guards false (G.realPath t) j < 0)
      (_affine : ∀ (x : PhysicalState N n T Λ) j,
        G.reads.scores false x j = χ*mindActivity x.val j+
          ∑ r, ∑ b, ell r b*mindValue x.val j b r)
      (_output : E.mind.reads.outputs i = true)
      (_nonprimary : o ∉ E.mind.primary)
      (_identity : ∀ z, G.data.response z = z)
      (_windows : ∀ j, E.mind.reads.outputs j = true → j ≠ i → 0 ≤ u j ∧ u j ≤ v j ∧ v j ≤ R)
      (_signs : ∀ j, E.mind.reads.outputs j = true → j ≠ i → 0 ≤ c j ∧ 0 ≤ f j ∧ 0 ≤ s j)
      (_hcue : ∀ j, E.mind.reads.outputs j = true → j ≠ i → IntervalIntegrable (Replay.cueDensity G ell i j o) volume 0 R)
      (_hrest : ∀ j, E.mind.reads.outputs j = true → j ≠ i → IntervalIntegrable (Replay.restDensity G ell i j o) volume 0 R)
      (_hselected : ∀ j, E.mind.reads.outputs j = true → j ≠ i → IntervalIntegrable (selectedCredit G ell i j o a) volume 0 R)
      (_positive : ∀ j, E.mind.reads.outputs j = true → j ≠ i → ∀ t ∈ Icc (u j) (v j), c j ≤ Replay.eligibility G i j t ∧
        f j ≤ Replay.cueRate G o a t ∧ s j ≤ Replay.cueValue G ell o a t)
      (_background : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        -d j ≤ χ*(G.x R i-G.x R j)+Replay.values G ell i j 0+
          ((∫ t in (0 : ℝ)..R, Replay.cueDensity G ell i j o t)-
            (∫ t in u j..v j, selectedCredit G ell i j o a t))+
          (∫ t in (0 : ℝ)..R, Replay.restDensity G ell i j o t))
      (_noise : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        |Transactions.ownershipNoise G ell i j R| ≤ bv j)
      (_margin : ∀ j, E.mind.reads.outputs j = true → j ≠ i →
        d j+bv j < (v j-u j)*c j*f j*s j)
      (_ha : IntervalIntegrable absolute volume 0 R)
      (_floor : activityFloor ≤ χ*G.x R i)
      (_absoluteExcitation : ∀ t ∈ Icc 0 R, absolute t ≤ G.p t i*Replay.surprise G ell t)
      (_absoluteInnovation : |∑ r, ∑ b, ell r b*
        G.driver R.toNNReal (.inr (.inr (.inl (i,b,r))))| ≤ absoluteNoise)
      (_qualification : E.mind.reads.actionBar < activityFloor+
        (∑ r, ∑ b, ell r b*G.v 0 i b r)+
          (∫ t in (0 : ℝ)..R, absolute t)-absoluteNoise),
    E.supportRecord H false k ω = (R,Sum.inl i) ∧
    (∀ j, E.mind.reads.outputs j = true → j ≠ i →
      (v j-u j)*c j*f j*s j-d j-bv j ≤ Replay.score G χ ell i j R) ∧
    ∀ input amount, E.mind.drift.reward (Function.update input o amount) = E.mind.drift.reward input := by
  dsimp only
  intro domain released early affine output nonprimary identity windows signs hcue hrest hselected positive background noise margin ha floor absoluteExcitation absoluteInnovation qualification
  let G := E.supportHistory ω
  have bounds (j) (hj : E.mind.reads.outputs j = true) (hne : j ≠ i) :=
    secondary_margin G identity ell i j o χ a domain.1 (windows j hj hne).1 (windows j hj hne).2.1 (windows j hj hne).2.2
      (signs j hj hne).1 (signs j hj hne).2.1 (signs j hj hne).2.2 (hcue j hj hne) (hrest j hj hne) (hselected j hj hne)
      (positive j hj hne) (background j hj hne) (noise j hj hne)
  have win := PayCredit.native_direction E ω H k R χ ell i
    (fun j t ↦ Replay.eligibility G i j t*Replay.surprise G ell t) absolute
    (fun j ↦ -(χ*(G.x R i-G.x R j)+Replay.values G ell i j 0)) bv activityFloor absoluteNoise
    domain released early affine output (fun j ↦ Replay.credit_integrable G ell i j domain.1) ha
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ ↦ by simp only [neg_neg]; exact le_rfl) noise (by
      intro j hj hne
      have hb := (bounds j hj hne).1
      have hm := margin j hj hne
      linarith) floor absoluteExcitation absoluteInnovation qualification
  exact ⟨win.1,fun j hj hne ↦ (bounds j hj hne).2,Replay.no_second_primary E.mind o nonprimary⟩

end
end MindFormal.ReceiptCue
