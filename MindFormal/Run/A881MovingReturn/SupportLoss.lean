import MindFormal.Run.A881MovingReturn.MovingRead
import MindFormal.Tools.A881MovingReturn.SupportRatio
import MindFormal.Tools.PairedReflection
set_option linter.style.header false

/-! An explicit fading input loses every useful route to an unfed
coordinate. The full pool and live native learning/noise are retained.
The native conclusion is a priced finite interval without a hit. -/
namespace MindFormal.A881MovingReturn
noncomputable section
open Set MeasureTheory Filter A881AcquiredRoutes AccessibleOutcome CountableContinuationRepair
open scoped NNReal Topology
variable {N n : ℕ} {T : Type*} [Fintype T]
  {Ω : Type*} [MeasurableSpace Ω] {S H : ℝ≥0}

theorem zero_bank_target (p : ActivityParameters) (e x : Fin N → ℝ) (i : Fin N) :
    queryTarget p.σ p.g 0 e x i =
      normalizedTarget p.σ p.g (fun j => max (e j) 0) i := by
  simp [queryTarget]

theorem zero_bank_contracts (p : ActivityParameters) :
    bankL p (0 : Fin N → Fin N → ℝ) < 1 := by
  unfold bankL rowSumNorm
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
  change (N + 1 : ℝ) * ‖(0 : Fin N → ℝ)‖ / p.σ < 1
  simp

def zeroBankQuery (p : ActivityParameters) (e : ℝ → Fin N → ℝ)
    (he : Continuous e) {H : ℝ} (hH : 0 ≤ H) : FrozenQuery (N := N) p 0 H := by
  let q : Fin N → ℝ → ℝ := fun i t =>
    normalizedTarget p.σ p.g (fun j => max (e t j) 0) i
  have hq (i) : Continuous (q i) := by
    have hj (j : Fin N) : Continuous (fun t => max (e t j) 0) :=
      ((continuous_apply j).comp he).max continuous_const
    have hp : Continuous (fun t => pool p.σ (fun j => max (e t j) 0)) := by
      unfold pool
      exact continuous_const.add (continuous_finsetSum _ fun j _ => hj j)
    unfold q normalizedTarget
    exact (((hj i).div hp (fun t => (pool_pos p.σ _ p.σ_pos
      (fun j => le_max_right (e t j) 0)).ne')).sub continuous_const).max continuous_const
  let X : C(ℝ, Fin N → ℝ) := ⟨fun t i => expConv p.ν 0 (q i) t,
    continuous_pi fun i => continuous_iff_continuousAt.mpr fun t =>
      (expConv_hasDerivAt_continuous (hq i) p.ν 0 t).continuousAt⟩
  refine ⟨e, X, ?_, ?_⟩
  · intro i
    simpa only [zero_bank_target] using (hq i).intervalIntegrable 0 H
  · intro t ht i
    simpa only [zero_bank_target, X, ContinuousMap.coe_mk, q] using
      (expConv_integral (ν := p.ν) (x₀ := 0) hH
        ((hq i).intervalIntegrable 0 H)).2 0 t le_rfl ht.1 ht.2

def fadingInput (c : Fin N) (D δ t : ℝ) (i : Fin N) : ℝ :=
  if i = c then D * Real.exp (-δ * t) else 0

theorem fadingInput_continuous (c : Fin N) (D δ : ℝ) :
    Continuous (fun t => fadingInput c D δ t) := by
  apply continuous_pi
  intro i
  unfold fadingInput
  split_ifs <;> fun_prop

def supportLossQuery (p : ActivityParameters) (c : Fin N) (D δ : ℝ)
    {H : ℝ} (hH : 0 ≤ H) : FrozenQuery (N := N) p 0 H :=
  zeroBankQuery p (fadingInput c D δ) (fadingInput_continuous c D δ) hH

theorem support_loss_zero (p : ActivityParameters) (c h : Fin N) (hh : h ≠ c)
    (D δ : ℝ) {H : ℝ} (hH : 0 ≤ H) :
    (∀ t, (supportLossQuery p c D δ hH).y t h = 0) ∧
      rest p (0 : Fin N → Fin N → ℝ) (zero_bank_contracts _) 0 = 0 := by
  have hq : (fun t => normalizedTarget p.σ p.g
      (fun j => max (fadingInput c D δ t j) 0) h) = 0 := by
    funext t
    simp [normalizedTarget, fadingInput, hh, p.g_pos.le]
  constructor
  · intro t
    change expConv p.ν 0 _ t = 0
    dsimp only
    rw [hq]
    simp [expConv]
  · exact rest_zero_input p 0 _

theorem support_loss_input_envelope (c : Fin N)
    {D δ : ℝ} (hD : 0 ≤ D) (t : ℝ) (i : Fin N) :
    |fadingInput c D δ t i - 0| ≤ D * Real.exp (-δ * t) := by
  have hpos := mul_nonneg hD (Real.exp_pos (-δ * t)).le
  unfold fadingInput
  split_ifs <;> simp_all [abs_of_nonneg]

theorem support_loss_input_limit (c : Fin N) (D : ℝ) {δ : ℝ} (hδ : 0 < δ) (i : Fin N) :
    Tendsto (fun t => fadingInput c D δ t i) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa only [neg_mul, Function.comp_def, id_eq] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)
  by_cases hi : i = c
  · simp only [fadingInput, hi, ↓reduceIte]
    simpa only [mul_zero] using (tendsto_const_nhds.mul he :
      Tendsto (fun t => D * Real.exp (-δ * t)) atTop (𝓝 (D * 0)))
  · simp only [fadingInput, hi, ↓reduceIte]
    exact tendsto_const_nhds

def fullSupportInput (z background D δ t : ℝ) : Fin 3 → ℝ :=
  ![z, background, D * Real.exp (-δ * t)]

theorem full_support_target (p : ActivityParameters) (x : Fin 3 → ℝ)
    {z background D δ t : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ background) (hD : 0 ≤ D) :
    queryTarget p.σ p.g 0 (fullSupportInput z background D δ t) x 0 =
      max (completeRatio p.σ z background (D * Real.exp (-δ * t)) - p.g) 0 := by
  have hl := mul_nonneg hD (Real.exp_pos (-δ * t)).le
  simp only [neg_mul] at hl
  simp [queryTarget, normalizedTarget, pool, fullSupportInput, Fin.sum_univ_succ,
    max_eq_left hz, max_eq_left hb, max_eq_left hl, completeRatio, add_assoc]

/-- The displayed ratio is the full I target of a concrete three-port
family, including the receiver's own support, the background and rival.
The zero-support break may have half the load and still lose the read. -/
theorem support_loss_target_family (p : ActivityParameters) {z background D δ t : ℝ}
    (hz : 0 < z) (hb : 0 ≤ background) (hD : 0 < D)
    (hmargin : p.g < completeRatio p.σ z background (2 * D * Real.exp (-δ * t)))
    (x : Fin 3 → ℝ) :
    queryTarget p.σ p.g 0 (fullSupportInput 0 background D δ t) x 0 = 0 ∧
      0 < queryTarget p.σ p.g 0 (fullSupportInput z background (2 * D) δ t) x 0 := by
  rw [full_support_target p x le_rfl hb hD.le,
    full_support_target p x hz.le hb (by positivity : 0 ≤ 2 * D)]
  simp only [completeRatio, zero_div, zero_sub, max_eq_right (neg_nonpos.mpr p.g_pos.le)]
  exact ⟨trivial, (sub_pos.mpr hmargin).trans_le (le_max_left _ _)⟩

structure SupportLossFacts (N : ℕ) : Prop where
  ratios : SupportRatioFacts
  zero_root : ∀ (p : ActivityParameters) (G : Fin N → Fin N → ℝ)
    (hL : bankL p G < 1), rest p G hL 0 = 0
  targets : ∀ (p : ActivityParameters) (z background D δ t : ℝ),
    0 < z → 0 ≤ background → 0 < D →
    p.g < completeRatio p.σ z background (2 * D * Real.exp (-δ * t)) →
    ∀ x : Fin 3 → ℝ,
    queryTarget p.σ p.g 0 (fullSupportInput 0 background D δ t) x 0 = 0 ∧
      0 < queryTarget p.σ p.g 0 (fullSupportInput z background (2 * D) δ t) x 0
  comparison : ∀ (p : ActivityParameters) (c h : Fin N), h ≠ c →
    ∀ (D δ H : ℝ) (hH : 0 ≤ H) t, (supportLossQuery p c D δ hH).y t h = 0

theorem support_loss_facts : SupportLossFacts N where
  ratios := support_ratio_facts
  zero_root p G hL := rest_zero_input p G hL
  targets p _ _ _ _ _ hz hb hD hm x := support_loss_target_family p hz hb hD hm x
  comparison p c h hh D δ _ hH := (support_loss_zero p c h hh D δ hH).1

/-- Finite failure of return has positive lower price when the printed
original-source excursion budget is below one. No infinite-time exclusion
is inferred from the zero contraction root. -/
theorem support_loss_read_price (C : ConstantSetting S Ω N n T Unit)
    (F : FormationPlan N n T) (hd : C.deterministic.data = F.data)
    (y : C(HorizonTime S, MindState (Fin N) n T Unit)) {εseed pform sx sW α δ D : ℝ}
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j)
    (hload : ∀ v j, C.loading v j = s j * v j) (hH : 0 < H)
    (hx : ∀ i, s (.inr (.inl i)) ≤ sx) (hW : ∀ i j, s (.inl (i, j)) ≤ sW)
    (B : ReadCertificate F (y ⟨S, S.coe_nonneg, le_rfl⟩) εseed 0 H)
    (c h : Fin N) (hh : h ≠ c) (hδ : 0 < δ) (hD : 0 < D)
    (hmargin : B.allowance < α)
    (hdrive : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H, ∀ i,
      |(postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i| ≤ B.E)
    (hcalendar : ∀ ω, ∀ t ∈ Icc (0 : ℝ) H,
      fadingInput c D δ t = fun i =>
        (postSeedPath C ω).input t i + F.d * (postSeedPath C ω).pulse t i)
    (hentry : ∀ (_ω : Ω) i, |mindActivity (y ⟨S, S.coe_nonneg, le_rfl⟩) i -
      (supportLossQuery F.activity c D δ H.coe_nonneg).y 0 i| + εseed ≤ B.E₀)
    (A : Set Ω) (hA : MeasurableSet[C.ground.filtration S] A)
    (hp : pform ≤ C.ground.μ.real A) (hseed : A ≤ᵐ[C.ground.μ] seedEvent C y εseed)
    (hpform : 0 < pform) (hpquery : queryFailure N H sx sW B.bx B.bW 0 < 1) :
    (∀ t i, |fadingInput c D δ t i - 0| ≤ D * Real.exp (-δ * t)) ∧
    (∀ i, Tendsto (fun t => fadingInput c D δ t i) atTop (𝓝 0)) ∧
    rest F.activity (0 : Fin N → Fin N → ℝ) (zero_bank_contracts _) 0 = 0 ∧
    0 < pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ∧
    pform * (1 - queryFailure N H sx sW B.bx B.bW 0) ≤ C.ground.μ.real
      {ω | ω ∈ seedEvent C y εseed ∧
        ReadResult (postSeedPath C ω)
          (supportLossQuery F.activity c D δ H.coe_nonneg).y H B.allowance α ∧
        (∀ t ∈ Icc (0 : ℝ) H,
          mindActivity ((postSeedPath C ω).state t) h < α) ∧
        firstContact (fun t => mindActivity ((postSeedPath C ω).state t) h - α) H = none} := by
  let := C.ground.probability
  have hz := support_loss_zero F.activity c h hh D δ H.coe_nonneg
  refine ⟨support_loss_input_envelope c hD.le, support_loss_input_limit c D hδ, hz.2,
    mul_pos hpform (sub_pos.mpr hpquery), ?_⟩
  have hp' := native_acquired_read_price C F hd y (α := α) s hs hload hH hx hW 0 B
    (fun _ => supportLossQuery F.activity c D δ H.coe_nonneg)
    hdrive hcalendar hentry A hA hp hseed
  apply hp'.trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro ω hω
  have hbelow (t) (ht : t ∈ Icc (0 : ℝ) H) :
      mindActivity ((postSeedPath C ω).state t) h < α := by
    apply hω.2.below t ht h
    rw [hz.1 t, zero_add]
    exact hmargin
  exact ⟨hω.1, hω.2, hbelow, (firstContact_none _ _).mpr
    (fun t ht => sub_neg.mpr (hbelow t ht))⟩

end
end MindFormal.A881MovingReturn
