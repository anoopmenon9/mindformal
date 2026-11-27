import MindFormal.Example.A617PaperConsumers.BankEnclosure
set_option linter.style.header false

/-! The PG1.7 stop closes on the original page-family experiment. -/
namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory Page Filter Topology
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (noise : ℝ) (hnoise_pos : 0 < noise) (B : EquationGround
    Ω (Coord)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind noise) B) (T : ℝ≥0)

local notation "E" => experimentWorld noise hnoise_pos B hB H W

/-- PG1.7–8 on a path of the original experiment. The relation cap is a
conclusion, closed by continuity from exactly the terminal PG1.7 inequality.
Every prefix uses its own computed variation and time, and the actual gain.
The received-stream premise is discharged from the world hold below. -/
theorem role_prefix_closed (ω : Ω) {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin 32 → ℝ) (hc : ∀ k, 0 ≤ cut k)
    {U X Kw bx bw : ℝ}
    (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - g + 2 * bx < X)
    (hu : ∀ s ∈ Icc (0 : ℝ) T, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      normalizedTarget (1 : ℝ) g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T → ∀ i,
      |((E).supportHistory ω).input s i - stepSignal cut inputJump s i| ≤ ε)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hWnoise : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j,
      |((E).supportHistory ω).driver s.toNNReal (.inl (i, j))| ≤ bw)
    (hclose : roleDoseBound U X T +
      roleLinkError U X Kw (jumpVariation cut targetJump T) bx bw T < Kw) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j| < Kw) ∧
      (∀ i, (∫ s in (0 : ℝ)..t,
        |mindActivity (((E).supportHistory ω).state s) i - stepSignal cut targetJump s i|) ≤
          roleActivityError X Kw (jumpVariation cut targetJump t) bx t ∧
        (∫ s in (0 : ℝ)..t, |mindTrace (((E).supportHistory ω).state s) i () -
          expConv traceRate 0 (fun r ↦ stepSignal cut targetJump r i) s|) ≤
          roleActivityError X Kw (jumpVariation cut targetJump t) bx t) ∧
      (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j -
        roleDose noise hnoise_pos B hB H W ω cut inputJump targetJump i j t| ≤
          roleLinkError U X Kw (jumpVariation cut targetJump t) bx bw t) := by
  let G := (E).supportHistory ω
  have hX0 : 0 ≤ X := by linarith [(by norm_num : g < 1)]
  have hstart : G.state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hreturn' {t : ℝ} (ht : t ≤ T) : ∀ᵐ s ∂volume, s ∈ Icc 0 t → ∀ i,
      |G.input s i - stepSignal cut inputJump s i| ≤ ε := by
    filter_upwards [hreturn] with s hs hst
    exact hs ⟨hst.1, hst.2.trans ht⟩
  have hstrict : ∀ t ≤ T,
      (∀ s : ℝ≥0, s ≤ t → ∀ c : Fin 32 × Fin 32,
        |mindRelation (G.state s) c.1 c.2| ≤ Kw) →
      ∀ s : ℝ≥0, s ≤ t → ∀ c : Fin 32 × Fin 32,
        |mindRelation (G.state s) c.1 c.2| < Kw := by
    intro t ht hcap s hs c
    have hsH : (s : ℝ) ≤ T := by exact_mod_cast hs.trans ht
    have hsub {r : ℝ} (hr : r ∈ Icc (0 : ℝ) s) : r ∈ Icc (0 : ℝ) T :=
      ⟨hr.1, hr.2.trans hsH⟩
    have hcap' : ∀ r ∈ Icc (0 : ℝ) s, ∀ i j, |mindRelation (G.state r) i j| ≤ Kw := by
      intro r hr i j
      have hh := hcap r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hs) (i, j)
      simpa only [Real.coe_toNNReal r hr.1] using hh
    have hencl := role_link_enclosure_prefix noise hnoise_pos B hB H W ω cut inputJump targetJump hc
      s.coe_nonneg hU hbx hKw hX.le (fun r hr ↦ hu r (hsub hr))
      (fun r hr ↦ hmodel r (hsub hr)) (hreturn' hsH)
      (fun r hr ↦ hnoise r (hsub hr)) (hWnoise s ⟨s.coe_nonneg, hsH⟩) hcap' c.1 c.2
    have hdose := role_dose_bounds noise hnoise_pos B hB H W ω cut inputJump targetJump s.coe_nonneg
      (X := X) (by linarith) (fun r hr ↦ hu r (hsub hr))
      (fun r hr ↦ hmodel r (hsub hr)) c.1 c.2
    have hmono := role_budgets_mono hU hX0 hKw hbx
      ((jumpVariation_mono cut targetJump).2 hsH) hsH (bw := bw)
    have hbudget := (add_le_add hmono.2.2 hmono.2.1).trans_lt hclose
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp hencl).1],
      by linarith [(abs_le.mp hencl).2]⟩
  have hcap := continuous_prefix_barrier
    (fun s (c : Fin 32 × Fin 32) ↦ |mindRelation (G.state s) c.1 c.2|) (fun _ ↦ Kw)
    (fun c ↦ by
      change Continuous fun t : ℝ≥0 ↦ |G.state t (.inl (c.1, c.2))|
      fun_prop)
    (fun c ↦ by simpa only [NNReal.coe_zero, hstart, mindRelation, Pi.zero_apply, abs_zero]
      using hKw) hstrict
  have hcap' : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, |mindRelation (G.state t) i j| < Kw := by
    intro t ht i j
    have hh := hcap t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2) (i, j)
    simpa only [Real.coe_toNNReal t ht.1] using hh
  intro t ht
  have hsub {s : ℝ} (hs : s ∈ Icc 0 t) : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨hcap' t ht, ?_, ?_⟩
  · exact fun i ↦ role_integrated_discrepancies noise hnoise_pos B hB H W ω cut inputJump
      targetJump hc
      ht.1 hbx hKw hX.le (fun s hs i ↦ (hu s (hsub hs) i).1)
      (fun s hs ↦ hmodel s (hsub hs)) (hreturn' ht.2)
      (fun s hs ↦ hnoise s (hsub hs)) (fun s hs i j ↦ (hcap' s (hsub hs) i j).le) i
  · exact fun i j ↦ role_link_enclosure_prefix noise hnoise_pos B hB H W ω cut inputJump
      targetJump hc
      ht.1 hU hbx hKw hX.le (fun s hs ↦ hu s (hsub hs))
      (fun s hs ↦ hmodel s (hsub hs)) (hreturn' ht.2)
      (fun s hs ↦ hnoise s (hsub hs)) (hWnoise t ht)
      (fun s hs i j ↦ (hcap' s (hsub hs) i j).le) i j

/-- PG1.7–8 for every allowed causal world, on its own noise. The only world
hold is the entry's bounded nonnegative sensory return, for chronological
histories. Solver goodness and the received-stream bound are derived, and no
relation cap, discrepancy, enclosure, native event or probability is assumed.
The innovation implication holds simultaneously at every prefix, almost surely. -/
theorem role_prefix_certificate {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin 32 → ℝ) (hc : ∀ k, 0 ≤ cut k)
    {U X Kw bx bw : ℝ}
    (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - g + 2 * bx < X)
    (hu : ∀ s ∈ Icc (0 : ℝ) T, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      normalizedTarget (1 : ℝ) g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hworld : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T →
      ∀ h, ChronologicalHistory h → ∀ i,
      0 ≤ strictPastInput W.world s h ω i - stepSignal cut inputJump s i ∧
      strictPastInput W.world s h ω i - stepSignal cut inputJump s i ≤ ε)
    (hclose : roleDoseBound U X T +
      roleLinkError U X Kw (jumpVariation cut targetJump T) bx bw T < Kw) :
    ∀ᵐ ω ∂B.μ,
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i, j))| ≤ bw) →
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j| < Kw) ∧
        (∀ i, (∫ s in (0 : ℝ)..t,
          |mindActivity (((E).supportHistory ω).state s) i - stepSignal cut targetJump s i|) ≤
            roleActivityError X Kw (jumpVariation cut targetJump t) bx t ∧
          (∫ s in (0 : ℝ)..t, |mindTrace (((E).supportHistory ω).state s) i () -
            expConv traceRate 0 (fun r ↦ stepSignal cut targetJump r i) s|) ≤
            roleActivityError X Kw (jumpVariation cut targetJump t) bx t) ∧
        (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j -
          roleDose noise hnoise_pos B hB H W ω cut inputJump targetJump i j t| ≤
            roleLinkError U X Kw (jumpVariation cut targetJump t) bx bw t) := by
  filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData, hworld]
    with ω hgood hw hx hwnoise
  apply role_prefix_closed noise hnoise_pos B hB H W T ω cut inputJump targetJump hc
    hU hbx hKw hX hu hmodel _ hx hwnoise hclose
  filter_upwards [hw] with s hs hst i
  let G := (E).supportHistory ω
  have he := constructed_input_formula (E).own.data.toPhysicalNoiseData s.toNNReal ω
  rw [ite_eq_left hgood] at he
  change G.input s.toNNReal = strictPastInput W.world s.toNNReal
    ((G.toFinite s.toNNReal).coupledHistory false).val ω at he
  have hh := hs hst ((G.toFinite s.toNNReal).coupledHistory false).val
    ((G.toFinite s.toNNReal).coupledHistory false).property i
  have he' : G.input s = strictPastInput W.world s
      ((G.toFinite s.toNNReal).coupledHistory false).val ω := by
    simpa only [Real.coe_toNNReal s hst.1] using he
  rw [ ← he'] at hh
  rw [abs_of_nonneg hh.1]
  exact hh.2

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
