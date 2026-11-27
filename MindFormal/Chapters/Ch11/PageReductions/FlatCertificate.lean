import MindFormal.Chapters.Ch11.PageReductions.FlatEnclosure
set_option linter.style.header false

/-! The TR1 T2 stop closes on the original page-family experiment. -/
namespace MindFormal.PageReductions.Flat
noncomputable section
open Set MeasureTheory Page Filter Topology
open scoped NNReal BigOperators

variable {N : ℕ}

/-- Original T2 error is monotone in the charged prefix variation and time. -/
theorem linkError_mono (P : Parameters N) {U X Kw V V' bx bw s t : ℝ}
    (hU : 0 ≤ U) (hX : 0 ≤ X) (hKw : 0 ≤ Kw) (hbx : 0 ≤ bx)
    (hV : V ≤ V') (hst : s ≤ t) :
    linkError P U X Kw V bx bw s ≤ linkError P U X Kw V' bx bw t := by
  have hβ := P.β_pos.le
  have hε : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hσ := P.activity.σ_pos
  have hd : 0 ≤ targetError P X Kw := by unfold targetError; positivity
  have hν := P.activity.ν_pos
  have hm := P.gain_pos.le
  have hL : 0 ≤ loss P X := by unfold loss; positivity
  have hA : activityError P X Kw V bx s ≤ activityError P X Kw V' bx t := by
    unfold activityError
    gcongr
  unfold linkError
  gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Parameters N) (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld (mind P) B) (T : ℝ≥0)

local notation "E" => experimentWorld P B hB H W

/-- TR1 T2 on a path of the original experiment. The relation cap is a
conclusion, closed by continuity from exactly the terminal TR1 T2 inequality.
Every prefix uses its own computed variation and time, and the fixed gain.
The received-stream premise is discharged from the world hold below. -/
theorem prefix_closed (ω : Ω) {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k)
    (hsat : P.saturated = false) (hres : P.residue = 0) {U X Kw bx bw : ℝ}
    (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - P.activity.g + 2 * bx < X) (hbar : X < P.attention)
    (hu : ∀ s ∈ Icc (0 : ℝ) T, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hreturn : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T →
      ((E).supportHistory ω).input s = stepSignal cut inputJump s)
    (hnoise : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx)
    (hWnoise : ∀ s ∈ Icc (0 : ℝ) T, ∀ i j,
      |((E).supportHistory ω).driver s.toNNReal (.inl (i, j))| ≤ bw)
    (hclose : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, firstOrderMatrix P cut inputJump targetJump i j t +
      linkError P U X Kw (jumpVariation cut targetJump T) bx bw T < Kw) :
    ∀ t ∈ Icc (0 : ℝ) T,
      (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j| < Kw) ∧
      (∀ i, (∫ s in (0 : ℝ)..t,
        |mindActivity (((E).supportHistory ω).state s) i - stepSignal cut targetJump s i|) ≤
          activityError P X Kw (jumpVariation cut targetJump t) bx t ∧
        (∫ s in (0 : ℝ)..t, |mindTrace (((E).supportHistory ω).state s) i ()-
          expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r i) s|) ≤
          activityError P X Kw (jumpVariation cut targetJump t) bx t) ∧
      (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j-
        firstOrderMatrix P cut inputJump targetJump i j t| ≤
          linkError P U X Kw (jumpVariation cut targetJump t) bx bw t) := by
  let G := (E).supportHistory ω
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hstart : G.state 0 = 0 := by rw [physicalGlobal_state_zero]; rfl
  have hreturn' {t : ℝ} (ht : t ≤ T) : ∀ᵐ s ∂volume, s ∈ Icc 0 t →
      G.input s = stepSignal cut inputJump s := by
    filter_upwards [hreturn] with s hs hst
    exact hs ⟨hst.1, hst.2.trans ht⟩
  have hstrict : ∀ t ≤ T,
      (∀ s : ℝ≥0, s ≤ t → ∀ c : Fin N × Fin N,
        |mindRelation (G.state s) c.1 c.2| ≤ Kw) →
      ∀ s : ℝ≥0, s ≤ t → ∀ c : Fin N × Fin N,
        |mindRelation (G.state s) c.1 c.2| < Kw := by
    intro t ht hcap s hs c
    have hsH : (s : ℝ) ≤ T := by exact_mod_cast hs.trans ht
    have hsub {r : ℝ} (hr : r ∈ Icc (0 : ℝ) s) : r ∈ Icc (0 : ℝ) T :=
      ⟨hr.1, hr.2.trans hsH⟩
    have hcap' : ∀ r ∈ Icc (0 : ℝ) s, ∀ i j, |mindRelation (G.state r) i j| ≤ Kw := by
      intro r hr i j
      have hh := hcap r.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hs) (i, j)
      simpa only [Real.coe_toNNReal r hr.1] using hh
    have hencl := link_enclosure_prefix P B hB H W ω cut inputJump targetJump hc hsat hres
      s.coe_nonneg hU hbx hKw hX.le hbar (fun r hr ↦ hu r (hsub hr))
      (fun r hr ↦ hmodel r (hsub hr)) (hreturn' hsH)
      (fun r hr ↦ hnoise r (hsub hr)) (hWnoise s ⟨s.coe_nonneg, hsH⟩) hcap' c.1 c.2
    have hdose := firstOrder_bounds P cut inputJump targetJump s.coe_nonneg
      (X := X) (by linarith) (fun r hr ↦ hu r (hsub hr))
      (fun r hr ↦ hmodel r (hsub hr)) c.1 c.2
    have hmono := linkError_mono P hU hX0 hKw hbx
      ((jumpVariation_mono cut targetJump).2 hsH) hsH (bw := bw)
    have hbudget := hclose s ⟨s.coe_nonneg, hsH⟩ c.1 c.2
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp hencl).1],
      by linarith [(abs_le.mp hencl).2]⟩
  have hcap := continuous_prefix_barrier
    (fun s (c : Fin N × Fin N) ↦ |mindRelation (G.state s) c.1 c.2|) (fun _ ↦ Kw)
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
  · exact fun i ↦ integrated_discrepancies P B hB H W ω hres cut inputJump targetJump hc
      ht.1 hbx hKw hX.le hbar (fun s hs i ↦ (hu s (hsub hs) i).1)
      (fun s hs ↦ hmodel s (hsub hs)) (hreturn' ht.2)
      (fun s hs ↦ hnoise s (hsub hs)) (fun s hs i j ↦ (hcap' s (hsub hs) i j).le) i
  · exact fun i j ↦ link_enclosure_prefix P B hB H W ω cut inputJump targetJump hc hsat hres
      ht.1 hU hbx hKw hX.le hbar (fun s hs ↦ hu s (hsub hs))
      (fun s hs ↦ hmodel s (hsub hs)) (hreturn' ht.2)
      (fun s hs ↦ hnoise s (hsub hs)) (hWnoise t ht)
      (fun s hs i j ↦ (hcap' s (hsub hs) i j).le) i j

/-- TR1 T2 for every allowed causal world, on its own noise. The only world
hold is the entry's bounded nonnegative sensory return, for chronological
histories. Solver goodness and the received-stream bound are derived, and no
relation cap, discrepancy, enclosure, native event or probability is assumed.
The innovation implication holds simultaneously at every prefix, almost surely. -/
theorem prefix_certificate {K : Type*} [Fintype K]
    (cut : K → ℝ) (inputJump targetJump : K → Fin N → ℝ) (hc : ∀ k, 0 ≤ cut k)
    (hsat : P.saturated = false) (hres : P.residue = 0) {U X Kw bx bw : ℝ}
    (hU : 0 ≤ U) (hbx : 0 ≤ bx) (hKw : 0 ≤ Kw)
    (hX : 1 - P.activity.g + 2 * bx < X) (hbar : X < P.attention)
    (hu : ∀ s ∈ Icc (0 : ℝ) T, ∀ i, 0 ≤ stepSignal cut inputJump s i ∧
      stepSignal cut inputJump s i ≤ U)
    (hmodel : ∀ s ∈ Icc (0 : ℝ) T, ∀ i,
      normalizedTarget P.activity.σ P.activity.g (stepSignal cut inputJump s) i =
        stepSignal cut targetJump s i)
    (hworld : ∀ᵐ ω ∂B.μ, ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) T →
      ∀ h, ChronologicalHistory h →
      strictPastInput W.world s h ω = stepSignal cut inputJump s)
    (hclose : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, firstOrderMatrix P cut inputJump targetJump i j t +
      linkError P U X Kw (jumpVariation cut targetJump T) bx bw T < Kw) :
    ∀ᵐ ω ∂B.μ,
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i,
        |((E).supportHistory ω).driver s.toNNReal (.inr (.inl i))| ≤ bx) →
      (∀ s ∈ Icc (0 : ℝ) T, ∀ i j,
        |((E).supportHistory ω).driver s.toNNReal (.inl (i, j))| ≤ bw) →
      ∀ t ∈ Icc (0 : ℝ) T,
        (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j| < Kw) ∧
        (∀ i, (∫ s in (0 : ℝ)..t,
          |mindActivity (((E).supportHistory ω).state s) i - stepSignal cut targetJump s i|) ≤
            activityError P X Kw (jumpVariation cut targetJump t) bx t ∧
          (∫ s in (0 : ℝ)..t, |mindTrace (((E).supportHistory ω).state s) i ()-
            expConv P.rate 0 (fun r ↦ stepSignal cut targetJump r i) s|) ≤
            activityError P X Kw (jumpVariation cut targetJump t) bx t) ∧
        (∀ i j, |mindRelation (((E).supportHistory ω).state t) i j-
          firstOrderMatrix P cut inputJump targetJump i j t| ≤
            linkError P U X Kw (jumpVariation cut targetJump t) bx bw t) := by
  filter_upwards [physicalBrownian_good_ae (E).own.data.toPhysicalNoiseData, hworld]
    with ω hgood hw hx hwnoise
  apply prefix_closed P B hB H W T ω cut inputJump targetJump hc hsat hres
    hU hbx hKw hX hbar hu hmodel _ hx hwnoise hclose
  filter_upwards [hw] with s hs hst
  let G := (E).supportHistory ω
  have he := constructed_input_formula (E).own.data.toPhysicalNoiseData s.toNNReal ω
  rw [ite_eq_left hgood] at he
  change G.input s.toNNReal = strictPastInput W.world s.toNNReal
    ((G.toFinite s.toNNReal).coupledHistory false).val ω at he
  have hh := hs hst ((G.toFinite s.toNNReal).coupledHistory false).val
    ((G.toFinite s.toNNReal).coupledHistory false).property
  have he' : G.input s = strictPastInput W.world s
      ((G.toFinite s.toNNReal).coupledHistory false).val ω := by
    simpa only [Real.coe_toNNReal s hst.1] using he
  exact he'.trans hh

end
end MindFormal.PageReductions.Flat
