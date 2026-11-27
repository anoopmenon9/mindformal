import MindFormal.Chapters.Ch07Concepts.ConceptRuns
import MindFormal.Run.NativeWriterKernel
set_option linter.style.header false
set_option linter.style.whitespace false

/-! CC9.5 / AB1.4: the finite signed comparison, including zero damping,
on two existing complete physical runs. The existence of a compatible acquired
case is not asserted by these inequalities. -/
namespace MindFormal.Concepts.L79
noncomputable section
open Set MeasureTheory

def decayIntegral (L H : ℝ) : ℝ := if L = 0 then H else (1 - Real.exp (-(L * H))) / L

theorem signed_write_nonneg_damping {H L γ χ : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L)
    (Z Nz a b : ℝ → ℝ) (hZ : ContinuousOn Z (Icc 0 H))
    (hNc : ContinuousOn Nz (Icc 0 H))
    (ha : IntervalIntegrable a volume 0 H) (hb : IntervalIntegrable b volume 0 H)
    (heq : ∀ t ∈ Icc 0 H, Z t = Z 0 + (∫ w in (0:ℝ)..t, (b w - a w * Z w)) + Nz t)
    (hN0 : Nz 0 = 0) (ha0 : ∀ t ∈ Icc 0 H, 0 ≤ a t)
    (haL : ∀ t ∈ Icc 0 H, a t ≤ L) (hbγ : ∀ t ∈ Icc 0 H, γ ≤ b t)
    (hγ : 0 ≤ γ) (hZ0 : 0 ≤ Z 0) (hχ : ∀ t ∈ Icc 0 H, |Nz t| ≤ χ) :
    Real.exp (-(L * H)) * Z 0 + γ * decayIntegral L H - 2 * χ ≤ Z H := by
  by_cases h0 : L = 0
  · have haeq : ∀ t ∈ Icc 0 H, a t = 0 := fun t ht ↦
      le_antisymm (by simpa [h0] using haL t ht) (ha0 t ht)
    have hi : (∫ w in (0:ℝ)..H, (b w - a w * Z w)) = ∫ w in (0:ℝ)..H, b w := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le hH] at hw
      simp [haeq w hw]
    have hbint : γ * H ≤ ∫ w in (0:ℝ)..H, b w := by
      have h := intervalIntegral.integral_mono_on hH
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ γ) volume 0 H)
        hb hbγ
      simpa [mul_comm] using h
    have hh := heq H ⟨hH, le_rfl⟩
    rw [hi] at hh
    have hn := abs_le.mp (hχ H ⟨hH, le_rfl⟩)
    have hc : 0 ≤ χ := (abs_nonneg _).trans (hχ 0 ⟨le_rfl, hH⟩)
    simp only [h0, decayIntegral, ite_true, zero_mul, neg_zero, Real.exp_zero, one_mul]
    linarith
  · simpa only [decayIntegral, ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)] using
      signed_write_bound hH (lt_of_le_of_ne hL (Ne.symm h0)) Z Nz a b hZ hNc ha hb
        heq hN0 ha0 haL hbγ hγ hZ0 hχ

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def netForcing (G1 G0 : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) : ℝ :=
  nativeWriterForcing G1 i j t - nativeWriterForcing G0 i j t -
    (nativeWriterLoss G1 i j t - nativeWriterLoss G0 i j t) * G0.W t i j

theorem netForcing_integrable (G1 G0 : PhysicalGlobalData N n T Λ) (i j : Fin N)
    {H : ℝ} (hH : 0 ≤ H) : IntervalIntegrable (netForcing G1 G0 i j) volume 0 H := by
  have hw : Continuous (fun t ↦ G0.W t i j) := by
    unfold PhysicalGlobalData.W mindRelation
    fun_prop
  exact ((nativeWriterForcing_integrable G1 i j hH).sub
    (nativeWriterForcing_integrable G0 i j hH)).sub
      (((nativeWriterLoss_integrable G1 i j hH).sub
        (nativeWriterLoss_integrable G0 i j hH)).mul_continuousOn hw.continuousOn)

/-- The sign parameter is +1 for a lower bound and -1 for the reverse bound.
All forcing/loss integrability follows from the native world and complete run. -/
theorem native_signed_bound (G1 G0 : PhysicalGlobalData N n T Λ) (i j : Fin N)
    (sign : ℝ) {H L γ χ : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hZ0 : 0 ≤ sign * (G1.W 0 i j - G0.W 0 i j))
    (ha : ∀ t ∈ Icc 0 H, 0 ≤ nativeWriterLoss G1 i j t ∧ nativeWriterLoss G1 i j t ≤ L)
    (hb : ∀ t ∈ Icc 0 H, γ ≤ sign * netForcing G1 G0 i j t) (hγ : 0 ≤ γ)
    (hχ : ∀ t ∈ Icc 0 H,
      |sign * (G1.driver t.toNNReal (.inl (i,j)) - G0.driver t.toNNReal (.inl (i,j)))| ≤ χ) :
    Real.exp (-(L * H)) * (sign * (G1.W 0 i j - G0.W 0 i j)) +
      γ * decayIntegral L H - 2 * χ ≤ sign * (G1.W H i j - G0.W H i j) := by
  let Z := fun t ↦ sign * (G1.W t i j - G0.W t i j)
  let Nz := fun t : ℝ ↦ sign * (G1.driver t.toNNReal (.inl (i,j)) -
    G0.driver t.toNNReal (.inl (i,j)))
  let b := fun t ↦ sign * netForcing G1 G0 i j t
  have hi1 := physicalGlobal_drift_coordinate_integrable G1 (.inl (i,j)) le_rfl hH
  have hi0 := physicalGlobal_drift_coordinate_integrable G0 (.inl (i,j)) le_rfl hH
  have hz : Continuous Z := by unfold Z PhysicalGlobalData.W mindRelation; fun_prop
  have hn : Continuous Nz := by unfold Nz; fun_prop
  have hD0 : ∀ G : PhysicalGlobalData N n T Λ, G.driver (0 : ℝ).toNNReal (.inl (i,j)) = 0 := by
    intro G
    have he := physicalGlobal_coordinate_equation G 0 le_rfl (.inl (i,j))
    simp only [intervalIntegral.integral_same, add_zero] at he
    linarith
  have heq : ∀ t ∈ Icc 0 H, Z t = Z 0 +
      (∫ w in (0:ℝ)..t, b w - nativeWriterLoss G1 i j w * Z w) + Nz t := by
    intro t ht
    have h1 := physicalGlobal_coordinate_equation G1 t ht.1 (.inl (i,j))
    have h0 := physicalGlobal_coordinate_equation G0 t ht.1 (.inl (i,j))
    simp only [add_zero] at h1 h0
    have hsub : uIcc 0 t ⊆ uIcc 0 H := by
      rw [uIcc_of_le ht.1, uIcc_of_le hH]
      exact Icc_subset_Icc le_rfl ht.2
    have hi : (∫ w in (0:ℝ)..t, b w - nativeWriterLoss G1 i j w * Z w) =
        sign * ((∫ w in (0:ℝ)..t, assembledDrift G1.data
          (G1.input w) (G1.pulse w) (G1.state w) (.inl (i,j))) -
          ∫ w in (0:ℝ)..t, assembledDrift G0.data
          (G0.input w) (G0.pulse w) (G0.state w) (.inl (i,j))) := by
      rw [← intervalIntegral.integral_sub (hi1.mono_set hsub) (hi0.mono_set hsub),
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro w _
      dsimp only
      rw [nativeWriter_drift, nativeWriter_drift]
      dsimp only [b, Z, netForcing]
      ring
    rw [hi]
    dsimp only [Z, Nz, PhysicalGlobalData.W, mindRelation]
    linear_combination sign * h1 - sign * h0
  apply signed_write_nonneg_damping hH hL Z Nz (nativeWriterLoss G1 i j) b
    hz.continuousOn hn.continuousOn (nativeWriterLoss_integrable G1 i j hH)
    ((netForcing_integrable G1 G0 i j hH).const_mul sign) heq
    (by dsimp only [Nz]; rw [hD0 G1, hD0 G0]; ring)
    (fun t ht ↦ (ha t ht).1) (fun t ht ↦ (ha t ht).2) hb hγ hZ0 hχ


/-- The source clamp is valid for every real zeta, including negative zeta. -/
theorem clamped_coefficient {m1 m0 f0 u γ d0 M ζ : ℝ}
    (hm : γ ≤ m1 - m0) (hf : d0 ≤ f0) (hu : -ζ ≤ u)
    (hm0 : 0 ≤ m1) (hmM : m1 ≤ M) (hγ : 0 ≤ γ) (hd : 0 ≤ d0) :
    γ * d0 - M * max ζ 0 ≤ (m1-m0) * f0 + m1 * u := by
  have hz : 0 ≤ max ζ 0 := le_max_right _ _
  have hu' : -max ζ 0 ≤ u := (neg_le_neg (le_max_left _ _)).trans hu
  have hp : γ * d0 ≤ (m1-m0) * f0 :=
    mul_le_mul hm hf hd (hγ.trans hm)
  have hn : -(M * max ζ 0) ≤ m1 * u := by
    calc
      _ ≤ m1 * (-max ζ 0) := by nlinarith [mul_le_mul_of_nonneg_right hmM hz]
      _ ≤ m1 * u := mul_le_mul_of_nonneg_left hu' hm0
  linarith

def sourceBracket (G : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) : ℝ :=
  writerForcing G.data.β 1 (G.p t j)
    (G.data.drive (G.input t i) (G.pulse t i) (mindValue (G.state t) i))
    (∑ l ∈ Finset.univ.erase j, G.W t i l * G.x t l) (G.x t i) -
    writerLoss G.data.β 1 (G.p t j) (G.x t j) (G.x t i) * G.W t i j

def sourceRemainder (G1 G0 : PhysicalGlobalData N n T Λ)
    (i j : Fin N) (t : ℝ) : ℝ :=
  writerForcing G1.data.β 1 (G1.p t j)
    (G1.data.drive (G1.input t i) (G1.pulse t i) (mindValue (G1.state t) i))
    (∑ l ∈ Finset.univ.erase j, G1.W t i l * G1.x t l) (G1.x t i) -
  writerForcing G0.data.β 1 (G0.p t j)
    (G0.data.drive (G0.input t i) (G0.pulse t i) (mindValue (G0.state t) i))
    (∑ l ∈ Finset.univ.erase j, G0.W t i l * G0.x t l) (G0.x t i) -
  (writerLoss G1.data.β 1 (G1.p t j) (G1.x t j) (G1.x t i) -
    writerLoss G0.data.β 1 (G0.p t j) (G0.x t j) (G0.x t i)) * G0.W t i j

theorem native_net_split (G1 G0 : PhysicalGlobalData N n T Λ) (i j : Fin N) (t : ℝ) :
    netForcing G1 G0 i j t =
      (G1.gain t - G0.gain t) * sourceBracket G0 i j t +
        G1.gain t * sourceRemainder G1 G0 i j t := by
  simp only [netForcing, nativeWriterForcing, nativeWriterLoss, sourceBracket,
    sourceRemainder, writerForcing, writerLoss]
  ring

/-- CC9.5 on full paths; sign=1 is the lower direction and sign=-1 the reverse.
No forcing or damping integrability is supplied, and zeta is not restricted. -/
theorem native_clamped_bound (G1 G0 : PhysicalGlobalData N n T Λ) (i j : Fin N)
    (sign : ℝ) {H L γ d0 M ζ χ : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hγ : 0 < γ) (hd : 0 < d0) (hc : 0 < γ*d0-M*max ζ 0)
    (hZ0 : G1.W 0 i j = G0.W 0 i j)
    (hm : ∀ t ∈ Icc 0 H, γ ≤ G1.gain t-G0.gain t)
    (hm0 : ∀ t ∈ Icc 0 H, 0 ≤ G1.gain t ∧ G1.gain t ≤ M)
    (hf : ∀ t ∈ Icc 0 H, d0 ≤ sign * sourceBracket G0 i j t)
    (hu : ∀ t ∈ Icc 0 H, -ζ ≤ sign * sourceRemainder G1 G0 i j t)
    (ha : ∀ t ∈ Icc 0 H, 0 ≤ nativeWriterLoss G1 i j t ∧ nativeWriterLoss G1 i j t ≤ L)
    (hχ : ∀ t ∈ Icc 0 H,
      |sign * (G1.driver t.toNNReal (.inl (i,j)) - G0.driver t.toNNReal (.inl (i,j)))| ≤ χ) :
    (γ*d0-M*max ζ 0) * decayIntegral L H - 2*χ ≤
      sign * (G1.W H i j-G0.W H i j) := by
  have hb : ∀ t ∈ Icc 0 H, γ*d0-M*max ζ 0 ≤ sign * netForcing G1 G0 i j t := by
    intro t ht
    rw [native_net_split]
    have h := clamped_coefficient (hm t ht) (hf t ht) (hu t ht)
      (hm0 t ht).1 (hm0 t ht).2 hγ.le hd.le
    nlinarith only [h]
  simpa only [hZ0, sub_self, mul_zero, add_zero, zero_add] using
    native_signed_bound G1 G0 i j sign hH hL (by rw [hZ0]; simp) ha hb hc.le hχ

/-- A source-permitted zero-row seed gives a strict incoming direction without
assuming a final bank or a final net-forcing gap. -/
theorem zero_row_seed_direction {β E b m1 m0 c1 c0 mlo mhi cp cm : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hE : 0 ≤ E) (hb : 0 < b)
    (hlo : 0 < mlo) (hm1 : mlo ≤ m1) (hm0lo : mlo ≤ m0) (hm0 : m0 ≤ mhi)
    (hcp : cp ≤ c1) (hcm : c0 ≤ cm) (hcp0 : 0 ≤ cp)
    (hgap : mhi*cm < mlo*cp) (hc0 : 0 ≤ c0) :
    0 < ((1-β)*E+β*b) * (mlo*cp-mhi*cm) ∧
      ((1-β)*E+β*b) * (mlo*cp-mhi*cm) ≤
        writerForcing β m1 c1 E 0 b - writerForcing β m0 c0 E 0 b := by
  have hs : 0 < (1-β)*E+β*b :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hE) (mul_pos hβ hb)
  have hp : mlo*cp ≤ m1*c1 := mul_le_mul hm1 hcp hcp0 (hlo.le.trans hm1)
  have hn : m0*c0 ≤ mhi*cm := by
    calc
      m0*c0 ≤ mhi*c0 := mul_le_mul_of_nonneg_right hm0 hc0
      _ ≤ mhi*cm := by
        have hmi : 0 ≤ mhi := hlo.le.trans (hm0lo.trans hm0)
        exact mul_le_mul_of_nonneg_left hcm hmi
  constructor
  · exact mul_pos hs (sub_pos.mpr hgap)
  · simp only [writerForcing]
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub hp hn) hs.le]


/-- A blank return edge can write while the other receiver links remain in the
surprise. Positivity of the complete surprise/receiver term is kept explicit. -/
theorem blank_return_direction {β m presence e prediction activity : ℝ}
    (hm : 0 < m) (hp : 0 < presence)
    (hterm : 0 < (1-β)*(e-prediction)+β*activity) :
    0 < writerForcing β m presence e prediction activity := by
  exact mul_pos (mul_pos hm hp) hterm

/-- Numerical compatibility of the signed coefficient corner, including negative
zeta; this is a coefficient case, not a constructed live native experiment. -/
theorem negative_zeta_coefficient_case :
    (9/10 : ℝ)*(9/10)-3*max (-9/10) 0 = 81/100 ∧
      0 < (9/10 : ℝ)*(9/10)-3*max (-9/10) 0 ∧
      (9/10 : ℝ)*(9/10)-3*max (-9/10) 0 ≤ (2-1)*1+2*1 := by
  norm_num

end
end MindFormal.Concepts.L79
