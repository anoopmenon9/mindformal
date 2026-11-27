import MindFormal.Example.A705SupportPrograms.ReturnAct

set_option linter.style.header false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! The adjoint representation of the projected linear response. With the
transposed Jacobian, the backward equation `p' = -Aᵀ p`, `p(t*) = ∇O_j` gives,
for every continuous forcing `w` with `w(0) = 0`,
`O_j(z(t*)) = ⟨∇O_j, w(t*)⟩ + ∫₀^{t*} ⟨Aᵀ p, w⟩`. -/
namespace MindFormal.A705SupportPrograms.Return
noncomputable section
open Set MeasureTheory Metric ResponsiveSearch Filter Topology
open scoped NNReal BigOperators
attribute [local instance] Classical.propDecidable

/-- The coordinate pairing. -/
def pair (p v : Coord → ℝ) : ℝ := ∑ c, p c * v c

theorem pair_sub (p v w : Coord → ℝ) : pair p (v - w) = pair p v - pair p w := by
  simp only [pair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pair_zero (p : Coord → ℝ) : pair p 0 = 0 := by simp [pair]

theorem expand (M : (Coord → ℝ) →L[ℝ] (Coord → ℝ)) (v : Coord → ℝ) (d : Coord) :
    M v d = ∑ c, v c * M (Pi.single c 1) d := by
  have hv : v = ∑ c, v c • (Pi.single c (1 : ℝ) : Coord → ℝ) := by
    funext e
    rw [Finset.sum_apply, Finset.sum_eq_single e (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, Finset.sum_apply]

/-- The transpose of a coordinate operator. -/
def trMap (M : (Coord → ℝ) →L[ℝ] (Coord → ℝ)) : (Coord → ℝ) →L[ℝ] (Coord → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p c ↦ ∑ d, p d * M (Pi.single c 1) d
      map_add' := fun p q ↦ by funext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r p ↦ by
        funext c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }

theorem trMap_apply (M : (Coord → ℝ) →L[ℝ] (Coord → ℝ)) (p : Coord → ℝ) (c : Coord) :
    trMap M p c = ∑ d, p d * M (Pi.single c 1) d := rfl

/-- Transposition is linear in the operator. -/
def trLin : ((Coord → ℝ) →L[ℝ] (Coord → ℝ)) →ₗ[ℝ] ((Coord → ℝ) →L[ℝ] (Coord → ℝ)) where
  toFun := trMap
  map_add' M N := ContinuousLinearMap.ext fun p ↦ funext fun c ↦ by
    simp [trMap_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r M := ContinuousLinearMap.ext fun p ↦ funext fun c ↦ by
    simp only [trMap_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d _; ring

/-- Transposition as a continuous map on the finite-dimensional operator space. -/
def trL : ((Coord → ℝ) →L[ℝ] (Coord → ℝ)) →L[ℝ] ((Coord → ℝ) →L[ℝ] (Coord → ℝ)) :=
  LinearMap.toContinuousLinearMap trLin

theorem trL_apply (M : (Coord → ℝ) →L[ℝ] (Coord → ℝ)) : trL M = trMap M := rfl

theorem pair_tr (M : (Coord → ℝ) →L[ℝ] (Coord → ℝ)) (p v : Coord → ℝ) :
    pair (trL M p) v = pair p (M v) := by
  simp only [pair, trL_apply, trMap_apply, Finset.sum_mul]
  simp_rw [expand M v, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro c _
  ring

/-- The gradient of the projected score. -/
def sv : Coord → ℝ := fun c ↦ scoreL (Pi.single c 1)

theorem score_pair (v : Coord → ℝ) : scoreL v = pair sv v := by
  have hv : v = ∑ c, v c • (Pi.single c (1 : ℝ) : Coord → ℝ) := by
    funext e
    rw [Finset.sum_apply, Finset.sum_eq_single e (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
    simp
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, pair, sv, mul_comm]

/-- The time-reversed transposed Jacobian. -/
def At (τ : ℝ) : (Coord → ℝ) →L[ℝ] (Coord → ℝ) := trL (Ajac (C.tstar - τ))

theorem At_continuous : Continuous At :=
  trL.continuous.comp (Ajac_continuous.comp (continuous_const.sub continuous_id))

/-- A bound for the transposed Jacobian. -/
def Kt : ℝ≥0 := ⟨‖trL‖ * loc.L, mul_nonneg (norm_nonneg _) loc.hL⟩

theorem At_bound (τ : ℝ) : ‖At τ‖ ≤ Kt :=
  (trL.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Ajac_bound _) (norm_nonneg _))

/-- The forcing of the shifted adjoint equation. -/
def wA (τ : ℝ) : Coord → ℝ := ∫ σ in (0 : ℝ)..τ, At σ sv

theorem wA_continuous : Continuous wA :=
  intervalIntegral.continuous_primitive (fun _ _ ↦ (At_continuous.clm_apply continuous_const).intervalIntegrable _ _) 0

theorem adj_exists : ∃ u : ℝ → Coord → ℝ, Continuous u ∧ u 0 = 0 ∧
    ∀ t ∈ Icc (0 : ℝ) C.tstar, u t = (∫ s in (0 : ℝ)..t, At s (u s)) + wA t :=
  ResponsivePerturbation.linear_equation_exists C.tstar C.ht0.le At At_continuous Kt
    (fun t _ ↦ At_bound t) wA wA_continuous (by simp [wA])

/-- The time-reversed adjoint. -/
def Padj (τ : ℝ) : Coord → ℝ := sv + Classical.choose adj_exists τ

theorem Padj_continuous : Continuous Padj :=
  continuous_const.add (Classical.choose_spec adj_exists).1

theorem Padj_zero : Padj 0 = sv := by
  simp [Padj, (Classical.choose_spec adj_exists).2.1]

theorem Padj_eq (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) C.tstar) :
    Padj τ = sv + ∫ σ in (0 : ℝ)..τ, At σ (Padj σ) := by
  obtain ⟨hc, -, he⟩ := Classical.choose_spec adj_exists
  have hi1 : IntervalIntegrable (fun σ ↦ At σ (Classical.choose adj_exists σ)) volume 0 τ :=
    (At_continuous.clm_apply hc).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun σ ↦ At σ sv) volume 0 τ :=
    (At_continuous.clm_apply continuous_const).intervalIntegrable _ _
  have : (∫ σ in (0 : ℝ)..τ, At σ (Padj σ)) =
      (∫ σ in (0 : ℝ)..τ, At σ (Classical.choose adj_exists σ)) + wA τ := by
    rw [wA, ← intervalIntegral.integral_add hi1 hi2]
    apply intervalIntegral.integral_congr
    intro σ _
    simp only [Padj, map_add]; abel
  rw [this, Padj, he τ hτ]

theorem Padj_deriv (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) C.tstar) :
    HasDerivAt Padj (At τ (Padj τ)) τ := by
  have hev : Padj =ᶠ[𝓝 τ] fun τ ↦ sv + ∫ σ in (0 : ℝ)..τ, At σ (Padj σ) := by
    filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with u hu
    exact Padj_eq u ⟨hu.1.le, hu.2.le⟩
  have hd := ((At_continuous.clm_apply Padj_continuous).integral_hasStrictDerivAt 0 τ).hasDerivAt
  exact (hd.const_add sv).congr_of_eventuallyEq hev

/-- The adjoint covector along the window. -/
def padj (s : ℝ) : Coord → ℝ := Padj (C.tstar - s)

/-- The kernel paired with the forcing path. -/
def qk (s : ℝ) : Coord → ℝ := trL (Ajac s) (padj s)

theorem padj_continuous : Continuous padj := Padj_continuous.comp (continuous_const.sub continuous_id)

theorem qk_continuous : Continuous qk :=
  (trL.continuous.comp Ajac_continuous).clm_apply padj_continuous

theorem padj_deriv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) C.tstar) :
    HasDerivAt padj (-qk s) s := by
  have hτ : C.tstar - s ∈ Ioo (0 : ℝ) C.tstar := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2 : HasDerivAt (fun x : ℝ ↦ C.tstar - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub C.tstar
  have h := (Padj_deriv _ hτ).scomp s h2
  have he : (C.tstar - (C.tstar - s)) = s := by ring
  refine h.congr_deriv ?_
  simp only [At, he, neg_one_smul, qk, padj]

theorem pair_hasDerivAt {f g : ℝ → Coord → ℝ} {f' g' : Coord → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun s ↦ pair (f s) (g s)) (pair f' (g s) + pair (f s) g') s := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun c _ ↦
    (hasDerivAt_pi.mp hf c).mul (hasDerivAt_pi.mp hg c))
  convert h using 1
  · funext x; simp [pair]
  · simp [pair, Finset.sum_add_distrib]

/-- The adjoint representation of the projected linear response. -/
theorem represent (w : ℝ → Coord → ℝ) (hw : Continuous w) (hw0 : w 0 = 0) :
    scoreL (linSol w C.tstar) = pair sv (w C.tstar) + ∫ s in (0 : ℝ)..C.tstar, pair (qk s) (w s) := by
  obtain ⟨hzc, hz0, hzeq⟩ := linSol_spec w hw hw0
  have hT : C.tstar < loc.T0 := C.htδ.trans_le C.hδT
  set z := linSol w with hz
  let y : ℝ → Coord → ℝ := fun t ↦ z t - w t
  have hyeq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) loc.T0) : y t = ∫ s in (0 : ℝ)..t, Ajac s (z s) := by
    simp only [y]; rw [hzeq t ht]; abel
  have hyc : Continuous y := hzc.sub hw
  have hy0 : y 0 = 0 := by simp [y, z, hz0, hw0]
  have hyd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) loc.T0) : HasDerivAt y (Ajac t (z t)) t := by
    have hev : y =ᶠ[𝓝 t] fun t ↦ ∫ s in (0 : ℝ)..t, Ajac s (z s) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact hyeq u ⟨hu.1.le, hu.2.le⟩
    exact ((Ajac_continuous.clm_apply hzc).integral_hasStrictDerivAt 0 t).hasDerivAt.congr_of_eventuallyEq hev
  let φ : ℝ → ℝ := fun s ↦ pair (padj s) (y s)
  have hφd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) C.tstar) : HasDerivAt φ (pair (qk s) (w s)) s := by
    have h := pair_hasDerivAt (padj_deriv s hs) (hyd s ⟨hs.1, hs.2.trans hT⟩)
    convert h using 1
    have h1 : pair (-qk s) (y s) = -pair (padj s) (Ajac s (y s)) := by
      rw [← pair_tr]; simp [pair, qk]
    rw [h1, qk, pair_tr]
    have h2 : z s = y s + w s := by simp [y]
    rw [h2, map_add]
    simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hφc : ContinuousOn φ (Icc 0 C.tstar) :=
    (continuous_finsetSum _ fun c _ ↦ ((continuous_apply c).comp padj_continuous).mul
      ((continuous_apply c).comp hyc)).continuousOn
  have hint : IntervalIntegrable (fun s ↦ pair (qk s) (w s)) volume 0 C.tstar :=
    (continuous_finsetSum _ fun c _ ↦ ((continuous_apply c).comp qk_continuous).mul
      ((continuous_apply c).comp hw)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le C.ht0.le hφc hφd hint
  have hpt : padj C.tstar = sv := by simp [padj, Padj_zero]
  simp only [φ, hpt, hy0, pair_zero, sub_zero] at hftc
  rw [hftc, score_pair]
  have : z C.tstar = w C.tstar + y C.tstar := by simp [y]
  change pair sv (z C.tstar) = _
  rw [this]
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

end
end MindFormal.A705SupportPrograms.Return
