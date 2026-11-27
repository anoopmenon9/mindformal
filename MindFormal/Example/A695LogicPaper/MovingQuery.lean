import MindFormal.Example.A617Judgment.EpisodeVectorRestContraction

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.MovingQuery
noncomputable section
open Set MeasureTheory A617Judgment A617Judgment.Episodes A617Judgment.EpisodeFamily
open scoped BigOperators
variable {N : ℕ}

theorem input_error {σ du : ℝ} (hσ : 0 < σ) (g : ℝ)
    (G : Fin N → Fin N → ℝ) (u v x : Fin N → ℝ)
    (hu : ∀ i,|u i-v i| ≤ du) (i : Fin N) :
    |VectorQuery.field σ g G u x i-VectorQuery.field σ g G v x i| ≤ N*du/σ := by
  have hp (j : Fin N) : |VectorQuery.raw G u x j-VectorQuery.raw G v x j| ≤ du := by
    apply (abs_max_sub_max_le_abs _ _ 0).trans
    simpa only [add_sub_add_right_eq_sub] using hu j
  have he := normalizedTarget_lipschitz (g := g) hσ (VectorQuery.raw G u x)
    (VectorQuery.raw G v x) (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _) i
  have hs : ∑ j,|VectorQuery.raw G u x j-VectorQuery.raw G v x j| ≤ N*du := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hp j
  exact he.trans (by
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ σ⁻¹)
    simpa only [div_eq_mul_inv,mul_comm,mul_one] using hh)

/-- The native reflected activity tracks a frozen endpoint query while
the input moves. The extra term is derived from the complete pool; all
relation writes and the original activity innovation remain in the bill. -/
theorem contraction (P : Parameters) (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data=canonicalPresenceData (mind P).drift)
    {a h X D M b X0 du : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (hD : 0 ≤ D) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hX0 : 0 ≤ X0) (hdu : 0 ≤ du)
    (G : Fin N → Fin N → ℝ) (u : Fin N → ℝ)
    (hrow : ∀ i,∑ j,|G i j| ≤ M) (hL : VectorQuery.rate N P.activity.σ M < 1)
    (z : Fin N → ℝ) (hz : VectorQuery.field P.activity.σ P.activity.g G u z=z)
    (hstart : ∀ i,|mindActivity (R.state a) i-z i| ≤ X0)
    (hnoise : ∀ r ∈ Icc a (a+h),∀ i,
      |R.driver r.toNNReal (.inr (.inl i))-R.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (hu : ∀ r ∈ Ioc a (a+h),∀ i,|R.input r i-u i| ≤ du)
    (hq : ∀ r ∈ Ioc a (a+h),R.pulse r=0)
    (hx : ∀ r ∈ Icc a (a+h),∀ i,mindActivity (R.state r) i ≤ X)
    (hW : ∀ r ∈ Icc a (a+h),∀ i j,|mindRelation (R.state r) i j-G i j| ≤ D) :
    ∀ t ∈ Icc 0 h,∀ i,
      |mindActivity (R.state (a+t)) i-z i| ≤
        X0*Real.exp (-P.activity.ν*(1-VectorQuery.rate N P.activity.σ M)*t)+
          (N*(N+1)*X*D/P.activity.σ+N*du/P.activity.σ+2*b)/
            (1-VectorQuery.rate N P.activity.σ M) := by
  have hσ := P.activity.σ_pos
  have hL0 : 0 ≤ VectorQuery.rate N P.activity.σ M := by
    unfold VectorQuery.rate
    positivity
  have hν : R.data.activity.ν=P.activity.ν := by rw [hd]; rfl
  have htarget (r : ℝ) (hr : r ∈ Ioc a (a+h)) (i : Fin N) :
      |R.target i r-z i| ≤
        N*(N+1)*X*D/P.activity.σ+N*du/P.activity.σ+
          VectorQuery.rate N P.activity.σ M*‖fun j ↦ mindActivity (R.state r) j-z j‖ := by
    have hc := VectorQuery.coefficient_error (flat P) rfl (R.state r) G (R.input r)
      (R.realPath r).property (hx r ⟨hr.1.le,hr.2⟩) (hW r ⟨hr.1.le,hr.2⟩) i
    have he : |R.target i r-
        VectorQuery.field P.activity.σ P.activity.g G (R.input r) (mindActivity (R.state r)) i| ≤
          N*(N+1)*X*D/P.activity.σ := by
      unfold PhysicalGlobalData.target
      rw [hq r hr,hd]
      exact hc.trans_eq (by
        change (N+1)*N*X*D/P.activity.σ=N*(N+1)*X*D/P.activity.σ
        ring)
    have hi := input_error hσ P.activity.g G (R.input r) u (mindActivity (R.state r))
      (hu r hr) i
    have hl := VectorQuery.field_lipschitz hσ hM P.activity.g G u hrow
      (mindActivity (R.state r)) z
    have hv : mindActivity (R.state r)-z=(fun j ↦ mindActivity (R.state r) j-z j) := rfl
    rw [hv] at hl
    have hn := norm_le_pi_norm
      (VectorQuery.field P.activity.σ P.activity.g G u (mindActivity (R.state r))-
        VectorQuery.field P.activity.σ P.activity.g G u z) i
    have hlc : |VectorQuery.field P.activity.σ P.activity.g G u
        (mindActivity (R.state r)) i-z i| ≤
        VectorQuery.rate N P.activity.σ M*‖fun j ↦ mindActivity (R.state r) j-z j‖ := by
      have hh := hn.trans hl
      simpa only [Real.norm_eq_abs,Pi.sub_apply,hz] using hh
    have htri := (abs_sub_le (R.target i r)
      (VectorQuery.field P.activity.σ P.activity.g G (R.input r) (mindActivity (R.state r)) i)
      (z i)).trans (add_le_add he ((abs_sub_le _
        (VectorQuery.field P.activity.σ P.activity.g G u (mindActivity (R.state r)) i)
        _).trans (add_le_add hi hlc)))
    linarith
  have hc := sharp_query_enclosure R ha hh
    (by positivity : 0 ≤ N*(N+1)*X*D/P.activity.σ+N*du/P.activity.σ)
    hL0 hL hb hX0 z hstart hnoise htarget
  simpa only [hν] using hc

end
end MindFormal.A695LogicPaper.MovingQuery
