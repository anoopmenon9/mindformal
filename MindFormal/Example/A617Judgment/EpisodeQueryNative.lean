import MindFormal.Example.A617Judgment.EpisodeQueryComparison
import MindFormal.Example.A617Judgment.EpisodeRelation
set_option linter.style.header false

/-! The actual signed moving matrix discharges the query target estimate
before comparison with the separately constructed Volterra path. -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped BigOperators
variable {N : ℕ}

theorem native_query_enclosure (P : Parameters) (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (mind P).drift)
    {a h X D M b X0 : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (hD : 0 ≤ D) (hM : 0 ≤ M) (hb : 0 ≤ b) (hX0 : 0 ≤ X0)
    (G : Fin N → Fin N → ℝ) (e : Fin N)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N P.activity.σ M < 1)
    (y : C(ℝ, Fin N → ℝ))
    (hy : ∀ t ∈ Icc 0 h, ∀ i,
      y t i = expConv P.activity.ν 0 (fun s ↦ field P.activity.σ P.activity.g G e (y s) i) t)
    (hstart : ∀ i, |mindActivity (R.state a) i| ≤ X0)
    (hnoise : ∀ r ∈ Icc a (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b)
    (hu : ∀ r ∈ Ioc a (a + h), R.input r = Pi.single e P.activity.σ)
    (hq : ∀ r ∈ Ioc a (a + h), R.pulse r = 0)
    (hx : ∀ r ∈ Icc a (a + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hW : ∀ r ∈ Icc a (a + h), ∀ i j, |mindRelation (R.state r) i j - G i j| ≤ D) :
    ∀ t ∈ Icc 0 h, ∀ i,
      |mindActivity (R.state (a+t)) i-y t i| ≤
        (X0+N*(N+1)*X*D/P.activity.σ+2*b)/(1-rate N P.activity.σ M) := by
  have hσ := P.activity.σ_pos
  have hL0 : 0 ≤ rate N P.activity.σ M := by unfold rate; positivity
  have hFc := (contract hσ hM P.activity.g G e hrow hL).2.continuous
  have hν : R.data.activity.ν = P.activity.ν := by rw [hd]; rfl
  have htarget (r : ℝ) (hr : r ∈ Ioc 0 h) (i : Fin N) :
      |R.target i (a+r)-field P.activity.σ P.activity.g G e (y r) i| ≤
        N*(N+1)*X*D/P.activity.σ+
          rate N P.activity.σ M*‖fun j ↦ mindActivity (R.state (a+r)) j-y r j‖ := by
    have har : a+r ∈ Ioc a (a+h) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have hc := coefficient_error (flat P) rfl (R.state (a+r)) G e
      (R.realPath (a+r)).property (hx (a+r) ⟨har.1.le,har.2⟩)
      (hW (a+r) ⟨har.1.le,har.2⟩) i
    have hin : (Pi.single e P.activity.σ : Fin N → ℝ) =
        fun j ↦ if j=e then P.activity.σ else 0 := by
      funext j
      by_cases hj : j=e <;> simp [hj]
    have he : |R.target i (a+r)-
        field P.activity.σ P.activity.g G e (mindActivity (R.state (a+r))) i| ≤
          N*(N+1)*X*D/P.activity.σ := by
      unfold PhysicalGlobalData.target
      rw [hu (a+r) har,hq (a+r) har,hd,hin]
      exact hc.trans_eq (by
        change (N+1)*N*X*D/P.activity.σ = N*(N+1)*X*D/P.activity.σ
        ring)
    have hl := field_lipschitz hσ hM P.activity.g G e hrow
      (mindActivity (R.state (a+r))) (y r)
    have hn := norm_le_pi_norm
      (field P.activity.σ P.activity.g G e (mindActivity (R.state (a+r)))-
        field P.activity.σ P.activity.g G e (y r)) i
    have hv : mindActivity (R.state (a+r))-y r =
        fun j ↦ mindActivity (R.state (a+r)) j-y r j := by
      funext j
      rfl
    rw [hv] at hl
    have hlc : |field P.activity.σ P.activity.g G e (mindActivity (R.state (a+r))) i-
        field P.activity.σ P.activity.g G e (y r) i| ≤
        rate N P.activity.σ M*‖fun j ↦ mindActivity (R.state (a+r)) j-y r j‖ := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using hn.trans hl
    exact (abs_sub_le _
      (field P.activity.σ P.activity.g G e (mindActivity (R.state (a+r))) i) _).trans
        (add_le_add he hlc)
  have hc := native_trajectory_enclosure R ha hh hL0 hL
    (by positivity : 0 ≤ N*(N+1)*X*D/P.activity.σ) hb hX0
    (field P.activity.σ P.activity.g G e) hFc y
    (by simpa only [hν] using hy) hstart hnoise htarget
  exact hc

end
end MindFormal.A617Judgment.EpisodeFamily
