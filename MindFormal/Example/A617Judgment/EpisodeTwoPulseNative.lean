import MindFormal.Example.A617Judgment.EpisodeTwoPulsePicard
set_option linter.style.header false

/-! Full moving II and the original reflected activity process compared
directly with PN3's second iterate. Its residual costs a_R L^2/(1-L). -/
namespace MindFormal.A617Judgment.EpisodeFamily
noncomputable section
open Set MeasureTheory Episodes PageReductions.Query
open scoped BigOperators
variable {N : ℕ}

theorem native_second_pulse_enclosure (P : Parameters)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (mind P).drift)
    {v h H X D M b X0 : ℝ} (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (hD : 0 ≤ D) (hM : 0 ≤ M) (hb : 0 ≤ b) (hX0 : 0 ≤ X0)
    (hga : P.activity.g ≤ 1 / 2) (G : Fin N → Fin N → ℝ) (a bport : Fin N)
    (hrow : ∀ i, ∑ j, |G i j| ≤ M) (hL : rate N P.activity.σ M < 1)
    (hstart : ∀ i, |mindActivity (R.state v) i| ≤ X0)
    (hnoise : ∀ r ∈ Icc v (v + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver v.toNNReal (.inr (.inl i))| ≤ b)
    (hu : ∀ r ∈ Ioc v (v + h), R.input r =
      Pi.single (if r - v ≤ H then a else bport) P.activity.σ)
    (hq : ∀ r ∈ Ioc v (v + h), R.pulse r = 0)
    (hx : ∀ r ∈ Icc v (v + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hW : ∀ r ∈ Icc v (v + h), ∀ i j, |mindRelation (R.state r) i j - G i j| ≤ D) :
    ∀ t ∈ Icc 0 h, ∀ i,
      |mindActivity (R.state (v+t)) i-
        secondPulse (ν := P.activity.ν) (g := P.activity.g) P.activity.σ_pos hM G hrow hL a bport
            H t i| ≤
      (X0+N*(N+1)*X*D/P.activity.σ+2*b)/(1-rate N P.activity.σ M)+
        (1/2-P.activity.g)*(rate N P.activity.σ M)^2/(1-rate N P.activity.σ M) := by
  have hσ := P.activity.σ_pos
  have hL0 : 0 ≤ rate N P.activity.σ M := by unfold rate; positivity
  let L := rate N P.activity.σ M
  let y := secondPulse (ν := P.activity.ν) (g := P.activity.g) hσ hM G hrow hL a bport H
  have hν : R.data.activity.ν = P.activity.ν := by rw [hd]; rfl
  have htarget (r : ℝ) (hr : r ∈ Ioc 0 h) (i : Fin N) :
      |R.target i (v+r)-pulseField P.activity.σ P.activity.g G a bport H r
        (firstPulse P.activity.ν P.activity.σ P.activity.g G a bport H r) i| ≤
      (N*(N+1)*X*D/P.activity.σ+(1/2-P.activity.g)*L^2)+
        L*‖fun j ↦ mindActivity (R.state (v+r)) j-y r j‖ := by
    let e := if r ≤ H then a else bport
    have heq (z : Fin N → ℝ) : pulseField P.activity.σ P.activity.g G a bport H r z =
        field P.activity.σ P.activity.g G e z := by
      dsimp only [pulseField,e]
      split_ifs <;> rfl
    rw [heq]
    have hvr : v+r ∈ Ioc v (v+h) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have hc := coefficient_error (flat P) rfl (R.state (v+r)) G e
      (R.realPath (v+r)).property (hx (v+r) ⟨hvr.1.le,hvr.2⟩)
      (hW (v+r) ⟨hvr.1.le,hvr.2⟩) i
    have hin : (Pi.single e P.activity.σ : Fin N → ℝ) =
        fun j ↦ if j=e then P.activity.σ else 0 := by
      funext j
      by_cases hj : j=e <;> simp [hj]
    have hu' : R.input (v+r) = Pi.single e P.activity.σ := by
      simpa only [add_sub_cancel_left] using hu (v+r) hvr
    have he : |R.target i (v+r)-
        field P.activity.σ P.activity.g G e (mindActivity (R.state (v+r))) i| ≤
        N*(N+1)*X*D/P.activity.σ := by
      unfold PhysicalGlobalData.target
      rw [hu',hq (v+r) hvr,hd,hin]
      exact hc.trans_eq (by
        change (N+1)*N*X*D/P.activity.σ=N*(N+1)*X*D/P.activity.σ
        ring)
    have hfirst := secondPulse_first_error P.activity.ν_pos hσ P.activity.g_pos.le hga
      hr.1.le hM G hrow hL a bport H
    have hnorm : ‖mindActivity (R.state (v+r))-
        firstPulse P.activity.ν P.activity.σ P.activity.g G a bport H r‖ ≤
        ‖fun j ↦ mindActivity (R.state (v+r)) j-y r j‖+(1/2-P.activity.g)*L := by
      have heq : mindActivity (R.state (v+r))-
          firstPulse P.activity.ν P.activity.σ P.activity.g G a bport H r =
          (mindActivity (R.state (v+r))-y r)+
            (y r-firstPulse P.activity.ν P.activity.σ P.activity.g G a bport H r) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add le_rfl hfirst)
    have hl := (norm_le_pi_norm (field P.activity.σ P.activity.g G e
      (mindActivity (R.state (v+r)))-field P.activity.σ P.activity.g G e
        (firstPulse P.activity.ν P.activity.σ P.activity.g G a bport H r)) i).trans
      ((field_lipschitz hσ hM P.activity.g G e hrow _ _).trans
        (mul_le_mul_of_nonneg_left hnorm hL0))
    have htri := (abs_sub_le (R.target i (v+r))
      (field P.activity.σ P.activity.g G e (mindActivity (R.state (v+r))) i)
      (field P.activity.σ P.activity.g G e
        (firstPulse P.activity.ν P.activity.σ P.activity.g G a bport H r) i)).trans
      (add_le_add he (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using hl))
    convert htri using 1 ; dsimp only [L] ; ring
  have hn := native_forcing_enclosure R hv hh hL0 hL
    (add_nonneg (by positivity : 0 ≤ N*(N+1)*X*D/P.activity.σ)
      (mul_nonneg (by linarith : 0 ≤ 1/2-P.activity.g) (sq_nonneg L))) hb hX0
    (fun r ↦ pulseField P.activity.σ P.activity.g G a bport H r
      (firstPulse P.activity.ν P.activity.σ P.activity.g G a bport H r))
    (fun i t _ ↦ pulseField_integrable hσ hM G hrow hL a bport H
      (firstPulsePath (g := P.activity.g) hσ hM G hrow hL a bport H) i 0 t) y
    (fun t _ i ↦ by simp only [y,secondPulse,ContinuousMap.coe_mk,hν])
    hstart hnoise htarget
  intro t ht i
  exact (hn t ht i).trans_eq (by dsimp only [L]; ring)

end
end MindFormal.A617Judgment.EpisodeFamily
