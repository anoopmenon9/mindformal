import MindFormal.Example.PageReductions.QueryCertificate
set_option linter.style.header false

/-! A cue and its subsequent literal use the same complete relation cap.
The world may change its identity after the first act. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set
open scoped NNReal
variable {N : ℕ}

theorem moving_matrix (P : Flat.Parameters N) (hsat : P.saturated = false)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    (a h : ℝ≥0) (G : Fin N → Fin N → ℝ) {X K0 K1 Δ bw : ℝ}
    (hX : 0 ≤ X) (hK1 : 0 ≤ K1) (hbw : 0 ≤ bw)
    (hstart : ∀ i j, |mindRelation (R.state a) i j| ≤ K0)
    (happrox : ∀ i j, |mindRelation (R.state a) i j - G i j| ≤ Δ)
    (hx : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hr : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindTrace (R.state r) i () ≤ X)
    (hu : ∀ r ∈ Ioc (a : ℝ) (a + h), ∀ i, R.input r i ≤ P.activity.σ)
    (hq : ∀ r ∈ Ioc (a : ℝ) (a + h), R.pulse r = 0)
    (hw : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i j,
      |R.driver r.toNNReal (.inl (i, j)) - R.driver a (.inl (i, j))| ≤ bw)
    (hclose : K0 + P.gain * h * force P P.activity.σ X K1 + bw < K1) :
    (∀ r ∈ Icc (a:ℝ) (a+h), ∀ i j, |mindRelation (R.state r) i j| < K1) ∧
    ∀ r ∈ Icc (a:ℝ) (a+h), ∀ i j,
      |mindRelation (R.state r) i j-G i j| ≤ relationError P X K1 Δ bw h := by
  have hc := relation_closed P hsat R hd a h P.activity.σ_pos.le hX hK1 hbw
    hstart hx hr hu hq hw hclose
  refine ⟨hc,?_⟩
  intro r hrs i j
  have he := relation_move P hsat R hd a.coe_nonneg hrs.1
    (fun s hs ↦ hx s ⟨hs.1,hs.2.trans hrs.2⟩)
    (fun s hs ↦ hr s ⟨hs.1,hs.2.trans hrs.2⟩)
    (fun s hs i j ↦ (hc s ⟨hs.1,hs.2.trans hrs.2⟩ i j).le)
    (fun s hs ↦ hu s ⟨hs.1,hs.2.trans hrs.2⟩)
    (fun s hs ↦ hq s ⟨hs.1,hs.2.trans hrs.2⟩) (by simpa using hw r hrs) i j
  have hF := force_nonneg P P.activity.σ_pos.le hX hK1
  have htime := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show r-a ≤ h by linarith [hrs.2]) P.gain_pos.le) hF
  exact (abs_sub_le _ (mindRelation (R.state a) i j) _).trans (by
    unfold relationError
    linarith [happrox i j])

end
end MindFormal.PageReductions.Query
