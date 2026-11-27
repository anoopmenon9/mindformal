import MindFormal.Chapters.Ch11.PageConsequences.CoholdRead
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- P1's computed full entering matrix is passed to the actual subsequent
query on the same run. Continuing writers, native quiet and the full pool
are closed again; the desired matrix or activity discrepancy is no premise. -/
theorem cohold_query {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (hsat : P.saturated=false) (hres : P.residue=0)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hreads : G.reads=(PageReductions.Flat.mind P).reads)
    (q H : ℝ≥0) (u : Fin N → ℝ) (w0 : Fin N → Fin N → ℝ)
    {U X K0 K Kbar δ0 δx δr bx bw : ℝ}
    (hU : 0 ≤ U) (hu : ∀ i,0 ≤ u i ∧ u i ≤ U)
    (hK : 0 ≤ K) (hKb : 0 ≤ Kbar) (hδ0 : 0 ≤ δ0)
    (hδx : 0 ≤ δx) (hδr : 0 ≤ δr) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hX : 1-P.activity.g+2*bx ≤ X) (hbar : X < P.attention)
    (xstart : ∀ i,mindActivity (G.state q) i+2*bx ≤ X)
    (rstart : ∀ i,mindTrace (G.state q) i () ≤ X)
    (Wstart : ∀ i j,|mindRelation (G.state q) i j| ≤ K0)
    (noenter : G.pulse q=0)
    (input : ∀ t ∈ Icc (0:ℝ) H,G.input (q+t)=u)
    (nx : ∀ t ∈ Icc (q:ℝ) (q+H), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i))-G.driver q (.inr (.inl i))| ≤ bx)
    (nw : ∀ t ∈ Icc (q:ℝ) (q+H), ∀ i j,
      |G.driver t.toNNReal (.inl (i,j))-G.driver q (.inl (i,j))| ≤ bw)
    (close : K0+P.gain*H*PageReductions.Query.force P U X K+bw < K) :
    let a := normalizedTarget P.activity.σ P.activity.g u
    let dT := (N+1)*N*K*X/P.activity.σ
    let D := 2*δx/P.activity.ν+δr/P.rate+2*H*(dT+4*bx)
    let Δ := Real.exp (P.gain*PageReductions.Flat.loss P X*H)*
      (δ0+bw+P.gain*((1-P.β)*U+2*P.β*X+(2*(1-P.β)*N*X+P.β)*Kbar)*D)
    0 < ∑ i,a i^2 →
    (∀ i,|mindActivity (G.state q) i-a i| ≤ δx) →
    (∀ i,|mindTrace (G.state q) i ()-a i| ≤ δr) →
    (∀ i,‖mindRelation (G.state q) i-w0 i‖ ≤ δ0) →
    (∀ t ∈ Icc (0:ℝ) H, ∀ i j,|coholdRow P.gain P.β (u i) (a i) a (w0 i) t j| ≤ Kbar) →
    let Wbar := fun i ↦ coholdRow P.gain P.β (u i) (a i) a (w0 i) H
    ∀ (h : ℝ≥0) (p : Fin N) (XQ KQ M bqx bqw : ℝ),
    0 ≤ KQ → 0 ≤ M → 0 ≤ bqx → 0 ≤ bqw → X+2*bqx ≤ XQ → XQ < P.attention →
    (∀ i j,0 ≤ Wbar i j) → (∀ i,∑ j,|Wbar i j| ≤ M) →
    PageReductions.Query.rate N P.activity.σ M < 1 →
    (∀ t ∈ Ioc ((q:ℝ)+H) (q+H+h),G.input t=fun i ↦ if i=p then P.activity.σ else 0) →
    (∀ t ∈ Icc ((q:ℝ)+H) (q+H+h), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i))-G.driver (q+H) (.inr (.inl i))| ≤ bqx) →
    (∀ t ∈ Icc ((q:ℝ)+H) (q+H+h), ∀ i j,
      |G.driver t.toNNReal (.inl (i,j))-G.driver (q+H) (.inl (i,j))| ≤ bqw) →
    Kbar+Δ+P.gain*h*PageReductions.Query.force P P.activity.σ XQ KQ+bqw < KQ →
    ∃ y,PageReductions.Query.field P.activity.σ P.activity.g Wbar p y=y ∧
      ∀ i,|mindActivity (G.state (q+H+h)) i-y i| ≤
        PageReductions.Query.queryError P XQ KQ Δ M bqx bqw h := by
  intro a dT D Δ hA ex er ew comp Wbar h p XQ KQ M bqx bqw hKQ hM hbqx hbqw hXQ hbarQ hW hrow hL
    hinput hnqx hnqw hcloseQ
  have transfer := cohold_transfer P hsat hres G hd hreads q H u w0 hU hu hK hKb hδ0 hδx hδr
    hbx hbw hX hbar xstart rstart Wstart noenter input nx nw close hA ex er ew comp
  have atEnd := transfer.1 (q+H) ⟨by linarith [H.coe_nonneg],le_rfl⟩
  have endApprox (i j) : |mindRelation (G.state (q+H)) i j-Wbar i j| ≤ Δ := by
    exact (norm_le_pi_norm (mindRelation (G.state (q+H)) i-Wbar i) j).trans
      (transfer.2 H ⟨H.coe_nonneg,le_rfl⟩ i)
  have endCap (i j) : |mindRelation (G.state (q+H)) i j| ≤ Kbar+Δ := by
    have hh := abs_sub_le (mindRelation (G.state (q+H)) i j) (Wbar i j) 0
    simp only [sub_zero] at hh
    linarith [endApprox i j,comp H ⟨H.coe_nonneg,le_rfl⟩ i j]
  have hΔ : 0 ≤ Δ := by
    have he : 0 ≤ D := by
      have hν := P.activity.ν_pos
      have hr := P.rate_pos
      have hσ := P.activity.σ_pos
      have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
      dsimp [D,dT]
      positivity
    have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
    have hb := P.β_pos.le
    have heps : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
    have hg := P.gain_pos.le
    dsimp [Δ]
    positivity
  have hXbase : 1-P.activity.g+2*bqx ≤ XQ := by linarith
  have caps := cohold_caps P hsat G hd hreads (q+H) h P.activity.σ_pos.le hbqx hbqw hKQ
    hbarQ hXbase
    (fun i ↦ by simpa only [NNReal.coe_add] using (show mindActivity (G.state (q+H)) i+2*bqx ≤
      XQ by linarith [(atEnd.2.1 i).1]))
    (fun i ↦ by simpa only [NNReal.coe_add] using (show mindTrace (G.state (q+H)) i () ≤ XQ by
      linarith [(atEnd.2.1 i).2]))
    (by simpa only [NNReal.coe_add] using endCap) (by simpa only [NNReal.coe_add] using atEnd.1)
    (by
      intro t ht i
      rw [hinput t (by simpa only [NNReal.coe_add] using ht)]
      dsimp only
      split_ifs <;> linarith [P.activity.σ_pos])
    (by simpa only [NNReal.coe_add] using hnqx) (by simpa only [NNReal.coe_add] using hnqw)
      hcloseQ
  obtain ⟨_,y,hy,_,_,herr⟩ := PageReductions.Query.query_closed P hsat hres G hd (q+H) h Wbar p
    (by linarith) hKQ hΔ hM hbqx hbqw hW hrow hL
    (by simpa only [NNReal.coe_add] using endCap) (by simpa only [NNReal.coe_add] using endApprox)
    (fun t ht i ↦ ((caps t ht).2.1 i).1) (fun t ht i ↦ ((caps t ht).2.1 i).2)
    (by simpa only [NNReal.coe_add] using hinput)
    (fun t ht ↦ (caps t ⟨ht.1.le,ht.2⟩).1)
    (by simpa only [NNReal.coe_add] using hnqx) (by simpa only [NNReal.coe_add] using hnqw)
      hcloseQ
  refine ⟨y,hy,?_⟩
  intro i
  simpa only [NNReal.coe_add, PageReductions.Query.queryError] using herr h
    ⟨h.coe_nonneg,le_rfl⟩ i

end
end MindFormal.PageConsequences
