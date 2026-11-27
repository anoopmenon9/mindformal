import MindFormal.Chapters.Ch20.OmissionTests.L84.FullWriteBills

set_option linter.style.header false

/-! The strict fast-decay/positive-noise choice for the omission tail.
These are carried-run bounds, still conditional on the quench enclosure. -/
namespace MindFormal.OmissionTests.L84
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

/-- For every finite tail duration and positive margin, finite rational
decay rates and a strictly positive raw-noise allowance pay the full bill. -/
theorem exists_tail_bill_choice {C D X R H δ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hH : 0 ≤ H) (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∃ b : ℝ, 0 < b ∧
      (C*(X+R)+D*X)/(n : ℝ)+(4*H*(C+D)+2)*b < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2*(C*(X+R)+D*X)/δ))
  have hn1 : (1:ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnp : (0 : ℝ) < n := by linarith
  have hnN : 0 < n := by exact_mod_cast hnp
  have hlarge : 2*(C*(X+R)+D*X)/δ < n := (le_max_right _ _).trans_lt hn
  have hhalf : (C*(X+R)+D*X)/(n : ℝ) < δ/2 := by
    rw [div_lt_iff₀ hδ] at hlarge
    rw [div_lt_iff₀ hnp]
    nlinarith
  let b := δ/(4*(4*H*(C+D)+2))
  have hc : 0 < 4*H*(C+D)+2 := by positivity
  have hb : 0 < b := div_pos hδ (mul_pos (by norm_num) hc)
  have he : (4*H*(C+D)+2)*b = δ/4 := by
    dsimp [b]
    field_simp
  exact ⟨n, hnN, b, hb, by rw [he]; linarith⟩

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

theorem quiet_activity_integral_coarse (G : PhysicalGlobalData N n T Λ)
    (i : Fin N) {s t X b : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hX : 0 ≤ X) (hstart : G.x s i ≤ X)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) t,
      |G.driver u.toNNReal (.inr (.inl i))| ≤ b)
    (hquiet : ∀ u ∈ Icc s t, G.target i u = 0) :
    (∫ u in s..t, G.x u i) ≤ X/G.data.activity.ν+4*b*(t-s) := by
  have h := quiet_activity_integral G i hs hst hstart hnoise hquiet
  have hc : 0 ≤ X/G.data.activity.ν := div_nonneg hX G.data.activity.ν_pos.le
  have he := (Real.exp_pos (-G.data.activity.ν*(t-s))).le
  nlinarith [mul_nonneg hc he]

/-- The same entering-state, full-row and innovation data pay an entire
quiet tail. The displayed source and receiver integrals are derived from D4/I. -/
theorem quiet_relation_bill (G : PhysicalGlobalData N n T Λ)
    (i j : Fin N) (l : Λ) {s t m M S E P X R b Wb H v : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hH : t - s ≤ H)
    (hβ : G.data.β ∈ Icc (0 : ℝ) 1) (hm : 0 ≤ m)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hE : 0 ≤ E) (hP : 0 ≤ P)
    (hX : 0 ≤ X) (hR : mindTrace (G.state s) j l ≤ R)
    (hv : 0 < v) (hν : G.data.activity.ν = v) (hlam : G.data.rate l = v)
    (hstarti : G.x s i ≤ X) (hstartj : G.x s j ≤ X)
    (hgain : ∀ u ∈ Icc s t, actualGain G u = m)
    (hpresence : ∀ u ∈ Icc s t,
      actualPresence G j u = mindTrace (G.state u) j l)
    (hW : ∀ u ∈ Icc s t, ∀ k, |mindRelation (G.state u) i k| ≤ M)
    (hactivity : ∀ u ∈ Icc s t, ∑ k, G.x u k ≤ S)
    (hdrive : ∀ u ∈ Icc s t,
      |G.data.drive (G.input u i) (G.pulse u i) (mindValue (G.state u) i)| ≤ E)
    (htrace : ∀ u ∈ Icc s t, mindTrace (G.state u) j l ≤ P)
    (hnoise : ∀ u ∈ Icc (0 : ℝ) t, ∀ k ∈ ({i, j} : Set (Fin N)),
      |G.driver u.toNNReal (.inr (.inl k))| ≤ b)
    (hquiet : ∀ u ∈ Icc s t, G.target i u = 0 ∧ G.target j u = 0)
    (hWnoise : |G.driver t.toNNReal (.inl (i, j)) -
      G.driver s.toNNReal (.inl (i, j))| ≤ Wb) :
    |mindRelation (G.state t) i j-mindRelation (G.state s) i j| ≤
      (m*(1-G.data.β)*(E+M*S)*(X+R)+m*G.data.β*(P+M)*X)/v+
        4*H*(m*(1-G.data.β)*(E+M*S)+m*G.data.β*(P+M))*b+Wb := by
  let C := m*(1-G.data.β)*(E+M*S)
  let D := m*G.data.β*(P+M)
  have hb : 0 ≤ 1-G.data.β := sub_nonneg.mpr hβ.2
  have hβ0 := hβ.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbn : 0 ≤ b := (abs_nonneg _).trans
    (hnoise 0 ⟨le_rfl, hs.trans hst⟩ i (by simp))
  have hAi := quiet_activity_integral_coarse G i hs hst hX hstarti
    (fun u hu ↦ hnoise u hu i (by simp)) (fun u hu ↦ (hquiet u hu).1)
  have hRj := quiet_trace_integral G j l hs hst hX hstartj (hlam.symm ▸ hv)
    (fun u hu ↦ hnoise u hu j (by simp)) (fun u hu ↦ (hquiet u hu).2)
  rw [hν] at hAi
  rw [hν, hlam] at hRj
  have hRdiv := div_le_div_of_nonneg_right hR hv.le
  have hRj' : (∫ u in s..t, mindTrace (G.state u) j l) ≤
      (X+R)/v+4*b*(t-s) := by
    rw [add_div]
    linarith
  let B := fun u ↦ m*((1-G.data.β)*(E+M*S)*mindTrace (G.state u) j l+
    G.data.β*(P+M)*G.x u i)
  have hB : IntervalIntegrable B volume s t :=
    (((trace_interval_integrable G j l s t).const_mul _).add
      ((activity_interval_integrable G i s t).const_mul _)).const_mul _
  have hmove := actual_relation_integral_bill G i j B hs hst hB
    (fun u hu ↦ actual_writer_abs_bill G i j l hβ hm (hgain u hu)
      (hpresence u hu) hM (hW u hu) (hactivity u hu) (hdrive u hu) (htrace u hu)) hWnoise
  have hI := integrated_writer_bill G i j l hβ hm (by positivity : 0 ≤ E+M*S)
    (by positivity : 0 ≤ P+M) hRj' hAi
  have hI' : (∫ u in s..t, B u) ≤
      (C*(X+R)+D*X)/v+4*(t-s)*(C+D)*b := by
    convert hI using 1
    dsimp [B, C, D]
    ring
  have htail : 4*(t-s)*(C+D)*b ≤ 4*H*(C+D)*b := by
    gcongr
  change _ ≤ (C*(X+R)+D*X)/v+4*H*(C+D)*b+Wb
  linarith

end
end MindFormal.OmissionTests.L84
