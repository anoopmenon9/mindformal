import MindFormal.Chapters.Ch07.A804CoPresentRepair.Pathwise
import MindFormal.Chapters.Ch07.A804CoPresentRepair.QueryBudget
import MindFormal.Tools.DeterministicBrownianShift.PastTube

set_option linter.style.header false

/-! 10.16's constructive assertion on the actual admitted mind: from the printed
certificates (C1)–(C8) at the mind's own constants, bar, gain and independent
positive amplitudes, recruitment (the learned links at the count and the read at
the bar, both native clocks empty) has chance at least the seed price times
(1 - q_Q). -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory CoholdingCertificate AccessibleOutcome ConceptPreparation
open scoped NNReal BigOperators

variable {H : ℝ≥0} {N n : ℕ} {T : Type*} [Fintype T] {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- The query's selected sources: every activity and every relation coordinate. -/
def queryRows (s : Noisy N n T → ℝ) : (Fin N ⊕ (Fin N × Fin N)) → Noisy N n T → ℝ
  | .inl j, k => if k = .inr (.inl j) then s k else 0
  | .inr ij, k => if k = .inl ij then s k else 0

def queryBudgets (bx bW : ℝ) : (Fin N ⊕ (Fin N × Fin N)) → ℝ
  | .inl _ => bx
  | .inr _ => bW

omit [Fintype T] in
theorem queryRows_activity [Fintype T] (s f : Noisy N n T → ℝ) (j : Fin N) :
    ∑ k, queryRows s (.inl j) k * f k = s (.inr (.inl j)) * f (.inr (.inl j)) := by
  rw [Finset.sum_eq_single (.inr (.inl j))]
  · simp [queryRows]
  · intro k _ hk
    simp [queryRows, hk]
  · simp

omit [Fintype T] in
theorem queryRows_relation [Fintype T] (s f : Noisy N n T → ℝ) (ij : Fin N × Fin N) :
    ∑ k, queryRows s (.inr ij) k * f k = s (.inl ij) * f (.inl ij) := by
  rw [Finset.sum_eq_single (.inl ij)]
  · simp [queryRows]
  · intro k _ hk
    simp [queryRows, hk]
  · simp

set_option maxHeartbeats 4000000 in
-- The wrapper transports every certificate to each good draw's finite run.
theorem recruit_native (C : ConstantSetting H Ω N n T Unit) {m : ℝ}
    (hd : HomSubclass C.deterministic.data m) (hm : 0 ≤ m)
    (hβ0 : 0 ≤ C.deterministic.data.β) (hβ1 : C.deterministic.data.β < 1)
    (hlam : 0 < C.deterministic.data.rate ()) (hstart : C.start.val = 0)
    (hguard : ∀ c (z : PhysicalState N n T Unit) j, (∀ i, mindActivity z.val i < 2) →
      C.deterministic.guard c z j < 0)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j) (hdiag : ∀ v j, C.loading v j = s j * v j)
    (cT : HorizonTime H) (hcT : 0 < (cT : ℝ)) (hcTH : (cT : ℝ) < H) (U uQ : Fin N → ℝ)
    (hinU : ∀ t ∈ Icc (0 : ℝ) cT, C.input t = U)
    (hinQ : ∀ t, (cT : ℝ) < t → t ≤ H → C.input t = uQ)
    (h : Noisy N n T → ℝ → ℝ) (hhc : ∀ j, Continuous (h j))
    (hac : ∀ j, AbsolutelyContinuousOnInterval (h j) 0 (cT : ℝ)) (h₀ : ∀ j, h j 0 = 0)
    (hcL : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (cT : ℝ))))
    (activity : Finset (Noisy N n T)) (hzero : ∀ j, j ∉ activity → h j = fun _ ↦ 0)
    (hhrel : ∀ i j, h (.inl (i, j)) = fun _ ↦ 0)
    (y : C(HorizonTime H, MindState (Fin N) n T Unit)) (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = C.start.val)
    (href : ∀ t : HorizonTime H, t ≤ cT →
      referenceInnovation C.deterministic y hy t = noisyInclusion (fun j ↦ h j t))
    (a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) (hA : 0 < ∑ j, a j ^ 2)
    {t₀ X K V δ b εx Umax R ηmax τmin Kref εW : ℝ}
    (ht₀ : 0 < t₀) (ht₀c : t₀ ≤ cT) (hX₂ : X < 2) (hX : 0 ≤ X) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hδ : 0 < δ) (hb : 0 < b) (hδx : δ ≤ εx)
    (hyI : ∀ t : HorizonTime H, t ≤ cT → HomInterior X K V δ (y t))
    (hya : ∀ t : HorizonTime H, t ≤ cT → ∀ j, mindActivity (y t) j = a j * ramp t₀ t)
    (hU : ∀ i, |U i| ≤ Umax) (hR : ∀ b', |C.deterministic.data.reward U b'| ≤ R)
    (hη : ∀ b', |C.deterministic.data.η b'| ≤ ηmax) (hτ : 0 < τmin)
    (hτa : ∀ a', τmin ≤ C.deterministic.data.τ a')
    (hclose : 2 * b * Real.exp (2 * homLK C.deterministic.data m Umax R ηmax τmin X K V * H) < δ)
    (hrefK : ∀ t ∈ Icc (0 : ℝ) cT, ∀ i,
      ‖euclideanLift (coholdRow m C.deterministic.data.β (U i) (a i) a 0 t)‖ ≤ Kref)
    (hcert : let ζ := 1 - C.deterministic.data.β
      let A := ‖euclideanLift a‖
      let Dx := A * (t₀ / 2) + Real.sqrt N * εx * cT
      let Dp := Dx + A / C.deterministic.data.rate ()
      let Ai := m * ((ζ * Real.sqrt N * X + C.deterministic.data.β) * Dx + ζ * A * Dp)
      let Fi := m * ((ζ * Umax + C.deterministic.data.β * X) * Dp +
        C.deterministic.data.β * A * Dx)
      (Kref * Ai + Fi + 3 * (Real.sqrt N * b)) * Real.exp Ai ≤ εW)
    (edges : Finset (Fin N × Fin N)) (l : Fin N × Fin N → ℝ)
    (hcount : ∀ ij ∈ edges, l ij + εW ≤
      coholdRow m C.deterministic.data.β (U ij.1) (a ij.1) a 0 cT ij.2)
    (xs : Fin N → ℝ)
    (hxs : ∀ i, xs i = normalizedTarget C.deterministic.data.activity.σ
      C.deterministic.data.activity.g (fun j ↦ max (uQ j + ∑ k,
        coholdRow m C.deterministic.data.β (U j) (a j) a 0 cT k * xs k) 0) i)
    {Xin UQ K1 Gmax Ginf bx bW α : ℝ} (hbx : 0 < bx) (hbW : 0 < bW) (hεW : 0 ≤ εW)
    (hK10 : 0 ≤ K1) (hUQ0 : 0 ≤ UQ) (hUQ : ∀ j, |uQ j| ≤ UQ)
    (hGmax : ∀ j k, |coholdRow m C.deterministic.data.β (U j) (a j) a 0 cT k| ≤ Gmax)
    (hGinf0 : 0 ≤ Ginf)
    (hGinf : ∀ j, ∑ k, |coholdRow m C.deterministic.data.β (U j) (a j) a 0 cT k| ≤ Ginf)
    (hL : ((N : ℝ) + 1) * Ginf / C.deterministic.data.activity.σ < 1)
    (hentry : ∀ j, a j + δ ≤ Xin)
    (hcapx : max Xin (1 - C.deterministic.data.activity.g) + 4 * bx < X)
    (hK1 : Gmax + (εW + m * ((H : ℝ) - cT) * ((1 - C.deterministic.data.β) * X *
      (UQ + N * K1 * X) + C.deterministic.data.β * X * (X + K1)) + bW) < K1)
    (reads : Finset (Fin N))
    (hreads : ∀ i ∈ reads, α + (X * Real.exp (-C.deterministic.data.activity.ν *
      (1 - ((N : ℝ) + 1) * Ginf / C.deterministic.data.activity.σ) * ((H : ℝ) - cT)) +
      (((N : ℝ) + 1) * N * X * (εW + m * ((H : ℝ) - cT) * ((1 - C.deterministic.data.β) * X *
        (UQ + N * K1 * X) + C.deterministic.data.β * X * (X + K1)) + bW) /
          C.deterministic.data.activity.σ + 4 * bx) /
        (1 - ((N : ℝ) + 1) * Ginf / C.deterministic.data.activity.σ)) < xs i) :
    let p₀ := ∏ j, BrownianAbsorption.lowerFactor
      (Real.pi ^ 2 * (s j) ^ 2 * (cT : ℝ) / (8 * b ^ 2))
    let energy := ∑ j ∈ activity, ∫ t in Ioc (0 : ℝ) (cT : ℝ), (deriv (h j) t) ^ 2 / (s j) ^ 2
    let qQ := ∑ d ∈ Finset.univ.filter (fun d ↦ queryRows s d ≠ 0),
      2 * Real.exp (-(queryBudgets bx bW d ^ 2 /
        (2 * loadNormSq (queryRows s d) * ((H : ℝ) - cT))))
    0 < p₀ ^ 2 * Real.exp (-energy) ∧
      p₀ ^ 2 * Real.exp (-energy) * (1 - qQ) ≤ C.ground.μ.real
        {ω | (∀ c k, (((C.actual ω).native H c).search k).event = none) ∧
          (∀ ij ∈ edges, l ij ≤ mindRelation ((C.actual ω).state cT) ij.1 ij.2) ∧
          ∀ i ∈ reads, α < mindActivity ((C.actual ω).state H) i} := by
  intro p₀ energy qQ
  let := C.ground.probability
  have hB := groundFiltration C.ground
  let c : ℝ≥0 := ⟨cT, cT.property.1⟩
  have hcH : c ≤ H := cT.property.2
  have hc0 : 0 < c := hcT
  have hHqR : ((H - c : ℝ≥0) : ℝ) = H - cT := NNReal.coe_sub hcH
  have hHq0 : 0 < H - c := by
    rw [← NNReal.coe_pos, hHqR]
    linarith
  have hp := DeterministicBrownianShift.Joint.ct1_scaled_tube_price hB hc0 s hs h hac h₀ hcL
    activity hzero hb
  refine ⟨hp.1, ?_⟩
  set S := DeterministicBrownianShift.Joint.pastShiftedGrid C.ground.brownian c s h b
  have hpS : p₀ ^ 2 * Real.exp (-energy) ≤ C.ground.μ.real S :=
    hp.2.trans (measureReal_mono
      (DeterministicBrownianShift.Joint.strictTube_pastShiftedGrid c s h b))
  have hkeep := budget_keeps_mass hB c (queryRows s) (queryBudgets bx bW)
    (fun d ↦ by cases d <;> assumption) (H - c) hHq0 S
    (DeterministicBrownianShift.Joint.pastShiftedGrid_measurable hB c s h b)
  rw [hHqR] at hkeep
  have hinc : C.ground.μ.real (S \ budgetFailure C.ground.brownian c (queryRows s)
      (queryBudgets bx bW) (H - c)) ≤ C.ground.μ.real
        {ω | (∀ c k, (((C.actual ω).native H c).search k).event = none) ∧
          (∀ ij ∈ edges, l ij ≤ mindRelation ((C.actual ω).state cT) ij.1 ij.2) ∧
          ∀ i ∈ reads, α < mindActivity ((C.actual ω).state H) i} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [C.ae_fields,
      DeterministicBrownianShift.Joint.pastShiftedGrid_allTime_ae hB c s h hhc b,
      budget_held hB c (queryRows s) (queryBudgets bx bW) (H - c)] with ω hω hgrid hbud hmem
    have hg := hgrid hmem.1
    have hq := hbud hmem.2
    let D := (C.actual ω).toFinite H
    have hinput : ∀ t ∈ Icc 0 (H : ℝ),
        D.world.input (emptyHistory (Fin N)) t =
          C.deterministic.world.input (emptyHistory (Fin N)) t := by
      intro t ht
      rw [hω.2 t ht]
      change C.input t = C.input (max t 0)
      rw [max_eq_left ht.1]
    have hinputC : ∀ t ∈ Icc 0 (H : ℝ), D.world.input (emptyHistory (Fin N)) t = C.input t :=
      fun t ht ↦ hω.2 t ht
    have hreference := referenceInnovation_congr D C.deterministic y hy rfl rfl hinput
    have hdrv (t : HorizonTime H) : D.driver t =
        noisyInclusion (fun j ↦ s j * C.ground.brownian j ⟨t, t.property.1⟩ ω) := by
      change (C.actual ω).driver ⟨t, t.property.1⟩ = _
      rw [hω.1 ⟨t, t.property.1⟩]
      change noisyInclusion _ = noisyInclusion _
      congr 1
      funext j
      exact hdiag _ j
    have hdriver (t : HorizonTime H) (ht : t ≤ cT) :
        ‖D.driver t - referenceInnovation D y hy t‖ ≤ b := by
      rw [hreference, href t ht, hdrv, ← map_sub]
      apply (inclusion_norm_le _).trans
      apply (pi_norm_le_iff_of_nonneg hb.le).mpr
      intro j
      exact hg j ⟨t, t.property.1⟩ ht
    have hdrel (t : HorizonTime H) (ht : t ≤ cT) (i j : Fin N) :
        |D.driver t (.inl (i, j))| ≤ b := by
      rw [hdrv]
      have h1 := hg (.inl (i, j)) ⟨t, t.property.1⟩ ht
      simp only [hhrel, sub_zero] at h1
      exact h1
    let tN : HorizonTime H → ℝ≥0 := fun t ↦ ⟨t, t.property.1⟩
    have hshift (t : HorizonTime H) (ht : cT ≤ t) : c + (tN t - c) = tN t ∧ tN t - c ≤ H - c :=
      have htH : tN t ≤ H := t.property.2
      ⟨add_tsub_cancel_of_le (ht : c ≤ tN t), tsub_le_tsub_right htH c⟩
    have hdx (t : HorizonTime H) (ht : cT ≤ t) (j : Fin N) :
        |D.driver t (.inr (.inl j)) - D.driver cT (.inr (.inl j))| ≤ bx := by
      rw [hdrv, hdrv]
      have h1 := hq (.inl j) _ (hshift t ht).2
      rw [queryRows_activity, (hshift t ht).1] at h1
      change |s (.inr (.inl j)) * C.ground.brownian (.inr (.inl j)) ⟨t, _⟩ ω -
        s (.inr (.inl j)) * C.ground.brownian (.inr (.inl j)) c ω| ≤ bx
      rw [← mul_sub]
      exact h1.le
    have hdW (t : HorizonTime H) (ht : cT ≤ t) (j k : Fin N) :
        |D.driver t (.inl (j, k)) - D.driver cT (.inl (j, k))| ≤ bW := by
      rw [hdrv, hdrv]
      have h1 := hq (.inr (j, k)) _ (hshift t ht).2
      rw [queryRows_relation, (hshift t ht).1] at h1
      change |s (.inl (j, k)) * C.ground.brownian (.inl (j, k)) ⟨t, _⟩ ω -
        s (.inl (j, k)) * C.ground.brownian (.inl (j, k)) c ω| ≤ bW
      rw [← mul_sub]
      exact h1.le
    obtain ⟨hnone, hlinks, hreadP⟩ := recruit_pathwise D hd hm hβ0 hβ1 hlam hstart hguard cT U uQ
      (fun t ht ↦ (hinputC t ⟨ht.1, ht.2.trans cT.property.2⟩).trans (hinU t ht))
      (fun t ht htH ↦ (hinputC t ⟨cT.property.1.trans ht.le, htH⟩).trans (hinQ t ht htH))
      y hy hy₀ a ha hA ht₀ ht₀c hX₂ hX hK hV hδ hb.le hδx hyI hya hU hR hη hτ hτa hdriver hdrel
      hclose hrefK hcert edges l hcount xs hxs hbx.le hbW.le hεW hK10 hUQ0 hUQ hGmax hGinf0
      hGinf hL hentry hcapx hK1 hdx hdW reads hreads
    have hstate (t : HorizonTime H) :
        (C.actual ω).state t = D.response D.coupledHistory t := by
      rw [physicalGlobal_state_eq (C.actual ω) H t t.property]
      exact Set.IccExtend_val H.coe_nonneg (D.response D.coupledHistory) t
    refine ⟨fun c' k ↦ ?_, fun ij hij ↦ ?_, fun i hi ↦ ?_⟩
    · rw [physicalGlobal_native_event]
      exact hnone c' k
    · rw [hstate cT]
      exact hlinks ij hij
    · have h1 := hstate ⟨H, H.coe_nonneg, le_rfl⟩
      erw [h1]
      exact hreadP i hi
  rcases le_or_gt 0 (1 - qQ) with hq | hq
  · exact (mul_le_mul_of_nonneg_right hpS hq).trans (hkeep.trans hinc)
  · exact (mul_neg_of_pos_of_neg hp.1 hq).le.trans measureReal_nonneg

end
end MindFormal.A798CoPresentRecruit
