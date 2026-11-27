import MindFormal.Chapters.Ch07.A804CoPresentRepair.QueryRead
import MindFormal.Chapters.Ch07.A806CoPresentClause.Prefix

set_option linter.style.header false

/-! 10.16's constructive assertion on one actual run, from the printed
certificates with the box test at the formation length cT: the coholding corridor
through cT, the learned links at the count, the read at the mind's own bar on the
query budgets, and both native clocks empty. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory CoholdingCertificate AccessibleOutcome ConceptPreparation
open scoped NNReal BigOperators

variable {H : ℝ≥0} {N n : ℕ} {T : Type*} [Fintype T]

set_option maxHeartbeats 2000000 in
-- One statement composes the corridor, the rows, the read and the native records.
theorem formation_recruit_pathwise (D : PhysicalCouplingData H N n T Unit) {m : ℝ}
    (hd : HomSubclass D.data m) (hm : 0 ≤ m) (hβ0 : 0 ≤ D.data.β) (hβ1 : D.data.β < 1)
    (hlam : 0 < D.data.rate ()) (hstart : D.start.val = 0)
    (hguard : ∀ c (z : PhysicalState N n T Unit) j, (∀ i, mindActivity z.val i < 2) →
      D.guard c z j < 0)
    (cT : HorizonTime H) (U uQ : Fin N → ℝ)
    (hinU : ∀ s ∈ Icc (0 : ℝ) cT, D.world.input (emptyHistory (Fin N)) s = U)
    (hinQ : ∀ s, (cT : ℝ) < s → s ≤ H → D.world.input (emptyHistory (Fin N)) s = uQ)
    (y : C(HorizonTime H, MindState (Fin N) n T Unit)) (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val)
    (a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) (hA : 0 < ∑ j, a j ^ 2)
    {t₀ X K V δ b εx Umax R ηmax τmin Kref εW : ℝ}
    (ht₀ : 0 < t₀) (ht₀c : t₀ ≤ cT) (hX₂ : X < 2) (hX : 0 ≤ X) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hδ : 0 < δ) (hb : 0 ≤ b) (hδx : δ ≤ εx)
    (hyI : ∀ t : HorizonTime H, t ≤ cT → HomInterior X K V δ (y t))
    (hya : ∀ t : HorizonTime H, t ≤ cT → ∀ j, mindActivity (y t) j = a j * ramp t₀ t)
    (hU : ∀ i, |U i| ≤ Umax) (hR : ∀ b', |D.data.reward U b'| ≤ R)
    (hη : ∀ b', |D.data.η b'| ≤ ηmax) (hτ : 0 < τmin) (hτa : ∀ a', τmin ≤ D.data.τ a')
    (hdriver : ∀ t : HorizonTime H, t ≤ cT → ‖D.driver t - referenceInnovation D y hy t‖ ≤ b)
    (hdrel : ∀ t : HorizonTime H, t ≤ cT → ∀ i j, |D.driver t (.inl (i, j))| ≤ b)
    (hclose : 2 * b * Real.exp (2 * homLK D.data m Umax R ηmax τmin X K V * cT) < δ)
    (href : ∀ t ∈ Icc (0 : ℝ) cT, ∀ i,
      ‖euclideanLift (coholdRow m D.data.β (U i) (a i) a 0 t)‖ ≤ Kref)
    (hcert : let ζ := 1 - D.data.β
      let A := ‖euclideanLift a‖
      let Dx := A * (t₀ / 2) + Real.sqrt N * εx * cT
      let Dp := Dx + A / D.data.rate ()
      let Ai := m * ((ζ * Real.sqrt N * X + D.data.β) * Dx + ζ * A * Dp)
      let Fi := m * ((ζ * Umax + D.data.β * X) * Dp + D.data.β * A * Dx)
      (Kref * Ai + Fi + 3 * (Real.sqrt N * b)) * Real.exp Ai ≤ εW)
    (edges : Finset (Fin N × Fin N)) (l : Fin N × Fin N → ℝ)
    (hcount : ∀ ij ∈ edges, l ij + εW ≤
      coholdRow m D.data.β (U ij.1) (a ij.1) a 0 cT ij.2)
    (xs : Fin N → ℝ)
    (hxs : ∀ i, xs i = normalizedTarget D.data.activity.σ D.data.activity.g
      (fun j ↦ max (uQ j + ∑ k, coholdRow m D.data.β (U j) (a j) a 0 cT k * xs k) 0) i)
    {Xin UQ K1 Gmax Ginf bx bW α : ℝ} (hbx : 0 ≤ bx) (hbW : 0 ≤ bW) (hεW : 0 ≤ εW)
    (hK10 : 0 ≤ K1) (hUQ0 : 0 ≤ UQ) (hUQ : ∀ j, |uQ j| ≤ UQ)
    (hGmax : ∀ j k, |coholdRow m D.data.β (U j) (a j) a 0 cT k| ≤ Gmax) (hGinf0 : 0 ≤ Ginf)
    (hGinf : ∀ j, ∑ k, |coholdRow m D.data.β (U j) (a j) a 0 cT k| ≤ Ginf)
    (hL : ((N : ℝ) + 1) * Ginf / D.data.activity.σ < 1)
    (hentry : ∀ j, a j + δ ≤ Xin)
    (hcapx : max Xin (1 - D.data.activity.g) + 4 * bx < X)
    (hK1 : Gmax + (εW + m * ((H : ℝ) - cT) * ((1 - D.data.β) * X * (UQ + N * K1 * X) +
      D.data.β * X * (X + K1)) + bW) < K1)
    (hdx : ∀ s : HorizonTime H, cT ≤ s → ∀ j,
      |D.driver s (.inr (.inl j)) - D.driver cT (.inr (.inl j))| ≤ bx)
    (hdW : ∀ s : HorizonTime H, cT ≤ s → ∀ j k,
      |D.driver s (.inl (j, k)) - D.driver cT (.inl (j, k))| ≤ bW)
    (reads : Finset (Fin N))
    (hreads : ∀ i ∈ reads, α + (X * Real.exp (-D.data.activity.ν *
      (1 - ((N : ℝ) + 1) * Ginf / D.data.activity.σ) * ((H : ℝ) - cT)) +
      (((N : ℝ) + 1) * N * X * (εW + m * ((H : ℝ) - cT) * ((1 - D.data.β) * X *
        (UQ + N * K1 * X) + D.data.β * X * (X + K1)) + bW) / D.data.activity.σ + 4 * bx) /
        (1 - ((N : ℝ) + 1) * Ginf / D.data.activity.σ)) < xs i) :
    (∀ c k, ((D.flow.schedule D.coupledHistory c).search k).event = none) ∧
      (∀ ij ∈ edges, l ij ≤ mindRelation (D.response D.coupledHistory cT) ij.1 ij.2) ∧
      ∀ i ∈ reads, α < mindActivity (D.response D.coupledHistory ⟨H, H.coe_nonneg, le_rfl⟩) i := by
  set xE := D.response (emptyClocks N) with hxE
  have hLK0 : 0 ≤ homLK D.data m Umax R ηmax τmin X K V :=
    (by unfold homLr; positivity : 0 ≤ homLr D.data).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  -- the coholding corridor through cT
  have hcorr := formation_quiet_prefix D y hy hy₀ hLK0 hδ hb cT (by
    intro t ht z hz
    rw [hinU t ⟨t.property.1, ht⟩]
    exact hom_drift_difference hd hm hβ0 hβ1.le hlam.le U hX hK hV hU hR hη hτ hτa
      (hom_box_of_near (hyI t ht) z.property fun c ↦ (norm_le_pi_norm (z.val - y t) c).trans hz)
      (hom_box_of_near (hyI t ht) (hyI t ht).1 fun c ↦ by simp [hδ.le])) hdriver hclose
  have hboxE (t : HorizonTime H) (ht : t ≤ cT) : HomBox X K V (xE t) :=
    hom_box_of_near (hyI t ht) ((physical_response_spec D (emptyClocks N)).2.1 t)
      fun c ↦ (norm_le_pi_norm (xE t - y t) c).trans (hcorr t ht).le
  have hcoordE (t : HorizonTime H) (ht : t ≤ cT) (c : CoordinateIndex (Fin N) n T Unit) :
      |xE t c - y t c| < δ := (norm_le_pi_norm (xE t - y t) c).trans_lt (hcorr t ht)
  -- the learned rows at cT
  have hrows := formation_rows D hd hm hβ0 hβ1 hlam hstart cT U hinU a ha hA ht₀ ht₀c
    (hδ.le.trans hδx) hb hX hU
    (fun t ht j ↦ by
      have h := hcoordE t ht (.inr (.inl j))
      change |mindActivity (xE t) j - mindActivity (y t) j| < δ at h
      rw [hya t ht j] at h; exact h.le.trans hδx)
    (fun t ht j ↦ ⟨(hboxE t ht).1 j, (hboxE t ht).2.1 j⟩) hdrel href hcert
  -- the read
  have hentryx (j : Fin N) : mindActivity (xE cT) j ≤ Xin := by
    have h := hcoordE cT le_rfl (.inr (.inl j))
    change |mindActivity (xE cT) j - mindActivity (y cT) j| < δ at h
    rw [hya cT le_rfl j] at h
    have hr := (ramp_bounds ht₀ cT.property.1).2
    have := (abs_lt.mp h).2
    nlinarith [ha j, hentry j]
  have hq := query_read D hd hm hβ0 hβ1.le hlam cT uQ hinQ
    (fun j k ↦ coholdRow m D.data.β (U j) (a j) a 0 cT k) xs hxs hX hbx hbW hεW hK10 hUQ0 hUQ
    hGmax hGinf0 hGinf hL hcapx hK1 (fun j k ↦ hrows j k) hentryx
    (fun j ↦ ((hboxE cT le_rfl).2.1 j).2) hdx hdW
  obtain ⟨hcapQ, hreadQ⟩ := hq
  -- every activity of the empty path stays below 2
  have hbelow (t : HorizonTime H) (j : Fin N) : mindActivity (xE t) j < 2 := by
    rcases le_total t cT with ht | ht
    · exact ((hboxE t ht).1 j).2.trans_lt hX₂
    · exact (hcapQ t ht j).trans_lt hX₂
  have hq' : ∀ t ∈ Icc 0 (H : ℝ), ∀ c j,
      D.flow.guard c ((D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t) j < 0 := by
    intro t ht c j
    let s : HorizonTime H := ⟨t, ht⟩
    rw [show (D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t =
      D.flow.path (emptyClocks N) s from
        Set.IccExtend_val H.coe_nonneg (D.flow.path (emptyClocks N)) s]
    exact hguard c _ j (fun i ↦ hbelow s i)
  have heq := path_eq_empty D.flow D.coupledHistory (physical_coupled_history_spec D) hq'
  have hpath (t : HorizonTime H) : D.response D.coupledHistory t = xE t :=
    congrArg Subtype.val (congrArg (fun p ↦ p t) heq)
  refine ⟨no_event_from_empty D.flow D.coupledHistory (physical_coupled_history_spec D) hq',
    fun ij hij ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hpath]
    have h1 := hrows ij.1 ij.2
    have h2 := hcount ij hij
    have := (abs_le.mp h1).1
    linarith
  · rw [hpath]
    have h1 := hreadQ i
    have h2 := hreads i hi
    have := (abs_le.mp h1).1
    linarith

end
end MindFormal.A798CoPresentRecruit
