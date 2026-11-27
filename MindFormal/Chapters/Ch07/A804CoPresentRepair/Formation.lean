import MindFormal.Chapters.Ch07.A804CoPresentRepair.Prefix
import MindFormal.Chapters.Ch07.A804CoPresentRepair.Lag

set_option linter.style.header false

/-! (C3)–(C4) on the actual empty-record run: from the printed certificates, every
learned row at the end of the coholding block is within ε_W of the constant
coholding (C1) bank, so (C2)'s count carries to the actual links. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory CoholdingCertificate AccessibleOutcome ConceptPreparation
open scoped NNReal BigOperators

variable {H : ℝ≥0} {N n : ℕ} {T : Type*} [Fintype T]

/-- Every unreflected coordinate of the empty-record response solves its plain
integral equation with the original driver. -/
theorem empty_coordinate (D : PhysicalCouplingData H N n T Unit)
    (c : CoordinateIndex (Fin N) n T Unit) (hc : mindFloor c = false) (t : HorizonTime H) :
    D.response (emptyClocks N) t c = D.start.val c +
      (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift D.data (D.world.input (emptyHistory (Fin N)) s) 0
        ((D.response (emptyClocks N)).IccExtend H.coe_nonneg s) c) + D.driver t c := by
  obtain ⟨-, -, hf₀, hx₁⟩ := physical_response_spec D (emptyClocks N)
  have hf : IntervalIntegrable (fun s ↦ assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) s) 0
      ((D.response (emptyClocks N)).IccExtend H.coe_nonneg s)) volume 0 (H : ℝ) := by
    simpa only [emptyClocks, empty_pulse] using hf₀
  have hx : reflectedForcing H.coe_nonneg mindFloor _ hf D.start.val D.driver =
      D.response (emptyClocks N) := by
    simpa only [emptyClocks, empty_pulse] using hx₁
  have hxt := congrArg (fun p ↦ p t c) hx
  rw [← hxt]
  change productReflection mindFloor (forcingInput H.coe_nonneg _ hf D.start.val D.driver) t c = _
  rw [(productReflection_coordinates mindFloor _ t c).2 hc]
  have hsub : IntervalIntegrable (fun s ↦ assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) s) 0
      ((D.response (emptyClocks N)).IccExtend H.coe_nonneg s)) volume 0 (t : ℝ) :=
    hf.mono_set (by rw [uIcc_of_le t.property.1, uIcc_of_le H.coe_nonneg]
                    exact Icc_subset_Icc le_rfl t.property.2)
  have hi := (ContinuousLinearMap.proj c : (CoordinateIndex (Fin N) n T Unit → ℝ) →L[ℝ] ℝ
    ).intervalIntegral_comp_comm (μ := volume) hsub
  change D.start.val c + (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) s) 0
      ((D.response (emptyClocks N)).IccExtend H.coe_nonneg s)) c + D.driver t c = _
  have hi' : (∫ s in (0 : ℝ)..(t : ℝ), assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) s) 0
      ((D.response (emptyClocks N)).IccExtend H.coe_nonneg s)) c =
      ∫ s in (0 : ℝ)..(t : ℝ), assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) s) 0
      ((D.response (emptyClocks N)).IccExtend H.coe_nonneg s) c := hi.symm
  rw [hi']

/-- (C3)–(C4) at the subclass's free constants on the actual run. -/
theorem formation_rows (D : PhysicalCouplingData H N n T Unit) {m : ℝ}
    (hd : HomSubclass D.data m) (hm : 0 ≤ m) (hβ0 : 0 ≤ D.data.β) (hβ1 : D.data.β < 1)
    (hlam : 0 < D.data.rate ()) (hstart : D.start.val = 0)
    (c : HorizonTime H) (U : Fin N → ℝ)
    (hinput : ∀ s ∈ Icc (0 : ℝ) c, D.world.input (emptyHistory (Fin N)) s = U)
    (a : Fin N → ℝ) (ha : ∀ j, 0 ≤ a j) (hA : 0 < ∑ j, a j ^ 2) {t₀ εx b X Umax Kref εW : ℝ}
    (ht₀ : 0 < t₀) (ht₀c : t₀ ≤ c) (hεx : 0 ≤ εx) (hb : 0 ≤ b) (hX : 0 ≤ X)
    (hU : ∀ i, |U i| ≤ Umax)
    (hclose : ∀ t : HorizonTime H, t ≤ c → ∀ j,
      |mindActivity (D.response (emptyClocks N) t) j - a j * ramp t₀ t| ≤ εx)
    (hboxx : ∀ t : HorizonTime H, t ≤ c → ∀ j,
      (0 ≤ mindActivity (D.response (emptyClocks N) t) j ∧
        mindActivity (D.response (emptyClocks N) t) j ≤ X) ∧
      (0 ≤ mindTrace (D.response (emptyClocks N) t) j () ∧
        mindTrace (D.response (emptyClocks N) t) j () ≤ X))
    (hdriver : ∀ t : HorizonTime H, t ≤ c → ∀ i j, |D.driver t (.inl (i, j))| ≤ b)
    (href : ∀ t ∈ Icc (0 : ℝ) c, ∀ i,
      ‖euclideanLift (coholdRow m D.data.β (U i) (a i) a 0 t)‖ ≤ Kref)
    (hcert : let ζ := 1 - D.data.β
      let A := ‖euclideanLift a‖
      let Dx := A * (t₀ / 2) + Real.sqrt N * εx * c
      let Dp := Dx + A / D.data.rate ()
      let Ai := m * ((ζ * Real.sqrt N * X + D.data.β) * Dx + ζ * A * Dp)
      let Fi := m * ((ζ * Umax + D.data.β * X) * Dp + D.data.β * A * Dx)
      (Kref * Ai + Fi + 3 * (Real.sqrt N * b)) * Real.exp Ai ≤ εW) :
    ∀ i j, |mindRelation (D.response (emptyClocks N) c) i j -
      coholdRow m D.data.β (U i) (a i) a 0 c j| ≤ εW := by
  intro i j
  set xE := D.response (emptyClocks N) with hxE
  set β := D.data.β
  set lam := D.data.rate ()
  have hcH : (c : ℝ) ≤ H := c.property.2
  have hc0 : (0 : ℝ) ≤ c := c.property.1
  let E : ℝ → MindState (Fin N) n T Unit := xE.IccExtend H.coe_nonneg
  have hE : Continuous E := (xE.IccExtend H.coe_nonneg).continuous
  have hEt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) : E t = xE ⟨t, ht⟩ :=
    Set.IccExtend_of_mem H.coe_nonneg xE ht
  have hmemH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) c) : t ∈ Icc (0 : ℝ) H := ⟨ht.1, ht.2.trans hcH⟩
  let xs : ℝ → Fin N → ℝ := fun s j ↦ mindActivity (E s) j
  let rs : ℝ → Fin N → ℝ := fun s j ↦ mindTrace (E s) j ()
  let ws : ℝ → Fin N → ℝ := fun s j ↦ mindRelation (E s) i j
  let dv : ℝ → MindState (Fin N) n T Unit := D.driver.IccExtend H.coe_nonneg
  let ξ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ euclideanLift (fun j ↦ dv s (.inl (i, j)))
  have hxs : Continuous xs := continuous_pi fun j ↦ (continuous_apply _).comp hE
  have hrs : Continuous rs := continuous_pi fun j ↦ (continuous_apply _).comp hE
  have hws : Continuous ws := continuous_pi fun j ↦ (continuous_apply _).comp hE
  have hξ : Continuous ξ := euclideanLift.continuous.comp
    (continuous_pi fun j ↦ (continuous_apply _).comp (D.driver.IccExtend H.coe_nonneg).continuous)
  have hE0 : E 0 = 0 := by
    rw [hEt 0 ⟨le_rfl, H.coe_nonneg⟩, (physical_response_spec D (emptyClocks N)).1, hstart]
  -- the row's integral equation on [0,c]
  have heq : ∀ t ∈ Icc (0 : ℝ) c, euclideanLift (ws t) = euclideanLift (ws 0) +
      (∫ u in (0 : ℝ)..t, euclideanLift (rowWriter m β (U i) i (xs u) (rs u) (ws u))) + ξ t := by
    intro t ht
    have hcont : Continuous (fun u ↦ euclideanLift (rowWriter m β (U i) i (xs u) (rs u) (ws u))) :=
      euclideanLift.continuous.comp ((rowWriter_continuous m β (U i) i).comp
        (hxs.prodMk (hrs.prodMk hws)))
    ext k
    have hi := (PiLp.proj 2 (fun _ : Fin N ↦ ℝ) k :
      EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).intervalIntegral_comp_comm (μ := volume)
        (hcont.intervalIntegrable 0 t)
    have hco := empty_coordinate D (.inl (i, k)) rfl ⟨t, hmemH t ht⟩
    change (∫ u in (0 : ℝ)..t, rowWriter m β (U i) i (xs u) (rs u) (ws u) k) =
      (∫ u in (0 : ℝ)..t, euclideanLift (rowWriter m β (U i) i (xs u) (rs u) (ws u))) k at hi
    change mindRelation (E t) i k = mindRelation (E 0) i k +
      (∫ u in (0 : ℝ)..t, euclideanLift (rowWriter m β (U i) i (xs u) (rs u) (ws u))) k +
        dv t (.inl (i, k))
    rw [← hi, hEt t (hmemH t ht), hE0]
    have hdv : dv t = D.driver ⟨t, hmemH t ht⟩ := Set.IccExtend_of_mem H.coe_nonneg D.driver _
    rw [hdv]
    change xE ⟨t, _⟩ (.inl (i, k)) = (0 : MindState (Fin N) n T Unit) (.inl (i, k)) + _ + _
    have hint : (∫ u in (0 : ℝ)..t, assembledDrift D.data (D.world.input (emptyHistory (Fin N)) u)
        0 (E u) (.inl (i, k))) =
          ∫ u in (0 : ℝ)..t, rowWriter m β (U i) i (xs u) (rs u) (ws u) k := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      have huc : u ∈ Icc (0 : ℝ) c := ⟨hu.1, hu.2.trans ht.2⟩
      change assembledDrift D.data (D.world.input (emptyHistory (Fin N)) u) 0 (E u) (.inl (i, k)) =
        rowWriter m β (U i) i (xs u) (rs u) (ws u) k
      rw [hinput u huc, hom_relation hd]
      rfl
    rw [hco, hstart]
    change (0 : MindState (Fin N) n T Unit) (.inl (i, k)) + (∫ u in (0 : ℝ)..t,
      assembledDrift D.data (D.world.input (emptyHistory (Fin N)) u) 0 (E u) (.inl (i, k))) +
        D.driver ⟨t, _⟩ (.inl (i, k)) = _
    rw [hint]
  have hbox : ∀ t ∈ Icc (0 : ℝ) c, ∀ k, (0 ≤ xs t k ∧ xs t k ≤ X) ∧ (0 ≤ rs t k ∧ rs t k ≤ X) := by
    intro t ht k
    have := hboxx ⟨t, hmemH t ht⟩ (by change t ≤ (c : ℝ); exact ht.2) k
    simpa only [xs, rs, hEt t (hmemH t ht)] using this
  have hξb : ∀ t ∈ Icc (0 : ℝ) c, ‖ξ t‖ ≤ Real.sqrt N * b := by
    intro t ht
    apply lift_sup_norm hb
    intro k
    have hdv : dv t = D.driver ⟨t, hmemH t ht⟩ := Set.IccExtend_of_mem H.coe_nonneg D.driver _
    simp only [hdv]
    exact hdriver ⟨t, hmemH t ht⟩ (by change t ≤ (c : ℝ); exact ht.2) i k
  have hg := row_error_gronwall hm hβ0 hβ1 hX (hU i) hc0 i a 0 ha hA xs rs ws ξ hxs hrs hws hξ
    hbox hξb (fun t ht ↦ href t ht i) heq
  simp only at hg
  -- the two lags
  have hclose' : ∀ u ∈ Icc (0 : ℝ) c, ∀ k, |xs u k - a k * ramp t₀ u| ≤ εx := by
    intro u hu k
    have := hclose ⟨u, hmemH u hu⟩ (by change u ≤ (c : ℝ); exact hu.2) k
    simpa only [xs, hEt u (hmemH u hu)] using this
  have hDx := activity_lag ht₀ ht₀c hεx a xs hxs hclose'
  have htr : ∀ t ∈ Icc (0 : ℝ) c, ∀ k, 
      rs t k = rs 0 k + ∫ s in (0 : ℝ)..t, lam * (xs s k - rs s k) := by
    intro t ht k
    have hco := empty_coordinate D (.inr (.inr (.inr (k, ())))) rfl ⟨t, hmemH t ht⟩
    have hdtr := D.driver_trace ⟨t, hmemH t ht⟩ k ()
    simp only [mindTrace] at hdtr
    change mindTrace (E t) k () = mindTrace (E 0) k () + _
    rw [hEt t (hmemH t ht), hE0]
    change xE ⟨t, _⟩ (.inr (.inr (.inr (k, ())))) = (0 : MindState (Fin N) n T Unit) _ + _
    rw [hco, hstart, hdtr, add_zero]
    rfl
  have hrs0 : rs 0 = 0 := by funext k; simp only [rs, hE0]; rfl
  have hDp := trace_lag hlam hc0 a xs rs hxs hrs hrs0 htr
  set A := ‖euclideanLift a‖
  set ζ := 1 - β
  have hζ0 : 0 ≤ ζ := by linarith
  set Dx := A * (t₀ / 2) + Real.sqrt N * εx * c
  set Dp := Dx + A / lam
  have hix : Continuous fun u ↦ ‖euclideanLift (xs u - a)‖ :=
    (euclideanLift.continuous.comp (hxs.sub continuous_const)).norm
  have hir : Continuous fun u ↦ ‖euclideanLift (rs u - a)‖ :=
    (euclideanLift.continuous.comp (hrs.sub continuous_const)).norm
  have hIx : (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖) ≤ Dx := by
    have := hDx; simpa [Dx, mul_comm] using this
  have hIr : (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖) ≤ Dp := by
    have := hDp; simp only [Dp]; linarith
  have hIx0 : 0 ≤ ∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖ :=
    intervalIntegral.integral_nonneg hc0 fun _ _ ↦ norm_nonneg _
  have hIr0 : 0 ≤ ∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖ :=
    intervalIntegral.integral_nonneg hc0 fun _ _ ↦ norm_nonneg _
  have hκ : (∫ u in (0 : ℝ)..c, m * (((1 - β) * Real.sqrt N * X + β) *
      ‖euclideanLift (xs u - a)‖ + (1 - β) * A * ‖euclideanLift (rs u - a)‖)) =
      m * ((ζ * Real.sqrt N * X + β) * (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖) +
        ζ * A * (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖)) := by
    have hc1 : Continuous fun u ↦ ((1 - β) * Real.sqrt N * X + β) * ‖euclideanLift (xs u - a)‖ :=
      continuous_const.mul hix
    have hc2 : Continuous fun u ↦ (1 - β) * A * ‖euclideanLift (rs u - a)‖ :=
      continuous_const.mul hir
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hφ : (∫ u in (0 : ℝ)..c, m * (((1 - β) * Umax + β * X) * ‖euclideanLift (rs u - a)‖ +
      β * A * ‖euclideanLift (xs u - a)‖)) =
      m * ((ζ * Umax + β * X) * (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖) +
        β * A * (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖)) := by
    have hc1 : Continuous fun u ↦ ((1 - β) * Umax + β * X) * ‖euclideanLift (rs u - a)‖ :=
      continuous_const.mul hir
    have hc2 : Continuous fun u ↦ β * A * ‖euclideanLift (xs u - a)‖ :=
      continuous_const.mul hix
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hκ, hφ] at hg
  have hU0 : 0 ≤ Umax := (abs_nonneg _).trans (hU i)
  have hA0 : 0 ≤ A := norm_nonneg _
  set Ai := m * ((ζ * Real.sqrt N * X + β) * Dx + ζ * A * Dp)
  set Fi := m * ((ζ * Umax + β * X) * Dp + β * A * Dx)
  have hKref : 0 ≤ Kref := (norm_nonneg _).trans (href 0 ⟨le_rfl, hc0⟩ i)
  have hAi : m * ((ζ * Real.sqrt N * X + β) * (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖) +
      ζ * A * (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖)) ≤ Ai := by
    apply mul_le_mul_of_nonneg_left _ hm
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hIx (by positivity)
    · exact mul_le_mul_of_nonneg_left hIr (by positivity)
  have hFi : m * ((ζ * Umax + β * X) * (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖) +
      β * A * (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖)) ≤ Fi := by
    apply mul_le_mul_of_nonneg_left _ hm
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hIr (by positivity)
    · exact mul_le_mul_of_nonneg_left hIx (by positivity)
  have hw0 : ws 0 - 0 = 0 := by funext k; simp [ws, hE0, mindRelation]
  rw [hw0, map_zero, norm_zero, zero_add] at hg
  have hmono : (Kref * (m * ((ζ * Real.sqrt N * X + β) *
      (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖) +
        ζ * A * (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖))) +
      m * ((ζ * Umax + β * X) * (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖) +
        β * A * (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖)) + 3 * (Real.sqrt N * b)) *
      Real.exp (m * ((ζ * Real.sqrt N * X + β) *
        (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖) +
          ζ * A * (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖))) ≤
      (Kref * Ai + Fi + 3 * (Real.sqrt N * b)) * Real.exp Ai := by
    have hpos : 0 ≤ Kref * (m * ((ζ * Real.sqrt N * X + β) *
        (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖) +
          ζ * A * (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖))) +
        m * ((ζ * Umax + β * X) * (∫ u in (0 : ℝ)..c, ‖euclideanLift (rs u - a)‖) +
          β * A * (∫ u in (0 : ℝ)..c, ‖euclideanLift (xs u - a)‖)) + 3 * (Real.sqrt N * b) := by
      positivity
    apply mul_le_mul _ (Real.exp_le_exp.mpr hAi) (Real.exp_pos _).le (by
      have : 0 ≤ Ai := by positivity
      positivity)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hAi hKref) hFi) le_rfl
  have hfinal := hg.trans (hmono.trans hcert)
  have hco := coord_le_lift (ws c - coholdRow m β (U i) (a i) a 0 c) j
  have hEc : E c = xE c := hEt c ⟨hc0, hcH⟩
  calc |mindRelation (xE c) i j - coholdRow m β (U i) (a i) a 0 c j| =
        |(ws c - coholdRow m β (U i) (a i) a 0 c) j| := by
          simp only [Pi.sub_apply, ws, hEc]
    _ ≤ _ := hco
    _ ≤ εW := hfinal

end
end MindFormal.A798CoPresentRecruit
