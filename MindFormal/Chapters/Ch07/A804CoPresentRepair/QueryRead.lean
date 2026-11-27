import MindFormal.Chapters.Ch07.A804CoPresentRepair.Formation
import MindFormal.Chapters.Ch07.A804CoPresentRepair.QueryTarget
import MindFormal.Tools.A804CoPresentRepair.Envelope

set_option linter.style.header false

/-! (C7)–(C8) on the actual empty-record run: from the entering state the query
read lands within E_Q of the held fixed point, with learning continuing,
reflection, the activity and trace caps, and the link cap K₁ all derived. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory CoholdingCertificate AccessibleOutcome
open scoped NNReal BigOperators

variable {H : ℝ≥0} {N n : ℕ} {T : Type*} [Fintype T]

theorem empty_activity_dynamics (D : PhysicalCouplingData H N n T Unit) (i : Fin N) :
    ScalarDynamics H.coe_nonneg (pathCoordinate (D.response (emptyClocks N)) (.inr (.inl i)))
      (pathCoordinate D.driver (.inr (.inl i)))
      (fun s ↦ D.data.activity.ν * (normalizedTarget D.data.activity.σ D.data.activity.g
        (assembledInputs D.data (D.world.input (emptyHistory (Fin N)) s) 0
          ((D.response (emptyClocks N)).IccExtend H.coe_nonneg s)) i -
        (pathCoordinate (D.response (emptyClocks N)) (.inr (.inl i))).IccExtend
          H.coe_nonneg s)) := by
  simpa only [PhysicalCouplingData.scalarTarget, emptyClocks, empty_pulse] using
    physical_scalar_dynamics D (emptyClocks N) i

theorem empty_trace_dynamics (D : PhysicalCouplingData H N n T Unit) (j : Fin N)
    (hlam : 0 < D.data.rate ()) :
    ScalarDynamics H.coe_nonneg (pathCoordinate (D.response (emptyClocks N))
        (.inr (.inr (.inr (j, ()))))) 0
      (fun s ↦ (⟨D.data.rate (), hlam.le⟩ : ℝ≥0) *
        ((pathCoordinate (D.response (emptyClocks N)) (.inr (.inl j))).IccExtend H.coe_nonneg s -
        (pathCoordinate (D.response (emptyClocks N)) (.inr (.inr (.inr (j, ()))))).IccExtend
          H.coe_nonneg s)) := by
  have hc : Continuous (fun s ↦ (⟨D.data.rate (), hlam.le⟩ : ℝ≥0) *
      ((pathCoordinate (D.response (emptyClocks N)) (.inr (.inl j))).IccExtend H.coe_nonneg s -
      (pathCoordinate (D.response (emptyClocks N)) (.inr (.inr (.inr (j, ()))))).IccExtend
        H.coe_nonneg s)) := by fun_prop
  refine ⟨hc.intervalIntegrable _ _, ⟨0, rfl, monotone_const, fun _ _ _ _ ↦ rfl, fun t ↦ ?_⟩,
    fun t ↦ ((physical_response_spec D (emptyClocks N)).2.1 t).2 j ()⟩
  have hco := empty_coordinate D (.inr (.inr (.inr (j, ())))) rfl t
  have hdtr := D.driver_trace t j ()
  simp only [mindTrace] at hdtr
  have h0 := (physical_response_spec D (emptyClocks N)).1
  change D.response (emptyClocks N) t (.inr (.inr (.inr (j, ())))) =
    D.response (emptyClocks N) ⟨0, le_rfl, H.coe_nonneg⟩ (.inr (.inr (.inr (j, ())))) + _ +
      ((0 : ℝ) - 0) + 0
  rw [hco, hdtr, h0]
  simp only [add_zero, sub_self]
  rfl

set_option maxHeartbeats 2000000 in
-- The read assembles the caps, the link bootstrap and the envelope in one statement.
/-- (C7)–(C8) on the actual run, from its entering state at the query start c:
with the held query input uQ, the fixed point x* = T(x*, G), the printed caps
X, X_in, K₁ and budgets b'_x, b'_W, every activity stays below X and the read at
the horizon is within E_Q = X e^{-ν(1-L)(H-c)} + ((N+1)N X d_W/σ + 4b'_x)/(1-L) of
x*, where L = (N+1)‖G‖_∞/σ and d_W = ε_W + m(H-c)F_W + b'_W. -/
theorem query_read (D : PhysicalCouplingData H N n T Unit) {m : ℝ}
    (hd : HomSubclass D.data m) (hm : 0 ≤ m) (hβ0 : 0 ≤ D.data.β) (hβ1 : D.data.β ≤ 1)
    (hlam : 0 < D.data.rate ()) (c : HorizonTime H) (uQ : Fin N → ℝ)
    (hinput : ∀ s, (c : ℝ) < s → s ≤ H → D.world.input (emptyHistory (Fin N)) s = uQ)
    (G : Fin N → Fin N → ℝ) (xs : Fin N → ℝ)
    (hxs : ∀ i, xs i = normalizedTarget D.data.activity.σ D.data.activity.g
      (fun j ↦ max (uQ j + ∑ k, G j k * xs k) 0) i)
    {X Xin εW UQ K1 Gmax Ginf bx bW : ℝ} (hX : 0 ≤ X) (hbx : 0 ≤ bx) (hbW : 0 ≤ bW)
    (hεW : 0 ≤ εW) (hK10 : 0 ≤ K1) (hUQ0 : 0 ≤ UQ) (hUQ : ∀ j, |uQ j| ≤ UQ)
    (hGmax : ∀ j k, |G j k| ≤ Gmax) (hGinf0 : 0 ≤ Ginf) (hGinf : ∀ j, ∑ k, |G j k| ≤ Ginf)
    (hL : ((N : ℝ) + 1) * Ginf / D.data.activity.σ < 1)
    (hcapx : max Xin (1 - D.data.activity.g) + 4 * bx < X)
    (hK1 : Gmax + (εW + m * ((H : ℝ) - c) * ((1 - D.data.β) * X * (UQ + N * K1 * X) +
      D.data.β * X * (X + K1)) + bW) < K1)
    (hW0 : ∀ j k, |mindRelation (D.response (emptyClocks N) c) j k - G j k| ≤ εW)
    (hx0 : ∀ j, mindActivity (D.response (emptyClocks N) c) j ≤ Xin)
    (hr0 : ∀ j, mindTrace (D.response (emptyClocks N) c) j () ≤ X)
    (hdx : ∀ s : HorizonTime H, c ≤ s → ∀ j,
      |D.driver s (.inr (.inl j)) - D.driver c (.inr (.inl j))| ≤ bx)
    (hdW : ∀ s : HorizonTime H, c ≤ s → ∀ j k,
      |D.driver s (.inl (j, k)) - D.driver c (.inl (j, k))| ≤ bW) :
    let dW := εW + m * ((H : ℝ) - c) * ((1 - D.data.β) * X * (UQ + N * K1 * X) +
      D.data.β * X * (X + K1)) + bW
    let L := ((N : ℝ) + 1) * Ginf / D.data.activity.σ
    let EQ := X * Real.exp (-D.data.activity.ν * (1 - L) * ((H : ℝ) - c)) +
      (((N : ℝ) + 1) * N * X * dW / D.data.activity.σ + 4 * bx) / (1 - L)
    (∀ s : HorizonTime H, c ≤ s → ∀ j, mindActivity (D.response (emptyClocks N) s) j ≤ X) ∧
      ∀ i, |mindActivity (D.response (emptyClocks N) ⟨H, H.coe_nonneg, le_rfl⟩) i - xs i| ≤ EQ := by
  intro dW L EQ
  have hdWdef : dW = εW + m * ((H : ℝ) - c) * ((1 - D.data.β) * X * (UQ + N * K1 * X) +
      D.data.β * X * (X + K1)) + bW := rfl
  have hLdef : L = ((N : ℝ) + 1) * Ginf / D.data.activity.σ := rfl
  have hEQdef : EQ = X * Real.exp (-D.data.activity.ν * (1 - L) * ((H : ℝ) - c)) +
      (((N : ℝ) + 1) * N * X * dW / D.data.activity.σ + 4 * bx) / (1 - L) := rfl
  clear_value EQ L dW
  set xE := D.response (emptyClocks N) with hxE
  set σ := D.data.activity.σ
  set g := D.data.activity.g
  set ν := D.data.activity.ν
  set β := D.data.β
  have hσ : 0 < σ := D.data.activity.σ_pos
  have hν : 0 < ν := D.data.activity.ν_pos
  have hg1 : g < 1 := D.data.activity.g_lt_one
  have hg0 : 0 < g := D.data.activity.g_pos
  have hc0 : (0 : ℝ) ≤ c := c.property.1
  have hcH : (c : ℝ) ≤ H := c.property.2
  set H' := (H : ℝ) - c with hH'def
  have hH' : 0 ≤ H' := sub_nonneg.mpr hcH
  let νn : ℝ≥0 := ⟨ν, hν.le⟩
  let sh : C(HorizonTime H', HorizonTime H) :=
    ⟨fun t ↦ ⟨c + t, by linarith [t.property.1], by linarith [t.property.2]⟩, by fun_prop⟩
  have hsh (t : HorizonTime H') : ((sh t : HorizonTime H) : ℝ) = c + t := rfl
  have hsh0 : sh ⟨0, le_rfl, hH'⟩ = c := Subtype.ext (by simp [sh])
  have hshc (t : HorizonTime H') : c ≤ sh t := by
    change (c : ℝ) ≤ c + t; linarith [t.property.1]
  have hExt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) H') :
      xE.IccExtend H.coe_nonneg (c + s) = xE ⟨c + s, by linarith [hs.1], by linarith [hs.2]⟩ :=
    Set.IccExtend_of_mem H.coe_nonneg xE ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hzE (u : ℝ) (huI : u - c ∈ Icc (0 : ℝ) H') :
      xE.IccExtend H.coe_nonneg u = xE (sh ⟨u - c, huI⟩) := by
    have hmem : u ∈ Icc (0 : ℝ) H := ⟨by linarith [huI.1], by linarith [huI.2]⟩
    rw [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem H.coe_nonneg xE hmem]
    congr 1; exact Subtype.ext (by simp [sh])
  -- the query target, with the query input at every instant
  let tQ : Fin N → ℝ → ℝ := fun i s ↦ normalizedTarget σ g
    (assembledInputs D.data uQ 0 (xE.IccExtend H.coe_nonneg (c + s))) i
  have hJnn (z : MindState (Fin N) n T Unit) (j : Fin N) : 0 ≤ assembledInputs D.data uQ 0 z j := by
    rw [hom_inputs hd]; exact le_max_right _ _
  have htQb (i : Fin N) (s : ℝ) : 0 ≤ tQ i s ∧ tQ i s < 1 - g :=
    normalizedTarget_bounds σ g _ i hσ hg0 hg1 (hJnn _)
  -- the activity on the query window
  let xa : Fin N → C(HorizonTime H', ℝ) := fun i ↦
    (pathCoordinate xE (.inr (.inl i))).comp sh
  let wa : Fin N → C(HorizonTime H', ℝ) := fun i ↦
    (pathCoordinate D.driver (.inr (.inl i))).comp sh
  have hdyn (i : Fin N) : ScalarDynamics hH' (xa i) (wa i)
      (fun t ↦ (νn : ℝ) * (tQ i t - (xa i).IccExtend hH' t)) := by
    have h := scalarDynamics_shift H.coe_nonneg hc0 hcH _ _ _ (empty_activity_dynamics D i)
    apply scalarDynamics_congr hH' _ _ h
    intro s hs
    have hsI : s ∈ Icc (0 : ℝ) H' := ⟨hs.1.le, hs.2⟩
    change ν * (normalizedTarget σ g (assembledInputs D.data
      (D.world.input (emptyHistory (Fin N)) (c + s)) 0 (xE.IccExtend H.coe_nonneg (c + s))) i -
      (pathCoordinate xE (.inr (.inl i))).IccExtend H.coe_nonneg (c + s)) =
      ν * (tQ i s - (xa i).IccExtend hH' s)
    rw [hinput (c + s) (by linarith [hs.1]) (by linarith [hs.2])]
    congr 2
    have h1 : (xa i).IccExtend hH' s = xa i ⟨s, hsI⟩ := by
      rw [ContinuousMap.coe_IccExtend]; exact Set.IccExtend_of_mem hH' _ hsI
    rw [h1]
    change (xE.IccExtend H.coe_nonneg (c + s)) (.inr (.inl i)) = xE (sh ⟨s, hsI⟩) (.inr (.inl i))
    rw [hExt s hsI]
    rfl
  have hwa (i : Fin N) (s : HorizonTime H') : |wa i s - wa i ⟨0, le_rfl, hH'⟩| ≤ bx := by
    change |D.driver (sh s) (.inr (.inl i)) - D.driver (sh ⟨0, le_rfl, hH'⟩) (.inr (.inl i))| ≤ bx
    rw [hsh0]; exact hdx (sh s) (hshc s) i
  have hxa0 (i : Fin N) : xa i ⟨0, le_rfl, hH'⟩ = mindActivity (xE c) i := by
    change xE (sh _) (.inr (.inl i)) = _; rw [hsh0]; rfl
  -- activity cap
  have hcapA (i : Fin N) (t : HorizonTime H') : xa i t ≤ X := by
    have h := scalar_cap hH' νn hν (xa i) (wa i) (tQ i) (1 - g) bx (by linarith) hbx (hdyn i)
      (fun s ↦ ⟨(htQb i s).1, (htQb i s).2.le⟩) (hwa i) t
    rw [hxa0] at h
    have := max_le_max (hx0 i) (le_refl (1 - g))
    linarith
  have hact (t : HorizonTime H') (j : Fin N) :
      0 ≤ mindActivity (xE (sh t)) j ∧ mindActivity (xE (sh t)) j ≤ X :=
    ⟨((physical_response_spec D (emptyClocks N)).2.1 (sh t)).1 j, hcapA j t⟩
  -- trace cap
  have hcapR (j : Fin N) (t : HorizonTime H') : mindTrace (xE (sh t)) j () ≤ X := by
    let lamn : ℝ≥0 := ⟨D.data.rate (), hlam.le⟩
    let xr : C(HorizonTime H', ℝ) := (pathCoordinate xE (.inr (.inr (.inr (j, ()))))).comp sh
    let tr : ℝ → ℝ := fun s ↦ (pathCoordinate xE (.inr (.inl j))).IccExtend H.coe_nonneg (c + s)
    have h := scalarDynamics_shift H.coe_nonneg hc0 hcH _ _ _ (empty_trace_dynamics D j hlam)
    have hdynr : ScalarDynamics hH' xr 0 (fun t ↦ (lamn : ℝ) * (tr t - xr.IccExtend hH' t)) := by
      have h' := scalarDynamics_congr hH' _ _ h (f' := fun t ↦ (lamn : ℝ) *
        (tr t - xr.IccExtend hH' t)) (by
          intro s hs
          have hsI : s ∈ Icc (0 : ℝ) H' := ⟨hs.1.le, hs.2⟩
          change (lamn : ℝ) * (tr s - (pathCoordinate xE (.inr (.inr (.inr (j, ()))))).IccExtend
            H.coe_nonneg (c + s)) = (lamn : ℝ) * (tr s - xr.IccExtend hH' s)
          congr 2
          have h2 : xr.IccExtend hH' s = xr ⟨s, hsI⟩ := by
            rw [ContinuousMap.coe_IccExtend]; exact Set.IccExtend_of_mem hH' _ hsI
          rw [h2]
          change (xE.IccExtend H.coe_nonneg (c + s)) _ = xE (sh ⟨s, hsI⟩) _
          rw [hExt s hsI]; rfl)
      simpa using h'
    have hb := scalar_cap hH' lamn hlam xr 0 tr X 0 hX le_rfl hdynr (by
      intro s
      have hsI : (s : ℝ) ∈ Icc (0 : ℝ) H' := s.property
      have : tr s = xa j s := by
        change (xE.IccExtend H.coe_nonneg (c + s)) (.inr (.inl j)) = xE (sh s) (.inr (.inl j))
        rw [hExt s hsI]; rfl
      rw [this]; exact ⟨(hact s j).1, hcapA j s⟩) (by intro s; simp) t
    have hxr0 : xr ⟨0, le_rfl, hH'⟩ = mindTrace (xE c) j () := by
      change xE (sh _) _ = _; rw [hsh0]; rfl
    rw [hxr0, max_eq_right (hr0 j)] at hb
    change xr t ≤ X
    linarith
  -- the link cap K₁ and the link deviation d_W along the window
  set FW := (1 - β) * X * (UQ + N * K1 * X) + β * X * (X + K1) with hFWdef
  have hdWeq : dW = εW + m * H' * FW + bW := hdWdef
  have hK1' : Gmax + dW < K1 := by rw [hdWdef]; exact hK1
  have hζ0 : 0 ≤ 1 - β := by linarith
  have hFW0 : 0 ≤ FW := by positivity
  have hdW0 : εW ≤ dW := by
    have : 0 ≤ m * H' * FW := by positivity
    linarith
  obtain ⟨-, -, hf₀, -⟩ := physical_response_spec D (emptyClocks N)
  have hfint : IntervalIntegrable (fun u ↦ assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) u) 0 (xE.IccExtend H.coe_nonneg u)) volume 0 H := by
    simpa only [emptyClocks, empty_pulse] using hf₀
  have hWeq (t : HorizonTime H') (j k : Fin N) :
      mindRelation (xE (sh t)) j k - mindRelation (xE c) j k =
        (∫ u in (c : ℝ)..(c + t), assembledDrift D.data (D.world.input (emptyHistory (Fin N)) u)
          0 (xE.IccExtend H.coe_nonneg u) (.inl (j, k))) +
        (D.driver (sh t) (.inl (j, k)) - D.driver c (.inl (j, k))) := by
    have h1 := empty_coordinate D (.inl (j, k)) rfl (sh t)
    have h2 := empty_coordinate D (.inl (j, k)) rfl c
    change xE (sh t) (.inl (j, k)) - xE c (.inl (j, k)) = _
    rw [h1, h2, hsh t]
    have hcoord : IntervalIntegrable (fun u ↦ assembledDrift D.data
        (D.world.input (emptyHistory (Fin N)) u) 0 (xE.IccExtend H.coe_nonneg u) (.inl (j, k)))
        volume 0 H :=
      ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CoordinateIndex (Fin N) n T Unit ↦ ℝ)
          (.inl (j, k))).integrable_comp hfint.1,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : CoordinateIndex (Fin N) n T Unit ↦ ℝ)
          (.inl (j, k))).integrable_comp hfint.2⟩
    have hA : IntervalIntegrable _ volume 0 (c + t) := hcoord.mono_set (by
      rw [uIcc_of_le (by linarith [t.property.1]), uIcc_of_le H.coe_nonneg]
      exact Icc_subset_Icc le_rfl (by linarith [t.property.2]))
    have hB : IntervalIntegrable _ volume 0 c := hcoord.mono_set (by
      rw [uIcc_of_le hc0, uIcc_of_le H.coe_nonneg]; exact Icc_subset_Icc le_rfl hcH)
    rw [← intervalIntegral.integral_interval_sub_left hA hB]
    ring
  -- the writer bound under the cap
  have hdrift (u : ℝ) (hu : u ∈ Ioc (c : ℝ) H)
      (hK : ∀ j k, |mindRelation (xE.IccExtend H.coe_nonneg u) j k| ≤ K1) (j k : Fin N) :
      |assembledDrift D.data (D.world.input (emptyHistory (Fin N)) u) 0
        (xE.IccExtend H.coe_nonneg u) (.inl (j, k))| ≤ m * FW := by
    have huI : u - c ∈ Icc (0 : ℝ) H' := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hz : xE.IccExtend H.coe_nonneg u = xE (sh ⟨u - c, huI⟩) := hzE u huI
    rw [hinput u hu.1 hu.2, hom_relation hd]
    rw [hz] at hK ⊢
    have hxj := hact ⟨u - c, huI⟩ j
    have hxl := hact ⟨u - c, huI⟩
    have hrk : 0 ≤ mindTrace (xE (sh ⟨u - c, huI⟩)) k () ∧
        mindTrace (xE (sh ⟨u - c, huI⟩)) k () ≤ X :=
      ⟨((physical_response_spec D (emptyClocks N)).2.1 _).2 k (), hcapR k _⟩
    set z := xE (sh ⟨u - c, huI⟩)
    have hpred : |uQ j - ∑ l, mindRelation z j l * mindActivity z l| ≤ UQ + N * K1 * X := by
      refine (abs_sub _ _).trans (add_le_add (hUQ j) ?_)
      calc |∑ l, mindRelation z j l * mindActivity z l| ≤
          ∑ l, |mindRelation z j l * mindActivity z l| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, K1 * X := Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul, abs_of_nonneg (hxl l).1]
            exact mul_le_mul (hK j l) (hxl l).2 (hxl l).1 hK10
        _ = N * K1 * X := by simp; ring
    have hdiff : |mindTrace z k () - mindRelation z j k| ≤ X + K1 := by
      refine (abs_sub _ _).trans (add_le_add ?_ (hK j k))
      rw [abs_of_nonneg hrk.1]; exact hrk.2
    rw [abs_mul, abs_of_nonneg hm]
    apply mul_le_mul_of_nonneg_left _ hm
    have hb1 : |(1 - β) * mindTrace z k () *
        (uQ j - ∑ l, mindRelation z j l * mindActivity z l)| ≤
        (1 - β) * X * (UQ + N * K1 * X) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hζ0, abs_of_nonneg hrk.1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrk.2 hζ0) hpred (abs_nonneg _)
        (by positivity)
    have hb2 : |β * mindActivity z j * (mindTrace z k () - mindRelation z j k)| ≤
        β * X * (X + K1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg hxj.1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hxj.2 hβ0) hdiff (abs_nonneg _)
        (by positivity)
    exact (abs_add_le _ _).trans (add_le_add hb1 hb2)
  -- the deviation at time t given the cap through t
  have hdevW (t : HorizonTime H')
      (hcap : ∀ u ∈ Ioc (c : ℝ) (c + t), ∀ j k,
        |mindRelation (xE.IccExtend H.coe_nonneg u) j k| ≤ K1)
      (j k : Fin N) : |mindRelation (xE (sh t)) j k - G j k| ≤ dW := by
    have hint : |∫ u in (c : ℝ)..(c + t), assembledDrift D.data
        (D.world.input (emptyHistory (Fin N)) u) 0 (xE.IccExtend H.coe_nonneg u) (.inl (j, k))| ≤
        m * FW * H' := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (c : ℝ)) (b := c + t)
        (C := m * FW) (f := fun u ↦ assembledDrift D.data
          (D.world.input (emptyHistory (Fin N)) u) 0 (xE.IccExtend H.coe_nonneg u) (.inl (j, k)))
        (by
          intro u hu
          rw [uIoc_of_le (by linarith [t.property.1])] at hu
          exact hdrift u ⟨hu.1, hu.2.trans (by linarith [t.property.2])⟩ (hcap u hu) j k)
      rw [Real.norm_eq_abs] at this
      refine this.trans ?_
      rw [show c + (t : ℝ) - c = t by ring, abs_of_nonneg t.property.1]
      exact mul_le_mul_of_nonneg_left t.property.2 (by positivity)
    have hdr := hdW (sh t) (hshc t) j k
    have hsplit : mindRelation (xE (sh t)) j k - G j k =
        (mindRelation (xE c) j k - G j k) +
          (mindRelation (xE (sh t)) j k - mindRelation (xE c) j k) := by ring
    rw [hsplit, hWeq t j k]
    calc _ ≤ |mindRelation (xE c) j k - G j k| + (|∫ u in (c : ℝ)..(c + t), assembledDrift D.data
          (D.world.input (emptyHistory (Fin N)) u) 0 (xE.IccExtend H.coe_nonneg u) (.inl (j, k))| +
          |D.driver (sh t) (.inl (j, k)) - D.driver c (.inl (j, k))|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ εW + (m * FW * H' + bW) := add_le_add (hW0 j k) (add_le_add hint hdr)
      _ = dW := by rw [hdWeq]; ring
  -- the bootstrap
  let pW : C(HorizonTime H', Fin N × Fin N → ℝ) :=
    ⟨fun t jk ↦ mindRelation (xE (sh t)) jk.1 jk.2 - G jk.1 jk.2, by
      apply continuous_pi; intro jk
      exact ((continuous_apply _).comp (xE.continuous.comp sh.continuous)).sub continuous_const⟩
  set R := K1 - Gmax
  have hRpos : dW < R := by simp only [R]; linarith
  have hp0 : ‖pW ⟨0, le_rfl, hH'⟩‖ < R := by
    refine lt_of_le_of_lt ?_ (hdW0.trans_lt hRpos)
    apply (pi_norm_le_iff_of_nonneg hεW).mpr
    intro jk
    change |mindRelation (xE (sh _)) jk.1 jk.2 - G jk.1 jk.2| ≤ εW
    rw [hsh0]; exact hW0 jk.1 jk.2
  have hcapAt (t : HorizonTime H') (hpt : ∀ u, u ≤ t → ‖pW u‖ ≤ R) :
      ∀ u ∈ Ioc (c : ℝ) (c + t), ∀ j k, |mindRelation (xE.IccExtend H.coe_nonneg u) j k| ≤ K1 := by
    intro u hu j k
    have huI : u - c ∈ Icc (0 : ℝ) H' :=
      ⟨by linarith [hu.1], by linarith [hu.2, t.property.2]⟩
    have hz : xE.IccExtend H.coe_nonneg u = xE (sh ⟨u - c, huI⟩) := hzE u huI
    have hle := hpt ⟨u - c, huI⟩ (by change u - c ≤ (t : ℝ); linarith [hu.2])
    have hc := (norm_le_pi_norm (pW ⟨u - c, huI⟩) (j, k)).trans hle
    change |mindRelation (xE (sh ⟨u - c, huI⟩)) j k - G j k| ≤ R at hc
    rw [hz]
    calc |mindRelation (xE (sh ⟨u - c, huI⟩)) j k| ≤
          |mindRelation (xE (sh ⟨u - c, huI⟩)) j k - G j k| + |G j k| := by
          have := abs_add_le (mindRelation (xE (sh ⟨u - c, huI⟩)) j k - G j k) (G j k)
          simpa using this
      _ ≤ R + Gmax := add_le_add hc (hGmax j k)
      _ = K1 := by simp only [R]; ring
  have hinside : ∀ t, ‖pW t‖ < R := by
    by_contra hcon
    push Not at hcon
    obtain ⟨t, ht⟩ := hcon
    obtain ⟨T₁, -, hT₁, hpre⟩ := continuousPath_first_exit hH' pW hp0 ⟨t, ht⟩
    have hb : ‖pW T₁‖ ≤ dW := by
      apply (pi_norm_le_iff_of_nonneg (hεW.trans hdW0)).mpr
      intro jk
      exact hdevW T₁ (hcapAt T₁ hpre) jk.1 jk.2
    linarith
  have hWdev (t : HorizonTime H') (j k : Fin N) : |mindRelation (xE (sh t)) j k - G j k| ≤ dW :=
    hdevW t (hcapAt t (fun u _ ↦ (hinside u).le)) j k
  -- the target estimate and the decay envelope
  set L' := (∑ j, ∑ k, |G j k|) / σ with hL'def
  set c' := N * N * X * dW / σ with hc'def
  have hsumG : (∑ j, ∑ k, |G j k|) ≤ N * Ginf := by
    calc (∑ j, ∑ k, |G j k|) ≤ ∑ _ : Fin N, Ginf := Finset.sum_le_sum fun j _ ↦ hGinf j
      _ = N * Ginf := by simp
  have hL'0 : 0 ≤ L' := div_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hσ.le
  have hL'L : L' ≤ L := by
    rw [hL'def, hLdef]
    apply div_le_div_of_nonneg_right _ hσ.le
    nlinarith
  have hL1 : L < 1 := by rw [hLdef]; exact hL
  have hL'1 : L' < 1 := hL'L.trans_lt hL1
  have hc'0 : 0 ≤ c' := by
    have : 0 ≤ dW := hεW.trans hdW0
    positivity
  have hxs0 (i : Fin N) : 0 ≤ xs i ∧ xs i < 1 - g := by
    rw [hxs i]; exact normalizedTarget_bounds σ g _ i hσ hg0 hg1 (fun _ ↦ le_max_right _ _)
  have h1gX : 1 - g ≤ X := by
    have := le_max_right Xin (1 - g); linarith
  let M : C(HorizonTime H', ℝ) :=
    ⟨fun t ↦ ‖fun k ↦ mindActivity (xE (sh t)) k - xs k‖, by
      apply Continuous.norm; apply continuous_pi; intro k
      exact ((continuous_apply _).comp (xE.continuous.comp sh.continuous)).sub continuous_const⟩
  have hMt (t : HorizonTime H') : M.IccExtend hH' (t : ℝ) = M t := by
    rw [ContinuousMap.coe_IccExtend]; exact Set.IccExtend_val hH' M t
  let B : ℝ → ℝ := fun u ↦ L' * M.IccExtend hH' u + c'
  have hBc : Continuous B :=
    (continuous_const.mul (M.IccExtend hH').continuous).add continuous_const
  have hM0 : ∀ t, 0 ≤ M t := fun t ↦ norm_nonneg (fun k ↦ mindActivity (xE (sh t)) k - xs k)
  have hB0 : ∀ u, 0 ≤ B u := fun u ↦ by
    have : 0 ≤ M.IccExtend hH' u := by
      rw [ContinuousMap.coe_IccExtend]; exact hM0 _
    positivity
  have hcoordB (i : Fin N) (t : HorizonTime H') : |xa i t - xs i| ≤
      Real.exp (-ν * t) * X + ν * (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * B u) + 2 * bx := by
    have hr := scalar_read_bound hH' νn hν (xa i) (wa i) (tQ i) (xs i) bx (hxs0 i).1 hbx B hBc hB0
      (hdyn i) (by
        intro s
        refine ⟨(htQb i s).1, ?_⟩
        have hsI : (s : ℝ) ∈ Icc (0 : ℝ) H' := s.property
        have hq := hom_query_target hd uQ G xs hxs hX (xE (sh s)) (hact s) (hWdev s) i
        change |normalizedTarget σ g (assembledInputs D.data uQ 0
          (xE.IccExtend H.coe_nonneg (c + s))) i - xs i| ≤ L' * M.IccExtend hH' s + c'
        rw [hExt s hsI, hMt s]
        exact hq) (hwa i) t
    have h0 : |xa i ⟨0, le_rfl, hH'⟩ - xs i| ≤ X := by
      rw [hxa0, abs_le]
      have := hact ⟨0, le_rfl, hH'⟩ i
      rw [hsh0] at this
      constructor <;> linarith [(hxs0 i).1, (hxs0 i).2, this.1, this.2]
    have := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (-ν * t)).le
    change |xa i t - xs i| ≤ Real.exp (-ν * t) * |xa i ⟨0, le_rfl, hH'⟩ - xs i| +
      ν * (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * B u) + 2 * bx at hr
    linarith
  have hineq : ∀ t : HorizonTime H', M t ≤ Real.exp (-ν * t) * X +
      ν * (∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * (L' * M.IccExtend hH' u + c')) +
        2 * bx := by
    intro t
    have hI0 : 0 ≤ ∫ u in (0 : ℝ)..t, Real.exp (-ν * (t - u)) * B u :=
      intervalIntegral.integral_nonneg t.property.1 fun u _ ↦ mul_nonneg (Real.exp_pos _).le (hB0 u)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    exact hcoordB k t
  have hstart : M ⟨0, le_rfl, hH'⟩ ≤ X := by
    apply (pi_norm_le_iff_of_nonneg hX).mpr
    intro k
    have := hact ⟨0, le_rfl, hH'⟩ k
    change |mindActivity (xE (sh _)) k - xs k| ≤ X
    rw [abs_le]
    constructor <;> linarith [(hxs0 k).1, (hxs0 k).2, this.1, this.2]
  have henv := A804CoPresentRepair.decay_envelope hH' hν hL'0 hL'1 hc'0
    (by positivity : (0 : ℝ) ≤ 2 * bx)
    M hstart hineq
  refine ⟨?_, fun i ↦ ?_⟩
  · intro s hs j
    have hsI : (s : ℝ) - c ∈ Icc (0 : ℝ) H' :=
      ⟨by linarith [show (c : ℝ) ≤ s from hs], by linarith [s.property.2]⟩
    have := hcapA j ⟨(s : ℝ) - c, hsI⟩
    have hss : sh ⟨(s : ℝ) - c, hsI⟩ = s := Subtype.ext (by simp [sh])
    change xE (sh _) (.inr (.inl j)) ≤ X at this
    rw [hss] at this
    exact this
  · let tH : HorizonTime H' := ⟨H', hH', le_rfl⟩
    have hshH : sh tH = ⟨H, H.coe_nonneg, le_rfl⟩ := Subtype.ext (by simp [sh, tH, H'])
    have hMH := henv tH
    have hcoord : |mindActivity (xE ⟨H, H.coe_nonneg, le_rfl⟩) i - xs i| ≤ M tH := by
      rw [← hshH]
      exact norm_le_pi_norm (fun k ↦ mindActivity (xE (sh tH)) k - xs k) i
    refine hcoord.trans (hMH.trans ?_)
    have htH : ((tH : HorizonTime H') : ℝ) = H' := rfl
    rw [htH]
    have h1 : (1 - L) * H' ≤ (1 - L') * H' := mul_le_mul_of_nonneg_right (by linarith) hH'
    have hexp : Real.exp (-ν * (1 - L') * H') ≤ Real.exp (-ν * (1 - L) * H') := by
      apply Real.exp_le_exp.mpr
      rw [show -ν * (1 - L') * H' = -(ν * ((1 - L') * H')) by ring,
        show -ν * (1 - L) * H' = -(ν * ((1 - L) * H')) by ring]
      exact neg_le_neg (mul_le_mul_of_nonneg_left h1 hν.le)
    have hdW' : 0 ≤ dW := hεW.trans hdW0
    have hNXd : 0 ≤ (N : ℝ) * X * dW := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hX) hdW'
    have hN2 : (N : ℝ) * N * X * dW ≤ ((N : ℝ) + 1) * N * X * dW := by
      calc (N : ℝ) * N * X * dW = ((N : ℝ) * X * dW) * N := by ring
        _ ≤ ((N : ℝ) * X * dW) * (N + 1) := mul_le_mul_of_nonneg_left (by linarith) hNXd
        _ = _ := by ring
    have hc'le : c' ≤ ((N : ℝ) + 1) * N * X * dW / σ := div_le_div_of_nonneg_right hN2 hσ.le
    have hnum : c' + 2 * bx ≤ ((N : ℝ) + 1) * N * X * dW / σ + 4 * bx := by linarith
    have hfrac : (c' + 2 * bx) / (1 - L') ≤ (((N : ℝ) + 1) * N * X * dW / σ + 4 * bx) / (1 - L) :=
      div_le_div₀ (by positivity) hnum (by linarith) (by linarith)
    have hX' := mul_le_mul_of_nonneg_right hexp hX
    rw [hEQdef]
    linarith

end
end MindFormal.A798CoPresentRecruit
