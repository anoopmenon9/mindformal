import MindFormal.Run.CoholdingCertificate.Native
import MindFormal.Chapters.Ch07.A804CoPresentRepair.Subclass

set_option linter.style.header false

/-! (C6)'s transfer for any valid rectangular box constant, on every admitted
constant-noise mind with independent positive amplitudes (unequal ones
included), and its instance at the printed L_K on the declared subclass. -/

namespace MindFormal.A798CoPresentRecruit
noncomputable section
open Set MeasureTheory CoholdingCertificate AccessibleOutcome
open scoped NNReal BigOperators

variable {H : ℝ≥0} {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- Any box constant valid on the δ-neighbourhood of a proposed physical
reference closes the complete empty-record corridor (both writers, III, D4,
reflection) at 2b exp(2LH). -/
theorem box_quiet_corridor (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ)) (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val)
    {L δ b : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hb : 0 ≤ b)
    (hlocal : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ, ‖z.val - y t‖ ≤ δ →
      ‖assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0 z.val -
        assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0 (y t)‖ ≤
          L * ‖z.val - y t‖)
    (hdriver : ∀ t, ‖D.driver t - referenceInnovation D y hy t‖ ≤ b)
    (hclose : 2 * b * Real.exp (2 * L * H) < δ) :
    ∀ t, ‖D.response (emptyClocks N) t - y t‖ ≤ 2 * b * Real.exp (2 * L * H) ∧
      ‖D.response (emptyClocks N) t - y t‖ < δ := by
  let z := emptyClocks N
  let x := D.response z
  let f := quietForcing D x
  let g := quietForcing D y
  obtain ⟨hx₀, hxphys, hf₀, hx₁⟩ := physical_response_spec D z
  have hf : IntervalIntegrable f volume 0 (H : ℝ) := by
    change IntervalIntegrable (fun t ↦ assembledDrift D.data
      (D.world.input (emptyHistory (Fin N)) t) 0
      ((D.response z).IccExtend H.coe_nonneg t)) volume 0 (H : ℝ)
    simpa only [z, emptyClocks, empty_pulse] using hf₀
  have hx : reflectedForcing H.coe_nonneg mindFloor f hf D.start.val D.driver = x := by
    change reflectedForcing H.coe_nonneg mindFloor
      (fun t ↦ assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0
        ((D.response z).IccExtend H.coe_nonneg t)) hf D.start.val D.driver = D.response z
    simpa only [z, emptyClocks, empty_pulse] using hx₁
  have hloc (s : HorizonTime H) (hxy : ‖x s - y s‖ ≤ δ) :
      ‖f s - g s‖ ≤ L * ‖x s - y s‖ + 0 := by
    dsimp only [f, g, quietForcing]
    rw [show x.IccExtend H.coe_nonneg s = x s from Set.IccExtend_val H.coe_nonneg x s,
      show y.IccExtend H.coe_nonneg s = y s from Set.IccExtend_val H.coe_nonneg y s,
      add_zero]
    exact hlocal s ⟨x s, hxphys s⟩ hxy
  have hzero : ‖x ⟨0, le_rfl, H.coe_nonneg⟩ - y ⟨0, le_rfl, H.coe_nonneg⟩‖ < δ := by
    rw [hx₀, hy₀, sub_self, norm_zero]
    exact hδ
  simpa only [zero_add, add_zero] using reflectedForcing_corridor_closed
    H.coe_nonneg mindFloor f g hf (quietForcing_integrable D y hy)
    D.start.val D.start.val D.driver (referenceInnovation D y hy)
    x y hx (reference_equation D y hy)
    (d0 := 0) (Δ := 0) le_rfl hb hL le_rfl (by simp)
    (fun _ _ s _ ↦ hdriver s) (fun _ ↦ 0) intervalIntegrable_const
    (by intro _; simp) hloc hzero (by simpa only [zero_add, add_zero] using hclose)

set_option maxHeartbeats 1000000 in
-- Both full physical flow records are unfolded only to identify their paths.
/-- The same corridor on the actual coupled history: native guards negative
near the reference derive both clocks empty. -/
theorem box_native_corridor (D : PhysicalCouplingData H N n T Λ)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ)) (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = D.start.val)
    {L δ b : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hb : 0 ≤ b)
    (hlocal : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ, ‖z.val - y t‖ ≤ δ →
      ‖assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0 z.val -
        assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0 (y t)‖ ≤
          L * ‖z.val - y t‖)
    (hdriver : ∀ t, ‖D.driver t - referenceInnovation D y hy t‖ ≤ b)
    (hclose : 2 * b * Real.exp (2 * L * H) < δ)
    (hguard : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
      ‖z.val - y t‖ < δ → ∀ c j, D.guard c z j < 0) :
    (∀ c k, ((D.flow.schedule D.coupledHistory c).search k).event = none) ∧
      ∀ t, ‖D.response D.coupledHistory t - y t‖ < δ := by
  have hquiet := box_quiet_corridor D y hy hy₀ hL hδ hb hlocal hdriver hclose
  have hq : ∀ t ∈ Icc 0 (H : ℝ), ∀ c j,
      D.flow.guard c ((D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t) j < 0 := by
    intro t ht c j
    let a : HorizonTime H := ⟨t, ht⟩
    rw [show (D.flow.path (emptyClocks N)).IccExtend H.coe_nonneg t =
      D.flow.path (emptyClocks N) a from
        Set.IccExtend_val H.coe_nonneg (D.flow.path (emptyClocks N)) a]
    exact hguard a _ (hquiet a).2 c j
  have heq := path_eq_empty D.flow D.coupledHistory (physical_coupled_history_spec D) hq
  refine ⟨no_event_from_empty D.flow D.coupledHistory (physical_coupled_history_spec D) hq, ?_⟩
  intro t
  have ht : D.response D.coupledHistory t = D.response (emptyClocks N) t :=
    congrArg Subtype.val (congrArg (fun p ↦ p t) heq)
  rw [ht]
  exact (hquiet t).2

variable {Ω : Type*} [MeasurableSpace Ω]

/-- (C6) for any valid rectangular box constant, on every admitted constant-noise
mind whose loading is diagonal with strictly positive (possibly unequal)
amplitudes: the raw tube of radius b around a finite-energy activity-only driving
path whose comparison solves the full reflected equations prices the certified
event (both native clocks empty, the complete state within δ of the comparison) by
the two-term killed-Brownian product over every original source squared times
exp(-energy), whenever 2b exp(2LH) < δ. -/
theorem box_native_price (C : ConstantSetting H Ω N n T Λ) (hH : 0 < H)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j) (hdiag : ∀ v j, C.loading v j = s j * v j)
    (h : Noisy N n T → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (h j) 0 (H : ℝ))
    (h₀ : ∀ j, h j 0 = 0)
    (hc : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (activity : Finset (Noisy N n T)) (hzero : ∀ j, j ∉ activity → h j = fun _ ↦ 0)
    (y : C(HorizonTime H, MindState (Fin N) n T Λ)) (hy : ∀ t, PhysicalMindState (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = C.start.val)
    (href : ∀ t : HorizonTime H, referenceInnovation C.deterministic y hy t =
      noisyInclusion (fun j ↦ h j t))
    {L δ b : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hb : 0 < b)
    (hlocal : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ, ‖z.val - y t‖ ≤ δ →
      ‖assembledDrift C.deterministic.data (C.input t) 0 z.val -
        assembledDrift C.deterministic.data (C.input t) 0 (y t)‖ ≤ L * ‖z.val - y t‖)
    (hclose : 2 * b * Real.exp (2 * L * H) < δ)
    (hguard : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ,
      ‖z.val - y t‖ < δ → ∀ c j, C.deterministic.guard c z j < 0) :
    let p₀ := ∏ j, BrownianAbsorption.lowerFactor
      (Real.pi ^ 2 * (s j) ^ 2 * (H : ℝ) / (8 * b ^ 2))
    let energy := ∑ j ∈ activity, ∫ t in Ioc (0 : ℝ) (H : ℝ), (deriv (h j) t) ^ 2 / (s j) ^ 2
    0 < p₀ ^ 2 * Real.exp (-energy) ∧
      p₀ ^ 2 * Real.exp (-energy) ≤ C.ground.μ.real (nativeCorridor C y δ) := by
  let := C.ground.probability
  have hp := DeterministicBrownianShift.Joint.ct1_scaled_tube_price
    (groundFiltration C.ground) hH s hs h hac h₀ hc activity hzero hb
  refine ⟨hp.1, hp.2.trans ?_⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [C.ae_fields] with ω hω hTube
  let D := (C.actual ω).toFinite H
  have hinput : ∀ t ∈ Icc 0 (H : ℝ),
      D.world.input (emptyHistory (Fin N)) t =
        C.deterministic.world.input (emptyHistory (Fin N)) t := by
    intro t ht
    rw [hω.2 t ht]
    change C.input t = C.input (max t 0)
    rw [max_eq_left ht.1]
  have hinputC : ∀ t ∈ Icc 0 (H : ℝ), D.world.input (emptyHistory (Fin N)) t = C.input t := by
    intro t ht
    rw [hω.2 t ht]
  have hreference := referenceInnovation_congr D C.deterministic y hy rfl rfl hinput
  have hdriver (t : HorizonTime H) : ‖D.driver t - referenceInnovation D y hy t‖ ≤ b := by
    rw [hreference, href]
    have ht₀ : 0 ≤ (t : ℝ) := t.property.1
    change ‖(C.actual ω).driver ⟨t, ht₀⟩ - noisyInclusion (fun j ↦ h j t)‖ ≤ b
    rw [hω.1 ⟨t, ht₀⟩]
    have hload : fullLoading (Λ := Λ) C.loading
        (fun j ↦ C.ground.brownian j ⟨t, ht₀⟩ ω) =
        noisyInclusion (fun j ↦ s j * C.ground.brownian j ⟨t, ht₀⟩ ω) := by
      change noisyInclusion _ = noisyInclusion _
      congr 1
      funext j
      exact hdiag _ j
    rw [hload, ← map_sub]
    apply (inclusion_norm_le _).trans
    apply (pi_norm_le_iff_of_nonneg hb.le).mpr
    intro j
    change |s j * C.ground.brownian j ⟨t, ht₀⟩ ω - h j t| ≤ b
    exact (hTube j ⟨t, ht₀⟩ (by exact_mod_cast t.property.2)).le
  have hlocalD : ∀ t : HorizonTime H, ∀ z : PhysicalState N n T Λ, ‖z.val - y t‖ ≤ δ →
      ‖assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0 z.val -
        assembledDrift D.data (D.world.input (emptyHistory (Fin N)) t) 0 (y t)‖ ≤
          L * ‖z.val - y t‖ := by
    intro t z hz
    rw [hinputC t t.property]
    exact hlocal t z hz
  obtain ⟨hnone, hcorridor⟩ := box_native_corridor D y hy hy₀ hL hδ hb.le hlocalD hdriver
    hclose hguard
  refine ⟨?_, ?_⟩
  · intro c k
    rw [physicalGlobal_native_event]
    exact hnone c k
  · intro t ht
    rw [physicalGlobal_state_eq (C.actual ω) H t ht]
    change ‖(D.response D.coupledHistory).IccExtend H.coe_nonneg t - y ⟨t, ht⟩‖ < δ
    erw [show (D.response D.coupledHistory).IccExtend H.coe_nonneg t =
      D.response D.coupledHistory ⟨t, ht⟩ from
        Set.IccExtend_val H.coe_nonneg (D.response D.coupledHistory) ⟨t, ht⟩]
    exact hcorridor ⟨t, ht⟩

/-- The box interior with margin δ (the printed "compact box with margins"). -/
def HomInterior {N n : ℕ} {T : Type*} (X K V δ : ℝ) (s : MindState (Fin N) n T Unit) : Prop :=
  PhysicalMindState s ∧
  (∀ i, mindActivity s i + δ ≤ X) ∧ (∀ i, mindTrace s i () + δ ≤ X) ∧
  (∀ i j, |mindRelation s i j| + δ ≤ K) ∧ ∀ i b a, |mindValue s i b a| + δ ≤ V

omit [Fintype T] in
theorem hom_box_of_near {X K V δ : ℝ} {s : MindState (Fin N) n T Unit}
    (hs : HomInterior X K V δ s) {z : MindState (Fin N) n T Unit} (hz : PhysicalMindState z)
    (hzs : ∀ c, |z c - s c| ≤ δ) : HomBox X K V z := by
  refine ⟨fun i ↦ ⟨hz.1 i, ?_⟩, fun i ↦ ⟨hz.2 i (), ?_⟩, fun i j ↦ ?_, fun i b a ↦ ?_⟩
  · have := (abs_le.mp (hzs (.inr (.inl i)))).2
    have h2 := hs.2.1 i
    simp only [mindActivity] at h2 ⊢; linarith
  · have := (abs_le.mp (hzs (.inr (.inr (.inr (i, ())))))).2
    have h2 := hs.2.2.1 i
    simp only [mindTrace] at h2 ⊢; linarith
  · have h1 := hzs (.inl (i, j))
    have h2 := hs.2.2.2.1 i j
    simp only [mindRelation] at h2 ⊢
    calc |z (.inl (i, j))| = |(z (.inl (i, j)) - s (.inl (i, j))) + s (.inl (i, j))| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ K := by linarith
  · have h1 := hzs (.inr (.inr (.inl (i, b, a))))
    have h2 := hs.2.2.2.2 i b a
    simp only [mindValue] at h2 ⊢
    calc |z (.inr (.inr (.inl (i, b, a))))| =
          |(z (.inr (.inr (.inl (i, b, a)))) - s (.inr (.inr (.inl (i, b, a))))) +
            s (.inr (.inr (.inl (i, b, a))))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ V := by linarith

/-- (C6) at the printed L_K on every member of the declared subclass, at its free
constants (σ, g, β, ν, λ, m, value rates and horizons, value axes) and with
independent strictly positive, possibly unequal, amplitudes: a comparison inside the
box with margin δ, whose activities stay below X < 2 (so the declared native reads
cannot qualify there), a raw radius with 2b exp(2 L_K H) < δ, and an input bounded
by U with primary delivery bounded by R give the certified coholding event chance
at least p0^2 exp(-energy) > 0. -/
theorem hom_native_price {Ω : Type*} [MeasurableSpace Ω]
    (C : ConstantSetting H Ω N n T Unit) (hH : 0 < H) {m : ℝ}
    (hd : HomSubclass C.deterministic.data m) (hm : 0 ≤ m)
    (hreads : ∀ c (z : PhysicalState N n T Unit) j, mindActivity z.val j < 2 →
      C.deterministic.guard c z j < 0)
    (s : Noisy N n T → ℝ) (hs : ∀ j, 0 < s j) (hdiag : ∀ v j, C.loading v j = s j * v j)
    (h : Noisy N n T → ℝ → ℝ)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (h j) 0 (H : ℝ))
    (h₀ : ∀ j, h j 0 = 0)
    (hc : ∀ j, MemLp (deriv (h j)) 2 (volume.restrict (Ioc (0 : ℝ) (H : ℝ))))
    (activity : Finset (Noisy N n T)) (hzero : ∀ j, j ∉ activity → h j = fun _ ↦ 0)
    (y : C(HorizonTime H, MindState (Fin N) n T Unit))
    {U R ηmax τmin X K V δ b : ℝ} (hX : 0 ≤ X) (hX₂ : X < 2) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hδ : 0 < δ) (hb : 0 < b)
    (hU : ∀ t ∈ Icc (0 : ℝ) H, ∀ i, |C.input t i| ≤ U)
    (hR : ∀ t ∈ Icc (0 : ℝ) H, ∀ b, |C.deterministic.data.reward (C.input t) b| ≤ R)
    (hη : ∀ b, |C.deterministic.data.η b| ≤ ηmax) (hτ : 0 < τmin)
    (hτa : ∀ a, τmin ≤ C.deterministic.data.τ a)
    (hy : ∀ t, HomInterior X K V δ (y t))
    (hy₀ : y ⟨0, le_rfl, H.coe_nonneg⟩ = C.start.val)
    (href : ∀ t : HorizonTime H, referenceInnovation C.deterministic y (fun t ↦ (hy t).1) t =
      noisyInclusion (fun j ↦ h j t))
    (hclose : 2 * b * Real.exp
      (2 * homLK C.deterministic.data m U R ηmax τmin X K V * H) < δ) :
    let p₀ := ∏ j, BrownianAbsorption.lowerFactor
      (Real.pi ^ 2 * (s j) ^ 2 * (H : ℝ) / (8 * b ^ 2))
    let energy := ∑ j ∈ activity, ∫ t in Ioc (0 : ℝ) (H : ℝ), (deriv (h j) t) ^ 2 / (s j) ^ 2
    0 < p₀ ^ 2 * Real.exp (-energy) ∧
      p₀ ^ 2 * Real.exp (-energy) ≤ C.ground.μ.real (nativeCorridor C y δ) := by
  have hβ0 := C.admission.binding_positive.le
  have hβ1 := C.admission.binding_lt_one.le
  have hrate : 0 ≤ C.deterministic.data.rate () := C.deterministic.rate_nonneg ()
  have hLK : 0 ≤ homLK C.deterministic.data m U R ηmax τmin X K V :=
    (by unfold homLr; positivity : 0 ≤ homLr C.deterministic.data).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  have hnear (t : HorizonTime H) (z : PhysicalState N n T Unit) (hz : ‖z.val - y t‖ ≤ δ) :
      HomBox X K V z.val :=
    hom_box_of_near (hy t) z.property fun c ↦ (norm_le_pi_norm (z.val - y t) c).trans hz
  apply box_native_price C hH s hs hdiag h hac h₀ hc activity hzero y (fun t ↦ (hy t).1) hy₀
    href hLK hδ hb _ hclose
  · intro t z hz c j
    apply hreads
    have hb' := hnear t z hz.le
    exact (hb'.1 j).2.trans_lt hX₂
  · intro t z hz
    exact hom_drift_difference hd hm hβ0 hβ1 hrate (C.input t) hX hK hV (hU t t.property)
      (hR t t.property) hη hτ hτa (hnear t z hz)
      (hom_box_of_near (hy t) (hy t).1 fun c ↦ by simp [hδ.le])

end
end MindFormal.A798CoPresentRecruit
