import MindFormal.Tools.A695LearningValue.NominalCorridor
import MindFormal.Tools.A695LearningValue.Projection
import MindFormal.Run.A695LearningValue.SelectedRows
import MindFormal.Run.CountableContinuationRepair.Event
import MindFormal.Run.A678NativeEncounter.Group

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695LearningValue
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableContinuationRepair CountableScopeRepair
open scoped NNReal ENNReal BigOperators Topology
attribute [local instance] Classical.propDecidable

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Countable J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

/-- RC8.13's coefficient-to-native-event adapter. The nominal subsystem
may jump at declared entries; its full integral residual pays for those
jumps. The stopping time uses a continuous reflected integral proxy.
Only selected original rows are charged; both writers, the complete pool,
the native input and all values remain in the supplied complete experiment. -/
theorem nominal_event {K : Type*} [Fintype K] (floor : A674GeneralNoise.FloorOnly E)
    (a : A) (idx : K → Coord (N := N) (n := n) (V := V) (Λ := Λ) a)
    (H : ℝ≥0) (y : HorizonTime H → K → ℝ) (g : ℝ → K → ℝ)
    (hg : IntervalIntegrable g volume 0 H) (b G : K → ℝ) (hb : ∀ k, 0 < b k)
    {d0 L Jres R ε : ℝ} (hd0 : 0 ≤ d0) (hL : 0 ≤ L) (hJ : 0 ≤ Jres)
    (enclosure : Set Ω) (hm : MeasurableSet enclosure) (he : 1 - ε ≤ μ.real enclosure)
    (hy : ∀ t k, mindFloor (idx k) = true → 0 ≤ y t k)
    (hres : ∀ t, ‖forcingInput H.coe_nonneg g hg (y ⟨0, le_rfl, H.coe_nonneg⟩) 0 t - y t‖ ≤ Jres)
    (hstart : ∀ ω ∈ enclosure,
      ‖(fun k ↦ E.observed.path a 0 ω (idx k)) - y ⟨0, le_rfl, H.coe_nonneg⟩‖ ≤ d0)
    (hlocal : ∀ ω ∈ enclosure, ∀ t : HorizonTime H,
      ‖(fun k ↦ E.observed.path a (horizonNNReal t) ω (idx k)) - y t‖ ≤ R →
      ‖(fun k ↦ nativeWriter E a ω t (idx k)) - g t‖ ≤
        L * ‖(fun k ↦ E.observed.path a (horizonNNReal t) ω (idx k)) - y t‖)
    (hrow : ∀ ω ∈ enclosure, ∀ t : HorizonTime H,
      ‖(fun k ↦ E.observed.path a (horizonNNReal t) ω (idx k)) - y t‖ ≤ R → ∀ k,
      (∑' j, ‖(E.observed.member a).amplitude
        (E.observed.path a (horizonNNReal t) ω, E.observed.input (horizonNNReal t) ω a,
          E.observed.rawMode (horizonNNReal t) ω a) (idx k) j‖ₑ ^ 2)
        ≤ ENNReal.ofReal (G k ^ 2))
    (hclose : 2 * (d0 + ‖b‖ + Jres) * Real.exp (2 * L * H) < R) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ enclosure ∧
      1 - min 1 (ε + ∑ k, rowPrice (b k) (G k ^ 2 * (H : ℝ))) ≤ μ.real good ∧
      ∀ ω ∈ good, ∀ t : HorizonTime H,
        ‖(fun k ↦ E.observed.path a (horizonNNReal t) ω (idx k)) - y t‖ ≤
          2 * (d0 + ‖b‖ + Jres) * Real.exp (2 * L * H) := by
  let y0 := y ⟨0, le_rfl, H.coe_nonneg⟩
  let z := reflectedForcing H.coe_nonneg (mindFloor ∘ idx) g hg y0
    (0 : C(HorizonTime H, K → ℝ))
  have hz0 : z ⟨0, le_rfl, H.coe_nonneg⟩ = y0 := by
    have hfree : forcingInput H.coe_nonneg g hg y0 0 ⟨0, le_rfl, H.coe_nonneg⟩ = y0 := by
      change y0 + (∫ s in (0 : ℝ)..0, g s) + 0 = y0
      simp
    exact (productReflection_initial H.coe_nonneg (mindFloor ∘ idx) _
      (fun k hk ↦ by rw [hfree]; exact hy _ k hk)).trans hfree
  have hz (t : HorizonTime H) : ‖z t - y t‖ ≤ 2 * Jres :=
    nominal_reflection_error (mindFloor ∘ idx) _ y hJ hy hres t
  let X : ℝ≥0 → Ω → K → ℝ := fun t ω ↦
    (fun k ↦ E.observed.path a t ω (idx k)) - z.IccExtend H.coe_nonneg t
  have had : StronglyAdapted ℱ X := fun t ↦
    ((continuous_pi fun k ↦ continuous_apply (idx k)).comp_stronglyMeasurable
      (E.observed.adapted a t)).sub stronglyMeasurable_const
  have hc (ω : Ω) : Continuous fun t ↦ X t ω :=
    ((continuous_pi fun k ↦ continuous_apply (idx k)).comp (E.observed.continuous a ω)).sub
      ((z.IccExtend H.coe_nonneg).continuous.comp NNReal.continuous_coe)
  have hxe (ω : Ω) (t : HorizonTime H) : X (horizonNNReal t) ω =
      (fun k ↦ E.observed.path a (horizonNNReal t) ω (idx k)) - z t := by
    dsimp only [X]
    have hh : z.IccExtend H.coe_nonneg t = z t := Set.IccExtend_val H.coe_nonneg z t
    exact congrArg (fun v ↦ (fun k ↦ E.observed.path a (horizonNNReal t) ω (idx k)) - v) hh
  have hex : 1 ≤ Real.exp (2 * L * H) := Real.one_le_exp (by positivity)
  have hδ : 2 * (d0 + ‖b‖ + Jres) ≤
      2 * (d0 + ‖b‖ + Jres) * Real.exp (2 * L * H) :=
    le_mul_of_one_le_right (by positivity) hex
  have hr : 0 ≤ R - 2 * Jres := by linarith [norm_nonneg b]
  let r : ℝ≥0 := ⟨R - 2 * Jres, hr⟩
  let τ := exitTime X r
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_exitTime had hc r
  obtain ⟨good, hgm, hge, hmass, hgood⟩ := selected_battery E a idx H τ hτ b G hb
    enclosure hm he (by
      intro ω hω t ht hstop k
      let s : HorizonTime H := ⟨t, t.coe_nonneg, by exact_mod_cast ht.2⟩
      have hnorm := norm_le_of_le_exitTime (hc ω) ht.1 hstop
      have hnear : ‖(fun k ↦ E.observed.path a t ω (idx k)) - y s‖ ≤ R := by
        have hh := norm_sub_le_norm_sub_add_norm_sub
          (fun k ↦ E.observed.path a t ω (idx k)) (z s) (y s)
        have hsx : X t ω = (fun k ↦ E.observed.path a t ω (idx k)) - z s := hxe ω s
        rw [hsx] at hnorm
        change ‖(fun k ↦ E.observed.path a t ω (idx k)) - z s‖ ≤ R - 2 * Jres at hnorm
        linarith [hz s]
      exact hrow ω hω s hnear k) (A678NativeEncounter.floor_representation E floor a H)
  refine ⟨good, hgm, hge, hmass, ?_⟩
  intro ω hω
  obtain ⟨⟨hf, w, p, hw, hx, _⟩, hnoise⟩ := hgood ω hω
  let x := selectPath idx (onHorizon (H := H) (nativePath E a ω))
  let f : ℝ → K → ℝ := fun t k ↦ nativeWriter E a ω t (idx k)
  have hf' : IntervalIntegrable f volume 0 H := select_integrable idx _ hf
  have heq : reflectedForcing H.coe_nonneg (mindFloor ∘ idx) f hf'
      (fun k ↦ E.observed.path a 0 ω (idx k)) (selectPath idx w) = x :=
    select_forcing H.coe_nonneg idx mindFloor _ hf _ w _ p hx
  have hinit := hstart ω (hge hω)
  have hzero : ‖X 0 ω‖ < r := by
    have hh := hxe ω ⟨0, le_rfl, H.coe_nonneg⟩
    rw [hz0] at hh
    change X 0 ω = _ at hh
    rw [hh]
    change ‖(fun k ↦ E.observed.path a 0 ω (idx k)) - y0‖ < R - 2 * Jres
    linarith [norm_nonneg b]
  have hprefix (T : HorizonTime H) (hT : (horizonNNReal T : WithTop ℝ≥0) ≤ τ ω) :
      ‖x T - y T‖ ≤ 2 * (d0 + ‖b‖ + Jres) * Real.exp (2 * L * H) ∧
      ‖x T - z T‖ + 2 * Jres ≤ 2 * (d0 + ‖b‖ + Jres) * Real.exp (2 * L * H) := by
    have hinside (s : HorizonTime H) (hs : s ≤ T) :
        ‖(fun k ↦ E.observed.path a (horizonNNReal s) ω (idx k)) - y s‖ ≤ R := by
      have ht : (horizonNNReal s : WithTop ℝ≥0) ≤ τ ω :=
        (WithTop.coe_le_coe.mpr (by exact_mod_cast hs)).trans hT
      have hh : ‖X (horizonNNReal s) ω‖ ≤ r := by
        by_cases hh : horizonNNReal s = 0
        · rw [hh]; exact hzero.le
        · exact norm_le_of_le_exitTime (hc ω) (pos_iff_ne_zero.mpr hh) ht
      rw [hxe] at hh
      have hp := norm_sub_le_norm_sub_add_norm_sub
        (fun k ↦ E.observed.path a (horizonNNReal s) ω (idx k)) (z s) (y s)
      change ‖(fun k ↦ E.observed.path a (horizonNNReal s) ω (idx k)) - z s‖ ≤ R - 2 * Jres at hh
      linarith [hz s]
    have hn (s : HorizonTime H) (hs : s ≤ T) : ‖selectPath idx w s‖ ≤ ‖b‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg b)).mpr
      intro k
      have ht : (horizonNNReal s : WithTop ℝ≥0) ≤ τ ω :=
        (WithTop.coe_le_coe.mpr (by exact_mod_cast hs)).trans hT
      have hh := hnoise k (horizonNNReal s) s.property.2
      rw [stopTime_of_le ht] at hh
      change ‖w s (idx k)‖ ≤ ‖b‖
      rw [hw, Real.norm_eq_abs]
      exact hh.le.trans ((le_abs_self _).trans (norm_le_pi_norm b k))
    have hbnd := nominal_corridor_prefix H.coe_nonneg (mindFloor ∘ idx) f g hf' hg
      (fun k ↦ E.observed.path a 0 ω (idx k)) y0 (selectPath idx w) x heq y
      hd0 (norm_nonneg b) hL hJ hinit hy hres T hn
      (fun s hs ↦ hlocal ω (hge hω) s (hinside s hs)) T le_rfl
    have ht : 2 * (d0 + ‖b‖ + Jres) * Real.exp (2 * L * (T : ℝ)) ≤
        2 * (d0 + ‖b‖ + Jres) * Real.exp (2 * L * H) := by
      gcongr
      exact T.property.2
    exact ⟨hbnd.1.trans ht, hbnd.2.trans ht⟩
  have hnoexit : (H : WithTop ℝ≥0) < τ ω := by
    apply lt_of_not_ge
    intro hbad
    cases heτ : τ ω with
    | top => exact (WithTop.coe_lt_top H).not_ge (heτ ▸ hbad)
    | coe u =>
      have hu : u ≤ H := WithTop.coe_le_coe.mp (by simpa only [heτ] using hbad)
      obtain ⟨s, hsu, hsR⟩ := (exitTime_le_iff (hc ω) u).mp
        (show τ ω ≤ (u : WithTop ℝ≥0) by rw [heτ])
      have hus : u ≤ s := by
        have hh := (exitTime_le_iff (hc ω) s).mpr ⟨s, le_rfl, hsR⟩
        change τ ω ≤ (s : WithTop ℝ≥0) at hh
        exact WithTop.coe_le_coe.mp (by simpa only [heτ] using hh)
      have hsu' : s = u := le_antisymm hsu hus
      subst s
      let T : HorizonTime H := ⟨u, u.coe_nonneg, by exact_mod_cast hu⟩
      have ht : horizonNNReal T = u := rfl
      have hh := (hprefix T (by rw [ht, heτ])).2
      have hXT := hxe ω T
      rw [ht] at hXT
      rw [hXT] at hsR
      change R - 2 * Jres ≤ ‖x T - z T‖ at hsR
      linarith
  intro t
  have ht : horizonNNReal t ≤ H := by exact_mod_cast t.property.2
  exact (hprefix t ((WithTop.coe_le_coe.mpr ht).trans hnoexit.le)).1

end
end MindFormal.A695LearningValue
