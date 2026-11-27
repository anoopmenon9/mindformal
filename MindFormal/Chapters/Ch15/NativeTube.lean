import MindFormal.Chapters.Ch15.FullComparison
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def coordinateRead (c : CoordinateIndex (Fin N) n T Λ) :
    CoordinateIndex (Fin N) n T Λ → ℝ := by
  classical
  exact fun d ↦ if d = c then 1 else 0

theorem coordinate_read_sum (c : CoordinateIndex (Fin N) n T Λ)
    (u : CoordinateIndex (Fin N) n T Λ → ℝ) :
    (∑ d, coordinateRead c d * u d) = u c := by
  classical
  rw [Finset.sum_eq_single c]
  · simp [coordinateRead]
  · intro d _ hd
    simp [coordinateRead, hd]
  · intro h
    exact (h (Finset.mem_univ c)).elim

def referenceRestriction (H : ℝ≥0) (y : C(ℝ≥0, MindState (Fin N) n T Λ)) :
    C(HorizonTime H, MindState (Fin N) n T Λ) :=
  ⟨fun t ↦ y ⟨t, t.property.1⟩, y.continuous.comp (by fun_prop)⟩

/-- The actual original state minus the declared comparison, stopped on the
boundary of the artificial comparison box. This is the existing exitTime. -/
def comparisonExit (E : StateExperiment Ω N n T Λ J)
    (y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ)) (clearance : ℝ≥0) :
    Ω → WithTop ℝ≥0 :=
  exitTime (fun t z ↦ ((E.supportHistory z).path t).val - y z t) clearance

theorem comparison_exit_stopping (E : StateExperiment Ω N n T Λ J)
    (y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ)) (clearance : ℝ≥0)
    (hadapt : StronglyAdapted E.ground.filtration (fun t z ↦ y z t)) :
    IsStoppingTime E.ground.filtration (comparisonExit E y clearance) := by
  apply isStoppingTime_exitTime
  · intro t
    have hm := (physicalBrownian_adapted_stopping E.own.data.toPhysicalNoiseData).1 t
    exact (measurable_subtype_coe.comp hm).stronglyMeasurable.sub (hadapt t)
  · intro z
    exact (continuous_subtype_val.comp (E.supportHistory z).path.continuous).sub
      (y z).continuous

/-- TX1.10, on every original experiment and with the exact accumulated
stopped difference-bracket bill. The reference is verified before use; its
driver consists of the declared coupled reference innovation plus its full
comparison defect. Actual inputs and focus in the mode budget are the entire
native histories, including act returns and pulse expirations. No actual
enclosure, native mark or probability of an excursion is a premise. -/
theorem complete_native_tube (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon)
    (y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ))
    (hadapt : StronglyAdapted E.ground.filtration (fun t z ↦ y z t))
    (g : Ω → ℝ → MindState (Fin N) n T Λ)
    (hg : ∀ z, IntervalIntegrable (g z) volume 0 H)
    (v defect : Ω → C(HorizonTime H, MindState (Fin N) n T Λ))
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (clearance : ℝ≥0) (b Q : CoordinateIndex (Fin N) n T Λ → ℝ)
    {L entering mode comparison epsilon : ℝ}
    (hL : 0 ≤ L) (he : 0 ≤ entering) (hm : 0 ≤ mode) (hc : 0 ≤ comparison)
    (hQ : ∀ c, 0 ≤ Q c) (hb : ∀ c, 0 ≤ b c)
    (hpos : ∀ c, Q c ≠ 0 → 0 < b c)
    (cap : Set Ω) (hcapm : MeasurableSet cap)
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ c, comparisonBracket E (coordinateRead c) (f c)
      (comparisonExit E y clearance) H z ≤ ENNReal.ofReal (Q c))
    (href : ∀ z ∈ cap, reflectedForcing H.coe_nonneg mindFloor (g z) (hg z)
      (y z 0) (v z) = referenceRestriction H (y z))
    (hrefdriver : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ c,
      v z t c = (haveI := E.ground.probability;
        itoVecCont E.ground.brownian E.horizon (f c) ⟨t, t.property.1⟩ z) + defect z t c)
    (hdefect : ∀ z ∈ cap, ∀ t, ‖defect z t‖ ≤ comparison)
    (hstart : ∀ z ∈ cap, ‖(E.supportHistory z).start.val - y z 0‖ ≤ entering)
    (hmodes : ∀ z ∈ cap, IntervalIntegrable (fun s ↦
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) volume 0 H)
    (hmode : ∀ z ∈ cap, ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ),
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) ≤ mode)
    (hlip : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → ‖x - referenceRestriction H (y z) t‖ ≤ clearance →
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput t)
        (((E.supportHistory z).toFinite H).coupledMode t) x -
        assembledDrift (E.supportHistory z).data
          (((E.supportHistory z).toFinite H).coupledInput t)
          (((E.supportHistory z).toFinite H).coupledMode t)
          (referenceRestriction H (y z) t)‖ ≤ L * ‖x - referenceRestriction H (y z) t‖)
    (hclose : transactionError H L entering ‖b‖ mode comparison < clearance) :
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ cap ∧
      1 - min 1 (epsilon + ∑ c, bracketPrice (b c) (Q c)) ≤ E.ground.μ.real good ∧
      ∀ z ∈ good, ∀ t : HorizonTime H,
        ‖(E.supportHistory z).state t - referenceRestriction H (y z) t‖ ≤
          transactionError H L entering ‖b‖ mode comparison ∧
        ‖(E.supportHistory z).state t - referenceRestriction H (y z) t‖ < clearance := by
  have := E.ground.probability
  classical
  obtain ⟨good, hgm, hgc, hgg, hmass, hnoise⟩ := comparison_innovation_event E
    coordinateRead f (comparisonExit E y clearance)
    (comparison_exit_stopping E y clearance hadapt) hH b Q hQ hb hpos cap hcapm hcap budget
  refine ⟨good, hgm, hgc, hmass, ?_⟩
  intro z hz
  let G := E.supportHistory z
  apply complete_comparison_path G H (referenceRestriction H (y z)) (g z) (hg z) (v z)
    (href z (hgc hz)) hL he (norm_nonneg b) hm hc (hstart z (hgc hz))
    ?_ (hmodes z (hgc hz)) (hmode z (hgc hz)) (hlip z (hgc hz)) hclose
  intro r hprefix s hsr
  let sn : ℝ≥0 := ⟨s, s.property.1⟩
  have hsH : sn ≤ H := s.property.2
  have hstop : (sn : WithTop ℝ≥0) ≤ comparisonExit E y clearance z := by
    apply le_of_lt
    apply lt_of_not_ge
    intro ht
    obtain ⟨u, hus, hu⟩ := (exitTime_le_iff
      ((continuous_subtype_val.comp G.path.continuous).sub (y z).continuous) sn).mp ht
    let up : HorizonTime H := ⟨u, u.coe_nonneg, (hus.trans hsH)⟩
    have hup : up ≤ s := by exact_mod_cast hus
    have hlt := hprefix up (hup.trans hsr)
    change ‖G.state up - y z u‖ < clearance at hlt
    have heq : G.state up = (G.path u).val := by
      change (G.path (up : ℝ).toNNReal).val = _
      rw [Real.toNNReal_coe]
    rw [heq] at hlt
    exact (not_lt_of_ge hu) hlt
  have hn (c) := hnoise z hz c sn hsH
  have hn' (c) : |E.ownPath sn z c -
      itoVecCont E.ground.brownian E.horizon (f c) sn z| ≤ b c := by
    simpa only [comparisonInnovation, stopTime_of_le hstop, StateExperiment.linearNoise,
      coordinate_read_sum] using hn c
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg b) hc)).mpr
  intro c
  have hw : (G.toFinite H).driver s c = E.ownPath sn z c := by
    exact E.own_driver_eq (hgg z hz) sn c
  have hd := (norm_le_pi_norm (defect z s) c).trans (hdefect z (hgc hz) s)
  have hb' : b c ≤ ‖b‖ := (le_abs_self _).trans (norm_le_pi_norm b c)
  change |(G.toFinite H).driver s c - v z s c| ≤ _
  rw [hw, hrefdriver z (hgc hz) s c]
  rw [show E.ownPath sn z c -
      (itoVecCont E.ground.brownian E.horizon (f c) sn z + defect z s c) =
      (E.ownPath sn z c - itoVecCont E.ground.brownian E.horizon (f c) sn z) -
        defect z s c by ring]
  exact (abs_sub _ _).trans (add_le_add ((hn' c).trans hb') hd)

end
end MindFormal.Transactions
