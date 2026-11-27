import MindFormal.Example.ChoicePreparations.AwarenessEternal
import MindFormal.Example.ChoicePreparations.AwarenessLaw

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ChoicePreparations.Awareness
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every deterministic unit-time source increment has N(0,1) law. -/
theorem unit_increment_law (G : EquationGround Ω Coord) (j : Coord) (k : ℕ) :
    HasLaw (fun z ↦ G.brownian j (k+1) z - G.brownian j k z) (gaussianReal 0 1) G.μ := by
  have h := (G.isBrownian j).hasLaw_sub (k+1) k
  have hd : nndist (((k:ℝ≥0)+1):ℝ) ((k:ℝ≥0):ℝ) = 1 := by
    apply NNReal.coe_injective
    change dist ((k:ℝ)+1) (k:ℝ) = 1
    simp
  change HasLaw (fun z ↦ G.brownian j (k+1) z - G.brownian j k z)
    (gaussianReal 0 (nndist (((k:ℝ≥0)+1):ℝ) ((k:ℝ≥0):ℝ))) G.μ at h
  rw [hd] at h
  exact h

/-- Independent unit blocks give the exact geometric probability of
never exceeding a fixed increment bound in the first n blocks. -/
theorem increment_geometric (G : EquationGround Ω Coord) (j : Coord) (a : ℝ) (n : ℕ) :
    G.μ.real (⋂ k ∈ Finset.range n,
      {z | G.brownian j (k+1) z - G.brownian j k z ≤ a}) =
      ((gaussianReal 0 1).real (Iic a))^n := by
  have hi := (G.isBrownian j).hasIndepIncrements.nat
    (show Monotone (fun k : ℕ ↦ (k:ℝ≥0)) from fun _ _ h ↦ Nat.cast_le.mpr h)
  have he := hi.meas_biInter (S := Finset.range n)
    (s := fun k ↦ {z | G.brownian j ((k+1:ℕ):ℝ≥0) z - G.brownian j k z ≤ a})
    (fun k _ ↦ measurableSet_Iic.preimage
      (comap_measurable (fun z ↦ G.brownian j ((k+1:ℕ):ℝ≥0) z - G.brownian j k z)))
  simp only [Nat.cast_add, Nat.cast_one] at he
  rw [Measure.real, he, ENNReal.toReal_prod]
  have hm (k : ℕ) : (G.μ {z | G.brownian j (k+1) z - G.brownian j k z ≤ a}).toReal =
      (gaussianReal 0 1).real (Iic a) :=
    (unit_increment_law G j k).measureReal_eq measurableSet_Iic
  simp only [hm, Finset.prod_const, Finset.card_range]

/-- A unit Gaussian has positive mass above every finite bound. -/
theorem gaussian_lower_lt_one (a : ℝ) : (gaussianReal 0 1).real (Iic a) < 1 := by
  have hp : 0 < (gaussianReal 0 1).real (Ioi a) := by
    apply ENNReal.toReal_pos ?_ (by finiteness)
    intro hz
    have hv := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0) hz
    simp at hv
  have he := measureReal_compl (μ := gaussianReal 0 1) (s := Iic a) measurableSet_Iic
  rw [compl_Iic, probReal_univ] at he
  linarith

/-- With probability one some deterministic unit block has an increment
larger than any fixed bound. The geometric proof uses the original sources. -/
theorem eventually_large_increment (G : EquationGround Ω Coord) (j : Coord) (a : ℝ) :
    ∀ᵐ z ∂G.μ, ∃ k : ℕ, a < G.brownian j (k+1) z - G.brownian j k z := by
  let := G.probability
  let A := {z | ∀ k : ℕ, G.brownian j (k+1) z - G.brownian j k z ≤ a}
  have hb (n : ℕ) : G.μ.real A ≤ ((gaussianReal 0 1).real (Iic a))^n := by
    rw [← increment_geometric G j a n]
    exact measureReal_mono
      (fun z hz ↦ mem_iInter.mpr fun k ↦ mem_iInter.mpr fun _ ↦ hz k)
      (by finiteness)
  have hzero : G.μ.real A = 0 := le_antisymm
    (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg
      (gaussian_lower_lt_one a)) (Eventually.of_forall hb)) measureReal_nonneg
  have hn : G.μ A = 0 := (measureReal_eq_zero_iff).mp hzero
  rw [ae_iff]
  simpa only [not_exists, not_lt] using hn

set_option maxHeartbeats 1000000 in
-- Coefficient and driver identities are reduced to the single all-time source member.
/-- Positive uncapped activity noise eventually reaches awareness for
each content. Under perpetual subthreshold activity its drift is at least
-1; a source increment above 2/ε then forces a contradiction in one unit block. -/
theorem eventual_awareness (ε : ℝ) (hε : 0 < ε) (G : EquationGround Ω Coord)
    (hG : CompletedEquationGround G) :
    ∀ᵐ z ∂G.μ, ∀ i : Fin 2, ∃ t : ℝ, 0 ≤ t ∧
      1 ≤ ((eternal ε hε G hG).data.toPhysicalBrownianData.globalData z).x t i := by
  let E := eternal ε hε G hG
  filter_upwards [physicalBrownian_good_ae E.data.toPhysicalBrownianData,
    ae_all_iff.mpr (fun i : Fin 2 ↦ eventually_large_increment G (.inr (.inl i)) (2/ε))]
    with z hg hinc i
  let R := E.data.toPhysicalBrownianData.globalData z
  by_contra hn
  have hx (t : ℝ) (ht : 0 ≤ t) : R.x t i < 1 := by
    by_contra h
    exact hn ⟨t,ht,not_lt.mp h⟩
  obtain ⟨k,hk⟩ := hinc i
  have h0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have h01 : (k:ℝ) ≤ k+1 := by linarith
  have hν : R.data.activity.ν = 1 := by change (data.ν:ℝ)=1; norm_num [data]
  have he := R.activity_increment i h0 h01
  rw [hν] at he
  have hdr (t : ℝ) :
      R.driver t.toNNReal (.inr (.inl i)) = ε * G.brownian (.inr (.inl i)) t.toNNReal z := by
    rw [admitted_driver_eq E hg]
    simp [E, eternal, constant, loadedSum, loading]
  rw [hdr, hdr] at he
  have hpush : 0 ≤ R.realPush (k+1) i - R.realPush k i :=
    sub_nonneg.mpr ((physicalGlobal_reflection_field R i).2.2.1 h0
      (show (k:ℝ)+1 ∈ Ici 0 from by change 0 ≤ (k:ℝ)+1; positivity) h01)
  have hco (s : ℝ) : assembledDrift R.data (R.input s) (R.pulse s) (R.state s)
      (.inr (.inl i)) = 1 * (R.target i s - mindActivity (R.state s) i) := by
    change R.data.activity.ν * (R.target i s - mindActivity (R.state s) i) = _
    rw [hν]
  have hi : -1 ≤ ∫ s in (k:ℝ)..k+1, 1 * (R.target i s - mindActivity (R.state s) i) := by
    have hle := intervalIntegral.integral_mono_on h01 (f := fun _ ↦ (-1:ℝ))
      intervalIntegrable_const
      (by simpa only [hco] using
        physicalGlobal_drift_coordinate_integrable R (.inr (.inl i)) h0 h01)
      (fun s hs ↦ by
        have ht := (R.target_bounds i s).1
        have ha := hx s (h0.trans hs.1)
        change -1 ≤ 1 * (R.target i s - R.x s i)
        linarith)
    simpa only [intervalIntegral.integral_const, add_sub_cancel_left,
      smul_eq_mul, one_mul] using hle
  have hstart := (physicalGlobal_coordinate_fields R).2 k h0 |>.1 i
  have hend := hx (k+1) (by positivity)
  have hbig : 2 < ε * (G.brownian (.inr (.inl i)) (k+1) z -
      G.brownian (.inr (.inl i)) k z) := (div_lt_iff₀ hε).mp hk |>.trans_eq (mul_comm _ _)
  have hkt : (k:ℝ).toNNReal = (k:ℝ≥0) := by simp
  have hkst : ((k:ℝ)+1).toNNReal = (k:ℝ≥0)+1 := by simp
  rw [hkt,hkst] at he
  change mindActivity (R.state (k+1)) i < 1 at hend
  nlinarith

end
end MindFormal.ChoicePreparations.Awareness
