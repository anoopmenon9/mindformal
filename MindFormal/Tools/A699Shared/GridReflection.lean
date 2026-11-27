import MindFormal.Tools.Skorokhod
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.Instances.NNReal.Lemmas
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology
open scoped NNReal

def sampledFloorRegulator {H : ℝ} (S : Finset (HorizonTime H))
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) : ℝ :=
  (S.sup (fun s ↦ Real.toNNReal (-(f (min s t)))) : ℝ≥0)

theorem sampledFloorRegulator_nonneg {H : ℝ} (S : Finset (HorizonTime H))
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) : 0 ≤ sampledFloorRegulator S f t :=
  NNReal.coe_nonneg _

theorem sampledFloorRegulator_ge {H : ℝ} (S : Finset (HorizonTime H))
    (f : C(HorizonTime H, ℝ)) (t s : HorizonTime H) (hs : s ∈ S) :
    -(f (min s t)) ≤ sampledFloorRegulator S f t := by
  have h : -(f (min s t)) ≤ (Real.toNNReal (-(f (min s t))) : ℝ) := le_max_left _ _
  exact h.trans (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun s ↦
    Real.toNNReal (-(f (min s t)))) hs))

theorem sampledFloorRegulator_le {H : ℝ} (S : Finset (HorizonTime H))
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    sampledFloorRegulator S f t ≤ floorRegulator f t := by
  have h : S.sup (fun s ↦ Real.toNNReal (-(f (min s t)))) ≤
      (⟨floorRegulator f t, (floorReflection_nonnegative f t).1⟩ : ℝ≥0) := by
    apply Finset.sup_le
    intro s _
    apply Real.toNNReal_le_iff_le_coe.mpr
    exact (le_max_left _ _).trans (floorRegulator_ge f (min s t) t (min_le_right _ _))
  exact NNReal.coe_le_coe.mpr h

theorem sampledFloorRegulator_mono {H : ℝ} {S U : Finset (HorizonTime H)} (hSU : S ⊆ U)
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    sampledFloorRegulator S f t ≤ sampledFloorRegulator U f t :=
  NNReal.coe_le_coe.mpr (Finset.sup_mono hSU)

theorem sampledFloorRegulator_continuous {H : ℝ} (S : Finset (HorizonTime H))
    (f : C(HorizonTime H, ℝ)) : Continuous (sampledFloorRegulator S f) := by
  apply NNReal.continuous_coe.comp
  apply Continuous.finset_sup_apply
  intro s _
  exact continuous_real_toNNReal.comp
    ((f.continuous.comp (continuous_const.min continuous_id)).neg)

theorem sampledFloorRegulator_tendsto {H : ℝ} (S : ℕ → Finset (HorizonTime H))
    (hm : Monotone S) (hd : Dense (⋃ n, (S n : Set (HorizonTime H))))
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    Tendsto (fun n ↦ sampledFloorRegulator (S n) f t) atTop (𝓝 (floorRegulator f t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases haz : a < 0
    · exact .of_forall fun n ↦ haz.trans_le (sampledFloorRegulator_nonneg (S n) f t)
    · obtain ⟨r, hrt, hr⟩ := floorRegulator_attained f t
      have har : a < -(f r) := by
        rw [hr] at ha
        exact (lt_max_iff.mp ha).resolve_right haz
      have hc : Continuous (fun u : HorizonTime H ↦ -(f (min u t))) := by fun_prop
      have hopen : IsOpen {u : HorizonTime H | a < -(f (min u t))} :=
        isOpen_lt continuous_const hc
      obtain ⟨u, hu, hau⟩ := hd.exists_mem_open hopen
        ⟨r, by simpa only [mem_ofPred_eq, min_eq_left hrt] using har⟩
      obtain ⟨N, hN⟩ := mem_iUnion.mp hu
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hau.trans_le (sampledFloorRegulator_ge (S n) f t u (hm hn hN))
  · intro b hb
    exact .of_forall fun n ↦ (sampledFloorRegulator_le (S n) f t).trans_lt hb

/-- Nested finite running-minimum approximations converge uniformly to
the physical continuous regulator whenever the union of sample times is
dense. Monotonicity and Dini's theorem prove uniform convergence, including
the initial and terminal endpoints. -/
theorem sampledFloorRegulator_uniform {H : ℝ} (S : ℕ → Finset (HorizonTime H))
    (hm : Monotone S) (hd : Dense (⋃ n, (S n : Set (HorizonTime H))))
    (f : C(HorizonTime H, ℝ)) :
    TendstoUniformly (fun n ↦ sampledFloorRegulator (S n) f) (floorRegulator f) atTop :=
  Monotone.tendstoUniformly_of_forall_tendsto
    (fun n ↦ sampledFloorRegulator_continuous (S n) f)
    (fun _ _ h t ↦ sampledFloorRegulator_mono (hm h) f t)
    (floorRegulator_continuous f) (sampledFloorRegulator_tendsto S hm hd f)

end
end MindFormal.A699Shared
