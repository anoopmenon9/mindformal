import MindFormal.Tools.A699Shared.DyadicGrid
import MindFormal.Tools.A699Shared.QuorumClock
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set Filter Topology MeasureTheory

def sampledActivity {H : ℝ} (ν : ℝ) (S : Finset (HorizonTime H))
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) : ℝ :=
  Real.exp (-ν * t) * (f t + sampledFloorRegulator S f t)

def liftedActivity {H : ℝ} (ν : ℝ) (f : C(HorizonTime H, ℝ))
    (t : HorizonTime H) : ℝ := Real.exp (-ν * t) * floorReflection f t

theorem liftedActivity_continuous {H : ℝ} (ν : ℝ) (f : C(HorizonTime H, ℝ)) :
    Continuous (liftedActivity ν f) := by unfold liftedActivity; fun_prop

theorem sampledActivity_le {H : ℝ} (ν : ℝ) (S : Finset (HorizonTime H))
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    sampledActivity ν S f t ≤ liftedActivity ν f t :=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl (sampledFloorRegulator_le S f t))
    (Real.exp_pos _).le

theorem sampledActivity_mono {H : ℝ} (ν : ℝ) {S U : Finset (HorizonTime H)}
    (hSU : S ⊆ U) (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    sampledActivity ν S f t ≤ sampledActivity ν U f t :=
  mul_le_mul_of_nonneg_left (add_le_add le_rfl (sampledFloorRegulator_mono hSU f t))
    (Real.exp_pos _).le

theorem sampledActivity_tendsto {H : ℝ} (ν : ℝ) (S : ℕ → Finset (HorizonTime H))
    (hm : Monotone S) (hd : Dense (⋃ n, (S n : Set (HorizonTime H))))
    (f : C(HorizonTime H, ℝ)) (t : HorizonTime H) :
    Tendsto (fun n ↦ sampledActivity ν (S n) f t) atTop (𝓝 (liftedActivity ν f t)) :=
  tendsto_const_nhds.mul (tendsto_const_nhds.add (sampledFloorRegulator_tendsto S hm hd f t))

def sampledQuorum {I : Type*} {H : ℝ} (ν : ℝ) (S : Finset (HorizonTime H))
    (f : I → C(HorizonTime H, ℝ)) (b : I → ℝ) (m : ℕ) : Prop :=
  ∃ t ∈ S, ∃ s : Finset I, s.card = m ∧ ∀ i ∈ s, b i ≤ sampledActivity ν S (f i) t

theorem sampledQuorum_mono {I : Type*} {H : ℝ} (ν : ℝ)
    {S U : Finset (HorizonTime H)} (hSU : S ⊆ U)
    (f : I → C(HorizonTime H, ℝ)) (b : I → ℝ) (m : ℕ) :
    sampledQuorum ν S f b m → sampledQuorum ν U f b m := by
  rintro ⟨t, ht, s, hsm, hs⟩
  exact ⟨t, hSU ht, s, hsm, fun i hi ↦ (hs i hi).trans (sampledActivity_mono ν hSU (f i) t)⟩

theorem sampledQuorum_implies_weak {I : Type*} {H : ℝ} (ν : ℝ)
    (S : Finset (HorizonTime H)) (f : I → C(HorizonTime H, ℝ)) (b : I → ℝ) (m : ℕ) :
    sampledQuorum ν S f b m →
      ∃ t : HorizonTime H, ∃ s : Finset I, s.card = m ∧
        ∀ i ∈ s, b i ≤ liftedActivity ν (f i) t := by
  rintro ⟨t, _, s, hsm, hs⟩
  exact ⟨t, s, hsm, fun i hi ↦ (hs i hi).trans (sampledActivity_le ν S (f i) t)⟩

/-- Every strict continuous quorum is seen by every sufficiently fine
nested grid. The same finite subset is retained while its sampled running
regulators converge; no isolated individual hit is substituted. -/
theorem strictQuorum_eventually_sampled {I : Type*} {H : ℝ} (ν : ℝ)
    (S : ℕ → Finset (HorizonTime H)) (hm : Monotone S)
    (hd : Dense (⋃ n, (S n : Set (HorizonTime H))))
    (f : I → C(HorizonTime H, ℝ)) (b : I → ℝ) (m : ℕ)
    (hh : ∃ t : HorizonTime H, ∃ s : Finset I, s.card = m ∧
      ∀ i ∈ s, b i < liftedActivity ν (f i) t) :
    ∀ᶠ n in atTop, sampledQuorum ν (S n) f b m := by
  obtain ⟨t, s, hsm, hs⟩ := hh
  have ho : IsOpen {u : HorizonTime H | ∀ i ∈ s, b i < liftedActivity ν (f i) u} := by
    have he : {u : HorizonTime H | ∀ i ∈ s, b i < liftedActivity ν (f i) u} =
        ⋂ i ∈ s, {u : HorizonTime H | b i < liftedActivity ν (f i) u} := by
      ext u
      simp only [mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isOpen_biInter_finset fun i _ ↦
      isOpen_lt continuous_const (liftedActivity_continuous ν (f i))
  obtain ⟨u, hu, hbu⟩ := hd.exists_mem_open ho ⟨t, hs⟩
  obtain ⟨N, hN⟩ := mem_iUnion.mp hu
  have hgood : ∀ᶠ n in atTop, ∀ i : {i // i ∈ s}, b i ≤ sampledActivity ν (S n) (f i) u :=
    eventually_all.mpr fun i ↦
      ((sampledActivity_tendsto ν S hm hd (f i) u).eventually
        (lt_mem_nhds (hbu i i.property))).mono fun _ h ↦ h.le
  filter_upwards [hgood, eventually_ge_atTop N] with n hn hNn
  exact ⟨u, hm hNn hN, s, hsm, fun i hi ↦ hn ⟨i, hi⟩⟩

end
end MindFormal.A699Shared
