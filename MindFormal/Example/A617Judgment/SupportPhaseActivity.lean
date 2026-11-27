import MindFormal.Example.A617Judgment.SupportActivity
import MindFormal.Run.RestartedActivity
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory
open scoped NNReal
variable {d : ℕ} (P : Parameters d)

/-- The unconditional target ceiling closes the activity cap on each
phase using its own entering state and its own innovation excursion. -/
theorem phase_activity_cap (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData P.mind.drift)
    {a h C b : ℝ} (ha : 0 ≤ a) (_hh : 0 ≤ h) (hb : 0 ≤ b)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ C)
    (hn : ∀ s ∈ Icc a (a + h), ∀ i,
      |G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc 0 h,∀ i,mindActivity (G.state (a+t)) i ≤ max C (1-P.activity.g)+2*b := by
  have hA : 0 ≤ 1-G.data.activity.g := by
    rw [hdata]
    exact sub_nonneg.mpr P.activity.g_lt_one.le
  intro t ht i
  have hat : a ≤ a+t := le_add_of_nonneg_right ht.1
  have he := (G.activity_from_bounds i ha hat (le_rfl : (0 : ℝ) ≤ 0)
    hA hA hb (fun s _ ↦ ⟨(G.target_bounds i s).1,(G.target_bounds i s).2.le⟩)
    (fun s hs ↦ hn s ⟨hs.1,hs.2.trans (by linarith [ht.2])⟩ i)).2
  rw [hdata] at he
  change mindActivity (G.state (a+t)) i ≤
    referenceActivity P.activity.ν (1-P.activity.g) (mindActivity (G.state a) i) (a+t-a)+2*b at he
  have he0 := (Real.exp_pos (-P.activity.ν*(a+t-a))).le
  have he1 : Real.exp (-P.activity.ν*(a+t-a)) ≤ 1 := Real.exp_le_one_iff.mpr
    (by have hv := P.activity.ν_pos; nlinarith [ht.1])
  have h1 := le_max_left C (1-P.activity.g)
  have h2 := le_max_right C (1-P.activity.g)
  have hs := mul_le_mul_of_nonneg_right ((hstart i).trans h1) he0
  have hc := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr he1)
  unfold referenceActivity at he
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]
    (B : EquationGround Ω (Coord d)) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (W : ConstructedWorld P.mind B) (ω : Ω)
local notation "G" => StateExperiment.supportHistory (P.experimentWorld B hB H W) ω

theorem quiet_pulse_of_activity {t X : ℝ} (hatt : X < P.attention)
    (hx : ∀ s ∈ Icc 0 t, ∀ i, mindActivity ((G).state s) i ≤ X) :
    ∀ s ∈ Icc 0 t,(G).pulse s=0 := by
  intro s hs
  have he : ∀ k,(((G).native s true).search k).event=none := by
    apply native_schedule_quiet
    intro r hr _ i
    have hb := hx r ⟨hr.1,hr.2.trans hs.2⟩ i
    change min (_-0) (mindActivity ((G).state r) i-P.attention)<0
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  exact native_schedule_quiet_pulse ((G).native s true) he s

end
end MindFormal.A617Judgment.SupportLearning.Parameters
