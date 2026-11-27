import MindFormal.Run.CountableContinuationRepair.SharpPath

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory CountableContinuationRepair

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]
  (G : SharpPath N n T Λ)

/-- The preparation may contain arbitrary acquired relations and values,
nonzero prediction activities, and nonzero retained traces. Activity keeps
only its original zero reflection. The bounds are estimates, not caps. -/
theorem prepared_activity_trace {H b X R : ℝ}
    (activity_start : ∀ i, mindActivity (G.state 0) i ≤ X - 2 * b)
    (target_bound : 1 - G.data.activity.g ≤ X - 2 * b)
    (trace_start : ∀ i l, mindTrace (G.state 0) i l ≤ R)
    (hXR : X ≤ R)
    (noise : ∀ t ∈ Icc 0 H, ∀ i, |G.driver t.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc 0 H,
      (∀ i, mindActivity (G.state t) i ∈ Icc (0:ℝ) X) ∧
        (∀ i l, mindTrace (G.state t) i l ∈ Icc (0:ℝ) R) := by
  have hx (t : ℝ) (ht : t ∈ Icc 0 H) (i : Fin N) :
      mindActivity (G.state t) i ≤ X := by
    have hn := G.activity_near_targetConv i
      (fun s hs ↦ noise s ⟨hs.1,hs.2.trans ht.2⟩ i) t ⟨ht.1,le_rfl⟩
    have hc := G.targetConv_le i ht.1
    have hm := max_le (activity_start i) target_bound
    linarith [(abs_le.mp hn).2]
  intro t ht
  exact ⟨fun i ↦ ⟨(G.physical t).1 i,hx t ht i⟩,
    fun i l ↦ ⟨(G.physical t).2 i l,G.trace_le ht.1 hXR trace_start
      (fun s hs j ↦ hx s ⟨hs.1,hs.2.trans ht.2⟩ j) i l⟩⟩

/-- D4 controls the displacement of the actual retained trace. Its
positive rate is paid over the complete finite horizon; it is not frozen
or restarted at a training boundary. -/
theorem prepared_trace_displacement {H R rate : ℝ}
    (hrate : 0 ≤ rate)
    (rates : ∀ l, G.data.rate l ≤ rate)
    (activity : ∀ t ∈ Icc 0 H, ∀ i, mindActivity (G.state t) i ∈ Icc (0 : ℝ) R)
    (trace : ∀ t ∈ Icc 0 H, ∀ i l, mindTrace (G.state t) i l ∈ Icc (0 : ℝ) R) :
    ∀ t ∈ Icc 0 H, ∀ i l,
      |mindTrace (G.state t) i l-mindTrace (G.state 0) i l| ≤ rate*R*t := by
  intro t ht i l
  have hi := G.coord_bound (.inr (.inr (.inr (i,l)))) rfl ht.1
    (K := rate*R) (by
      intro s hs
      have hxs := activity s ⟨hs.1.le,hs.2.le.trans ht.2⟩ i
      have hrs := trace s ⟨hs.1.le,hs.2.le.trans ht.2⟩ i l
      have hd : |mindActivity (G.state s) i-mindTrace (G.state s) i l| ≤ R := by
        rw [abs_le]
        constructor <;> linarith [hxs.1,hxs.2,hrs.1,hrs.2]
      change |G.data.rate l*(mindActivity (G.state s) i-mindTrace (G.state s) i l)| ≤ _
      rw [abs_mul,abs_of_nonneg (G.rate_nonneg l)]
      exact mul_le_mul (rates l) hd (abs_nonneg _) hrate)
  have hd : G.driver t.toNNReal (.inr (.inr (.inr (i,l)))) = 0 :=
    G.driver_trace t.toNNReal i l
  simpa only [hd,abs_zero,add_zero,mindTrace] using hi

end
end MindFormal.A695GamesRoles
