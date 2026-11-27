import MindFormal.Run.RestartedActivity

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A695LearningValue.TargetGate
noncomputable section
open Set
open scoped NNReal
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The full transformed native input and the complete pool decide
whether the deterministic activity target vanishes. -/
theorem zero_target_iff (G : PhysicalGlobalData N n T Λ) (i : Fin N) (t : ℝ) :
    G.target i t=0 ↔
      assembledInputs G.data (G.input t) (G.pulse t) (G.state t) i ≤
        G.data.activity.g * pool G.data.activity.σ
          (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) := by
  have hp : 0 < pool G.data.activity.σ
      (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) :=
    pool_pos _ _ G.data.activity.σ_pos (fun _ ↦ G.data.transform.nonneg _)
  unfold PhysicalGlobalData.target normalizedTarget
  rw [max_eq_right_iff,sub_nonpos,div_le_iff₀ hp]

def excursion (G : PhysicalGlobalData N n T Λ) (i : Fin N) (a b : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ |G.driver t.toNNReal (.inr (.inl i))-
    G.driver a.toNNReal (.inr (.inl i))|) '' Icc a b)

theorem excursion_bounds (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a b : ℝ} (hab : a ≤ b) :
    0 ≤ excursion G i a b ∧ ∀ t ∈ Icc a b,
      |G.driver t.toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i))| ≤
        excursion G i a b := by
  let f := fun t : ℝ ↦ |G.driver t.toNNReal (.inr (.inl i))-
    G.driver a.toNNReal (.inr (.inl i))|
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hb : BddAbove (f '' Icc a b) := (isCompact_Icc.image hc).bddAbove
  have hu : ∀ t ∈ Icc a b, f t ≤ excursion G i a b :=
    fun t ht ↦ le_csSup hb (mem_image_of_mem f ht)
  refine ⟨?_,hu⟩
  have hh := hu a ⟨le_rfl,hab⟩
  simpa [f] using hh

/-- D1 on the original reflected activity row, with the actual supremum
of the original innovation increments over the entire declared interval.
There is no deletion of the floor push or of the noise fluctuation. -/
theorem original_gate_bound (G : PhysicalGlobalData N n T Λ) (i : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hgate : ∀ t ∈ Icc a b,
      assembledInputs G.data (G.input t) (G.pulse t) (G.state t) i ≤
        G.data.activity.g * pool G.data.activity.σ
          (assembledInputs G.data (G.input t) (G.pulse t) (G.state t))) :
    ∀ t ∈ Icc a b, 0 ≤ mindActivity (G.state t) i ∧
      mindActivity (G.state t) i ≤
        Real.exp (-G.data.activity.ν*(t-a))*mindActivity (G.state a) i+
          2*excursion G i a b := by
  obtain ⟨hb,he⟩ := excursion_bounds G i hab
  intro t ht
  refine ⟨(G.realPath t).property.1 i,?_⟩
  have hh := (G.activity_from_bounds i ha ht.1
    (lo := 0) (hi := 0) (b := excursion G i a b) le_rfl le_rfl le_rfl hb
    (by
      intro s hs
      have hz := (zero_target_iff G i s).mpr (hgate s ⟨hs.1.le,hs.2.trans ht.2⟩)
      simp only [hz,le_refl,and_self])
    (fun s hs ↦ he s ⟨hs.1,hs.2.trans ht.2⟩)).2
  simpa only [referenceActivity,sub_zero,zero_add,mul_comm] using hh

end
end MindFormal.A695LearningValue.TargetGate
