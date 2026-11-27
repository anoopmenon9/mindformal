import MindFormal.Run.GroupsWorld.NativeMemberBridge
import MindFormal.Run.NativeRecordSpace
import MindFormal.Tools.GroupsWorld.PathCode
import MindFormal.Tools.GroupsWorld.RawInput
set_option linter.style.header false
set_option maxSynthPendingDepth 5

/-! A standard Borel code of the constructed heterogeneous native outputs.
Raw receipt values are decoded pointwise. The auxiliary bits are used only
to push a conditional distribution onto the actual observation record. -/

namespace MindFormal.GroupsWorld
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open ItoFiltration

abbrev NativeWindowCode (A : Type*) (N : A → ℕ) :=
  ℕ → (a : A) → Bool → ℕ → ActionSlot (Fin (N a))

abbrev NativePathSpace (A : Type*) (N n : A → ℕ) (V Λ : A → Type*) :=
  (a : A) → C(ℝ≥0, MindState (Fin (N a)) (n a) (V a) (Λ a))

namespace PrimitiveGroup.NativeContinuation

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {J : Type*} [Countable J] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : J → ℝ≥0 → Ω → ℝ}
  {G : PrimitiveGroup μ ℱ A N n V Λ J} {hB : BrownianFiltration μ ℱ B}

def pathCode (r : NativeContinuation G hB) (ω : Ω) : NativePathSpace A N n V Λ :=
  fun a ↦ GroupsWorld.pathCode (r.path a) (r.continuous a) ω

theorem measurable_pathCode (r : NativeContinuation G hB) : Measurable r.pathCode :=
  Measurable.of_eval fun a ↦ GroupsWorld.measurable_pathCode (r.adapted a) (r.continuous a)

def windowCode (r : NativeContinuation G hB) (ω : Ω) : NativeWindowCode A N :=
  fun k a c ↦ (r.records k ω a c).val.val

theorem measurable_windowCode (r : NativeContinuation G hB) : Measurable r.windowCode := by
  apply Measurable.of_eval
  intro k
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro c
  apply Measurable.of_eval
  intro j
  have hf : Measurable fun h : GroupClockHistories A N ↦ (h a c).val.val j := by
    exact (measurable_pi_apply j).comp (measurable_subtype_coe.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply c).comp
        (measurable_pi_apply a))))
  exact hf.comp ((r.measurable_records k).mono (ℱ.le _) le_rfl)

structure InputCoding (r : NativeContinuation G hB) where
  bits : Ω → (ℕ → Bool)
  decode : ℝ≥0 × (ℕ → Bool) → GroupInput A N
  measurable_bits : Measurable bits
  measurable_decode : Measurable decode
  identifies : ∀ t ω, r.rawInput t ω = decode (t, bits ω)

theorem exists_inputCoding (r : NativeContinuation G hB) : Nonempty r.InputCoding := by
  obtain ⟨V, decode, hV, hd, he⟩ := rawInput_nat_code
    (measurable_progressive_joint r.rawInput_progressive)
  exact ⟨⟨V, decode, hV, hd, he⟩⟩

theorem InputCoding.measurable_sample {r : NativeContinuation G hB} (c : r.InputCoding)
    {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω ↦ r.rawInput (τ ω) ω) ∧
      ∀ ω, r.rawInput (τ ω) ω = c.decode (τ ω, c.bits ω) :=
  rawInput_sample (F := fun p : ℝ≥0 × Ω ↦ r.rawInput p.1 p.2)
    c.measurable_bits c.measurable_decode c.identifies hτ

end PrimitiveGroup.NativeContinuation
end
end MindFormal.GroupsWorld
