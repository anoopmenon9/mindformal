import MindFormal.Example.PageReductions.FlatNoise
import MindFormal.Example.PageReductions.FlatQuiet
import MindFormal.Run.PhysicalPermutation
set_option linter.style.header false

/-! TR3's allowed covariance and the exact preparation symmetry. Only the
quiet preparation interval is used; no symmetry of defective native ties
outside that event is asserted. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory ContentPermutation
open scoped NNReal
variable {N : ℕ}
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Each reserved atom uses its orbit representative in every innovation.
In particular the diagonal and off-diagonal mutual rows use one source. -/
def source (representative : Fin N → Fin N) : Flat.Coord N → Flat.Coord N
  | .inl (i,j) => .inl (representative i,representative j)
  | .inr (.inl i) => .inr (.inl (representative i))
  | .inr (.inr (.inl (i,b,t))) => .inr (.inr (.inl (representative i,b,t)))
  | .inr (.inr (.inr (i,l))) => .inr (.inr (.inr (representative i,l)))

theorem source_invariant (r : Fin N → Fin N) (e : Equiv.Perm (Fin N))
    (hr : ∀ i, r (e i) = r i) (c : Flat.Coord N) :
    source r (coord e c) = source r c := by
  rcases c with ⟨i,j⟩ | (i | (⟨i,b,t⟩ | ⟨i,l⟩)) <;>
    simp [source, coord, hr]

/-- Fixed-history uniqueness proves state symmetry on the original path.
The no-focus hold will be derived from the old threshold-two tube. -/
theorem global_symmetry (R : PhysicalGlobalData N 1 Unit Unit) (T : ℝ≥0)
    (e : Equiv.Perm (Fin N)) (hs : state e R.start.val = R.start.val)
    (hw : ∀ t ≤ T, state e (R.driver t) = R.driver t)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, R.input t (e i) = R.input t i)
    (hq : ∀ t ∈ Icc (0 : ℝ) T, R.pulse t = 0) :
    ∀ t ∈ Icc (0:ℝ) T, state e (R.state t) = R.state t := by
  let D := R.toFinite T
  let h := D.coupledHistory
  have hfixed := candidate_fixed D h e hs (by
      intro t
      exact hw ⟨t,t.property.1⟩ t.property.2)
    (by
      intro t ht i
      rw [← physicalGlobal_input_eq R T t ht]
      exact hu t ht i)
    (by
      intro t ht i
      change historyPulse (R.pause true) (((R.toFinite T).coupledHistory true).val) t (e i) =
        historyPulse (R.pause true) (((R.toFinite T).coupledHistory true).val) t i
      rw [← physicalGlobal_pulse_eq R T t ht, ← physicalGlobal_pulse_eq R T t ht, hq t ht]
      rfl)
  have he := physical_candidate_response D (candidate D h e) h hfixed
  intro t ht
  have hp := congrArg (fun x : C(HorizonTime (T:ℝ), PhysicalState N 1 Unit Unit) ↦
    (x ⟨t,ht⟩).val) he
  have hz : R.state t = (D.response h) ⟨t,ht⟩ :=
    (physicalGlobal_state_eq R T t ht).trans (Set.IccExtend_val T.property _ ⟨t,ht⟩)
  rw [hz]
  exact hp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The exact equalities of realized drivers follow from the allowed
constant loading. Every coordinate amplitude remains strictly positive. -/
theorem own_driver_symmetry (P : Flat.Parameters N)
    (G : EquationGround Ω (Flat.Coord N)) (hG : CompletedEquationGround G)
    (H : ℝ≥0) (W : ConstructedWorld (Flat.mind P) G)
    (e : Equiv.Perm (Fin N))
    (hn : ∀ c, P.noise (coord e c) = P.noise c)
    (hs : ∀ c, P.source (coord e c) = P.source c) :
    ∀ᵐ ω ∂G.μ, ∀ t ≤ H,
      state e (((Flat.experimentWorld P G hG H W).supportHistory ω).driver t) =
        ((Flat.experimentWorld P G hG H W).supportHistory ω).driver t := by
  let E := Flat.experimentWorld P G hG H W
  filter_upwards [E.ownPath_constant (Flat.constantNoise P),
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω he hω t ht
  funext c
  change (E.supportHistory ω).driver t (coord e c) = (E.supportHistory ω).driver t c
  rw [E.own_driver_eq hω, E.own_driver_eq hω, he t ht, he t ht]
  change (∑ j, Flat.matrix P (coord e c) j*G.brownian j t ω) =
    ∑ j, Flat.matrix P c j*G.brownian j t ω
  apply Finset.sum_congr rfl
  intro j _
  have hm : Flat.matrix P (coord e c) j = Flat.matrix P c j := by
    rcases c with c | (c | (c | c)) <;> simp only [Flat.matrix, hn, hs] <;> rfl
  rw [hm]

/-- Source-compatible preparation equality, on the charged native quiet
tube. The input symmetry is a primitive world hold, not a solved state hold. -/
theorem preparation_symmetry (P : Flat.Parameters N)
    (G : EquationGround Ω (Flat.Coord N)) (hG : CompletedEquationGround G)
    (H T : ℝ≥0) (hTH : T ≤ H) (W : ConstructedWorld (Flat.mind P) G)
    (e : Equiv.Perm (Fin N))
    (hn : ∀ c, P.noise (coord e c) = P.noise c)
    (hs : ∀ c, P.source (coord e c) = P.source c)
    (hu : ∀ᵐ ω ∂G.μ, ∀ t ∈ Icc (0 : ℝ) T, ∀ hist, ChronologicalHistory hist →
      ∀ i, strictPastInput W.world t hist ω (e i) = strictPastInput W.world t hist ω i)
    {b X : ℝ} (hb : 0 ≤ b) (hX : 1 - P.activity.g + 2 * b ≤ X) (hbar : X < P.attention) :
    ∀ᵐ ω ∂G.μ,
      (∀ t ∈ Icc (0:ℝ) T, ∀ i,
        |((Flat.experimentWorld P G hG H W).supportHistory ω).driver t.toNNReal
          (.inr (.inl i))| ≤ b) →
      ∀ t ∈ Icc (0:ℝ) T,
        state e (((Flat.experimentWorld P G hG H W).supportHistory ω).state t) =
          ((Flat.experimentWorld P G hG H W).supportHistory ω).state t := by
  let E := Flat.experimentWorld P G hG H W
  filter_upwards [own_driver_symmetry P G hG H W e hn hs, hu,
    physicalBrownian_good_ae E.own.data.toPhysicalNoiseData] with ω hw hu hgood hx
  apply global_symmetry (E.supportHistory ω) T e (by rfl)
    (fun t ht ↦ hw t (ht.trans hTH))
  · intro t ht i
    rw [Flat.input_from_native_history P G hG H W ω hgood T t ht]
    exact hu t ht _ (((E.supportHistory ω).toFinite T).coupledHistory false).property i
  · exact Flat.quiet_pulse P G hG H W ω hb hX hbar hx

end
end MindFormal.PageReductions.Preparation
