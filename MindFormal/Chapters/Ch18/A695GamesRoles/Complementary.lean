import MindTag
import MindFormal.Run.A695GamesRoles.Complementary

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A695GamesRoles
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair CountableScopeRepair
open A641Awareness A674GeneralNoise ItoFiltration
open scoped NNReal BigOperators

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A] [Finite J]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}

/-- CO5 conditional native role consumer; acquisition, returned histories, joint innovation sampling and all four finite margins are retained. -/
@[clause "23.7" 37]
theorem result_23_7_37_L697 [Nonempty A]
    (E : Pair (A := A) (N := N) (n := n) (V := V) (Λ := Λ) (hB := hB))
    (floor : ∀ side, FloorOnly (E side))
    (required : (a : A) → Finset (Fin (N a))) (H : ℝ≥0)
    (D : Bounds E required H)
    (cue : (a : A) → required a) (meaning : (a : A) → Finset (required a))
    (good complementary : Set Ω) (hm : MeasurableSet good)
    (hf : MeasurableSet complementary) (independent : IndepSet good complementary μ)
    (q : ℝ) (mass : 1-q ≤ μ.real good) (enclosure : good ⊆ D.enclosure)
    (noise : ∀ ω ∈ good, ∀ k : ReadCoordinate required, ∀ t ≤ H,
      |CompleteProjection.coordinateInnovation (E k.1) k.2.1
        (.inr (.inl k.2.2.val)) t ω| < D.allowance k/2)
    (received_lower : ∀ ω ∈ good, ω ∈ complementary →
      lowerTest D true .meaning cue meaning H ω)
    (isolated_upper : ∀ ω ∈ good, isolatedAbsence D .meaning cue meaning H ω)
    (noncomplementary_upper : ∀ ω ∈ good, ω ∉ complementary →
      ∀ t ≤ H, ∀ a, margin .meaning (cue a) (meaning a)
        (upperMargin D false ω t a) < (0 : WithBot ℝ)) :
    A678NativeEncounter.NativeAcquisition (E false) ∧
    A678NativeEncounter.NativeAcquisition (E true) ∧
    let C := success E required true .meaning cue meaning H
    (∀ᵐ ω ∂μ, ω ∈ good → (ω ∈ C ↔ ω ∈ complementary)) ∧
    μ.real C = μ.real complementary - μ.real (complementary \ C) +
      μ.real (C \ complementary) ∧
    μ.real (complementary \ C) ≤ μ.real complementary*q ∧
    μ.real (C \ complementary) ≤ (1-μ.real complementary)*q ∧
    μ.real complementary*(1-q) ≤ μ.real C ∧
    μ.real C ≤ μ.real complementary+(1-μ.real complementary)*q ∧
    |μ.real C-μ.real complementary| ≤ q ∧
    (0 < μ.real complementary → 1-q ≤ μ.real (C ∩ complementary)/μ.real complementary) := by
  classical
  have hbounds := activity_enclosure_on
    (fun k : ReadCoordinate required ↦ E k.1) (fun k ↦ k.2.1)
    (fun k ↦ k.2.2.val) H D good enclosure noise
  have hagree : ∀ᵐ ω ∂μ, ω ∈ good →
      (ω ∈ success E required true .meaning cue meaning H ↔ ω ∈ complementary) := by
    filter_upwards [hbounds] with ω hb hω
    have hg : ∀ side (t : ℝ≥0), t ≤ H → ∀ a i,
        lowerMargin D side ω t a i ≤ readMargin E required side t ω a i ∧
          readMargin E required side t ω a i ≤ upperMargin D side ω t a i := by
      intro side t ht a i
      have hh := hb hω (side, ⟨a,i⟩) t ht
      exact ⟨sub_le_sub_right hh.1 _, sub_le_sub_right hh.2 _⟩
    constructor
    · intro hs
      by_contra hn
      obtain ⟨t, ht, ha⟩ := (role_first_le_iff false true .meaning cue meaning ω H).mp hs.1
      let a : A := Classical.ofNonempty
      have hu := margin_mono .meaning (cue a) (meaning a)
        (fun i ↦ (hg false t ht a i).2)
      exact (not_lt_of_ge ((ha a).trans hu)) (noncomplementary_upper ω hω hn t ht a)
    · intro hfω
      exact fixed_transfer D {ω} (by
        intro ω' hω' side t ht a i
        have hh : ω' = ω := Set.mem_singleton_iff.mp hω'
        subst ω'
        exact hg side t ht a i) ω (by simp) true .meaning cue meaning H le_rfl
          (isolated_upper ω hω) (received_lower ω hω hfω)
  refine ⟨A678NativeEncounter.native_acquisition (E false) (floor false),
    A678NativeEncounter.native_acquisition (E true) (floor true), hagree, ?_⟩
  exact complementary_probability μ good (success E required true .meaning cue meaning H)
    complementary hm (success_measurable E required true .meaning cue meaning H) hf
    independent mass hagree


end
end MindFormal.A695GamesRoles
