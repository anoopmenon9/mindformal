import MindFormal.Example.A617PaperConsumers.BankResult
import MindFormal.Example.A617PaperConsumers.BankNoise

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.AcquiredBank
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω]

def Successful (noise : ℝ) (hs : 0 < noise) (B : EquationGround Ω Coord)
    (hB : CompletedEquationGround B) (H : ℝ≥0) (reverse : Bool) (q : Fin 11)
    (f : Occupants) (hf : OccupantsAllowed f) (ω : Ω) : Prop :=
  let G := (experimentWorld noise hs B hB H (world noise B reverse q f hf)).supportHistory ω
  QueryCorrect noise hs B hB H reverse q f hf ω ∧
    (actualGain G 0 = m ∧ ∃ t ∈ Ioc (0 : ℝ) 25, m < actualGain G t) ∧
    ∀ k : Fin 12, ∀ c : Bool,
      ∃ j t i, t ∈ Icc (teachingStart k + 1 / 100) (teachingStart k + 11 / 100) ∧
        ((G.native 25 c).search j).event = some (t, i)

/-- One fixed positive amplitude works for an arbitrary complete finite
battery, including countertraining and every compatible returned filler.
The events use the same original Brownian ground; no independence between
queries, occupants or countertrained histories is used or asserted. -/
theorem finite_native_bank {I : Type*} [Finite I]
    (reverse : I → Bool) (query : I → Fin 11) (occupants : I → Occupants)
    (allowed : ∀ i, OccupantsAllowed (occupants i))
    (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)
    (H : ℝ≥0) (hH : (25 : ℝ≥0) ≤ H)
    {error : ℝ} (herror : 0 < error) (herror1 : error < 1) :
    ∃ noise : ℝ, ∃ hs : 0 < noise, InstanceAdmission (mind noise) ∧
      (∀ z : InstanceArguments 32 2 (Fin 2) Unit,
        (∀ i, 0 < (mind noise).amplitude z (.inr (.inl i)) (.inr (.inl i))) ∧
        (∀ i j, 0 < (mind noise).amplitude z (.inl (i, j)) (.inl (i, j))) ∧
        (∀ i b t, 0 < (mind noise).amplitude z (.inr (.inr (.inl (i, b, t))))
          (.inr (.inr (.inl (i, b, t)))))) ∧
      ∃ good : Set Ω, MeasurableSet good ∧ B.μ.real goodᶜ < error ∧
        ∀ ω ∈ good, ∀ i, Successful noise hs B hB H
          (reverse i) (query i) (occupants i) (allowed i) ω := by
  classical
  let := Fintype.ofFinite I
  have := B.probability
  let n : ℝ := Fintype.card I
  let p : ℝ := error / (2 * (n + 1))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    dsimp [p]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  let s := noiseScale p
  let hs := noiseScale_pos hp hp1
  have hcost : n * p < error := by
    have heq : p * (2 * (n + 1)) = error := div_mul_cancel₀ error (by positivity)
    have hprod : 0 ≤ n * p := mul_nonneg hn hp.le
    nlinarith
  choose A hm hb hc using fun i : I ↦ original_budget_event s hs B hB H
    (world s B (reverse i) (query i) (occupants i) (allowed i)) hH
  have hprice i : B.μ.real (A i)ᶜ ≤ p := by
    have hh := hb i
    rw [exact_noise_bill hp hp1] at hh
    exact hh
  let good := ⋂ i, A i
  have hgood : MeasurableSet good := MeasurableSet.iInter hm
  have hbad : goodᶜ = ⋃ i, (A i)ᶜ := by ext ω; simp only [good, compl_iInter]
  have hbound : B.μ.real goodᶜ < error := by
    rw [hbad]
    apply ((measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum (fun i _ ↦ hprice i))).trans_lt
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hcost
  refine ⟨s, hs, admitted hs, noise_positive hs, good, hgood, hbound, ?_⟩
  intro ω hω i
  have hi := hc i ω (mem_iInter.mp hω i)
  apply complete_path s hs B hB H (reverse i) (query i) (occupants i) (allowed i) ω hi.1
  · intro r hr j
    exact hi.2 r hr (.inr j)
  · intro r hr j l
    exact hi.2 r hr (.inl (j, l))

end
end MindFormal.A617PaperConsumers.Moving.AcquiredBank
