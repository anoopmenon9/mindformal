import MindFormal.Example.CompanionTransactions.KernelWitness.Primitives
import MindFormal.Run.HomogeneousActWorld

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.CompanionTransactions.KernelWitness
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

def reveal (j : ℕ) : ℝ≥0 := ⟨(j : ℝ)+1/4,by positivity⟩
def pulseSize (t : ℝ) : ℝ := 4*Real.exp 1*(1+Real.exp (t+1))

theorem pulseSize_pos (t : ℝ) : 0 < pulseSize t := by unfold pulseSize; positivity
theorem pulseSize_mono : Monotone pulseSize := by
  intro s t h
  unfold pulseSize
  gcongr

def firstSuccess {Ω : Type*} (b : ℕ → Ω → Bool) (j : ℕ) (ω : Ω) : Prop :=
  b j ω = true ∧ ∀ k < j, b k ω = false

theorem firstSuccess_unique {Ω : Type*} (b : ℕ → Ω → Bool) {j k : ℕ} {ω : Ω}
    (hj : firstSuccess b j ω) (hk : firstSuccess b k ω) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · have := hk.2 j h
    simp [hj.1] at this
  · exact h
  · have := hj.2 k h
    simp [hk.1] at this

def coinPulse {Ω : Type*} (b : ℕ → Ω → Bool) (t : ℝ) (ω : Ω) : ℝ :=
  (∑' j : ℕ, if (reveal j : ℝ) ≤ t ∧ firstSuccess b j ω then
    ENNReal.ofReal (pulseSize j) else 0).toReal

theorem coinPulse_nonneg {Ω : Type*} (b : ℕ → Ω → Bool) (t : ℝ) (ω : Ω) :
    0 ≤ coinPulse b t ω := ENNReal.toReal_nonneg

theorem coinPulse_eq {Ω : Type*} (b : ℕ → Ω → Bool) (t : ℝ) (ω : Ω)
    {j : ℕ} (hj : firstSuccess b j ω) (ht : (reveal j : ℝ) ≤ t) :
    coinPulse b t ω = pulseSize j := by
  unfold coinPulse
  rw [tsum_eq_single j]
  · simp [ht,hj,ENNReal.toReal_ofReal (pulseSize_pos _).le]
  · intro k hk
    have hn : ¬ firstSuccess b k ω := fun h ↦ hk (firstSuccess_unique b h hj)
    simp [hn]

theorem coinPulse_zero {Ω : Type*} (b : ℕ → Ω → Bool) (t : ℝ) (ω : Ω)
    (hn : ∀ j, (reveal j : ℝ) ≤ t → ¬ firstSuccess b j ω) : coinPulse b t ω = 0 := by
  unfold coinPulse
  have h (j : ℕ) :
      (if (reveal j : ℝ) ≤ t ∧ firstSuccess b j ω then
        ENNReal.ofReal (pulseSize j) else 0) = 0 := by
    split_ifs with hj
    · exact False.elim (hn j hj.1 hj.2)
    · rfl
  simp only [h,tsum_zero,ENNReal.toReal_zero]

theorem coinPulse_bound {Ω : Type*} (b : ℕ → Ω → Bool) (ω : Ω)
    {t H : ℝ} (ht : t ≤ H) : coinPulse b t ω ≤ pulseSize H := by
  by_cases he : ∃ j, (reveal j : ℝ) ≤ t ∧ firstSuccess b j ω
  · obtain ⟨j,hj⟩ := he
    rw [coinPulse_eq b t ω hj.2 hj.1]
    apply pulseSize_mono
    have hjt : (j : ℝ)+1/4 ≤ t := hj.1
    linarith
  · rw [coinPulse_zero b t ω (by simpa only [not_exists,not_and] using he)]
    exact (pulseSize_pos H).le

/-- A measurable world coin is visible at its declared quarter time.
This is primitive world information, not a supplied native event. -/
structure RevealedCoins {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Fin 3)) where
  bit : ℕ → Ω → Bool
  measurable : ∀ j, Measurable[G.filtration (reveal j)] (bit j)

/-- Freshness is required against the complete information at the integer
cut, including the continuing physical path, world record and past coins.
The other fields retain the declared independent fair coins and independence
from the Brownian past at their reveal times. None assumes the flag kernel. -/
structure FairCoins {Ω : Type*} [MeasurableSpace Ω]
    (G : EquationGround Ω (Fin 3)) extends RevealedCoins G where
  independent : iIndepFun bit G.μ
  fair : ∀ j, G.μ {ω | bit j ω = true} = 1/2
  fresh : ∀ (j : ℕ) (D : Set Ω), MeasurableSet[G.filtration j] D → ∀ b : Bool,
    G.μ (D ∩ {ω | bit j ω = b}) = G.μ D * (1/2)
  brownian_past : ∀ j, IndepFun (bit j)
    (fun ω ↦ fun p : Fin 3 × Set.Iic (reveal j) ↦ G.brownian p.1 p.2 ω) G.μ

theorem firstSuccess_measurable {A Ω : Type*} [MeasurableSpace A]
    (b : ℕ → Ω → Bool) (z : A → Ω) (j : ℕ)
    (hm : ∀ k ≤ j, Measurable (fun a ↦ b k (z a))) :
    MeasurableSet {a | firstSuccess b j (z a)} := by
  apply (hm j le_rfl (measurableSet_singleton true)).inter
  change MeasurableSet {a | ∀ k < j, b k (z a) = false}
  have he : {a | ∀ k < j, b k (z a) = false} =
      ⋂ k : ℕ, {a | k < j → b k (z a) = false} := by ext a; simp
  rw [he]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : k < j
  · simpa only [hk,true_implies,Set.preimage,Set.mem_singleton_iff] using
      hm k hk.le (measurableSet_singleton false)
  · simp [hk]

theorem coinPulse_measurable_bounded {A Ω : Type*} [MeasurableSpace A]
    (b : ℕ → Ω → Bool) (z : A → Ω) (t : A → ℝ) (H : ℝ) (ht : Measurable t)
    (hH : ∀ a, t a ≤ H)
    (hm : ∀ j, (reveal j : ℝ) ≤ H → Measurable (fun a ↦ b j (z a))) :
    Measurable (fun a ↦ coinPulse b (t a) (z a)) := by
  apply ENNReal.measurable_toReal.comp
  apply Measurable.tsum
  intro j
  by_cases hj : (reveal j : ℝ) ≤ H
  · apply Measurable.ite _ measurable_const measurable_const
    apply (measurableSet_le measurable_const ht).inter
    apply firstSuccess_measurable b z j
    intro k hk
    apply hm k
    change (k : ℝ)+1/4 ≤ H
    have hk' : (k : ℝ) ≤ j := by exact_mod_cast hk
    change (j : ℝ)+1/4 ≤ H at hj
    linarith
  · have he : (fun a ↦ if (reveal j : ℝ) ≤ t a ∧ firstSuccess b j (z a) then
        ENNReal.ofReal (pulseSize j) else 0) = fun _ ↦ 0 := by
      funext a
      exact ite_eq_right (fun h ↦ hj (h.1.trans (hH a)))
    rw [he]
    exact measurable_const

def coinRead {Ω : Type*} (b : ℕ → Ω → Bool) (t : ℝ)
    (h : FiniteActionHistory (Fin 2)) (ω : Ω) (i : Fin 2) : ℝ :=
  if i = 0 ∧ (h.val 0).2 = Sum.inr () then coinPulse b t ω else 0

theorem coinRead_bound {Ω : Type*} (b : ℕ → Ω → Bool) (t H : ℝ)
    (h : FiniteActionHistory (Fin 2)) (ω : Ω) (ht : t ≤ H) :
    ‖coinRead b t h ω‖ ≤ pulseSize H := by
  apply (pi_norm_le_iff_of_nonneg (pulseSize_pos H).le).mpr
  intro i
  unfold coinRead
  split_ifs
  · rw [Real.norm_eq_abs,abs_of_nonneg (coinPulse_nonneg b t ω)]
    exact coinPulse_bound b ω ht
  · simp only [norm_zero]
    exact (pulseSize_pos H).le

variable {Ω : Type*} [MeasurableSpace Ω]

def coinWorld (P : Parameters) (G : EquationGround Ω (Fin 3))
    (C : RevealedCoins G) : ConstructedWorld (mind P) G where
  world := coinRead C.bit
  causal := {
    joint := by
      apply Measurable.of_eval
      intro i
      apply Measurable.ite _ ?_ measurable_const
      · apply (MeasurableSet.const (i = 0)).inter
        exact (((measurable_pi_apply 0).comp
          (measurable_subtype_coe.comp (actionPast_measurable.comp
            ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd))))).snd
          (measurableSet_singleton (Sum.inr ())))
      · apply ENNReal.measurable_toReal.comp
        apply Measurable.tsum
        intro j
        apply Measurable.ite _ measurable_const measurable_const
        apply (measurableSet_le measurable_const
          (measurable_coe_nnreal_real.comp measurable_fst.fst)).inter
        apply firstSuccess_measurable C.bit Prod.snd j
        intro k _
        exact ((C.measurable k).mono (G.filtration.le _) le_rfl).comp measurable_snd
    history_progressive := by
      intro T
      let bits : ℕ → Ω → Bool := C.bit
      have hm : ∀ j, (reveal j : ℝ) ≤ T → Measurable[G.filtration T] (bits j) := by
        intro j hj
        exact (C.measurable j).mono (G.filtration.mono hj) le_rfl
      let : MeasurableSpace Ω := G.filtration T
      apply Measurable.of_eval
      intro i
      apply Measurable.ite _ ?_ measurable_const
      · apply (MeasurableSet.const (i = 0)).inter
        exact (((measurable_pi_apply 0).comp
          (measurable_subtype_coe.comp (actionPast_measurable.comp
            ((measurable_coe_nnreal_real.comp
              (measurable_subtype_coe.comp measurable_fst.fst)).prodMk
              (measurable_subtype_coe.comp measurable_fst.snd))))).snd
          (measurableSet_singleton (Sum.inr ())))
      · apply coinPulse_measurable_bounded
          (A := (Set.Iic T × {h : FiniteActionHistory (Fin 2) // ChronologicalHistory h}) × Ω)
          bits Prod.snd
          (fun p ↦ ((p.1.1 : ℝ≥0) : ℝ)) T
          (measurable_coe_nnreal_real.comp
            (measurable_subtype_coe.comp measurable_fst.fst))
          (fun p ↦ p.1.1.property)
        intro j hj
        exact (hm j hj).comp measurable_snd
    common_bound := .of_forall fun ω h _ H _ ↦
      ⟨pulseSize H,(pulseSize_pos H).le,fun t ht ↦ coinRead_bound C.bit t H _ ω ht.2⟩ }
  nonnegative := by
    intro ω h _ t _ i
    unfold strictPastInput coinRead
    split_ifs
    · exact coinPulse_nonneg _ _ _
    · exact le_rfl
  off_sensed := by
    intro ω h _ t _ i hi
    exact False.elim (hi (Finset.mem_univ i))

def failedCoins (G : EquationGround Ω (Fin 3)) : RevealedCoins G :=
  ⟨fun _ _ ↦ false,fun _ ↦ measurable_const⟩

theorem failedWorld_zero (P : Parameters) (G : EquationGround Ω (Fin 3))
    (t : ℝ) (h : FiniteActionHistory (Fin 2)) (ω : Ω) :
    (coinWorld P G (failedCoins G)).world t h ω = 0 := by
  funext i
  change (if _ then coinPulse (fun _ _ ↦ false) t ω else 0) = 0
  rw [coinPulse_zero _ t ω (by intro j _; simp [firstSuccess])]
  split_ifs <;> rfl

end
end MindFormal.CompanionTransactions.KernelWitness
