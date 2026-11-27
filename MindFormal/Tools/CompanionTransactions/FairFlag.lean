import MindFormal.Tools.CompanionTransactions.MarkovLaws
import MindFormal.Tools.A617Choice.Incidence

set_option linter.style.header false

namespace MindFormal.CompanionTransactions
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

def prefixFlag {Ω : Type*} (b : ℕ → Ω → Bool) : ℕ → Ω → Bool
  | 0,_ => false
  | n+1,ω => prefixFlag b n ω || b n ω

theorem prefixFlag_false {Ω : Type*} (b : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    prefixFlag b n ω = false ↔ ∀ j < n, b j ω = false := by
  induction n with
  | zero => simp [prefixFlag]
  | succ n ih =>
    have he : (prefixFlag b n ω || b n ω) = false ↔
        prefixFlag b n ω = false ∧ b n ω = false := by
      cases prefixFlag b n ω <;> cases b n ω <;> simp
    change (prefixFlag b n ω || b n ω) = false ↔ _
    rw [he,ih]
    constructor
    · rintro ⟨h,hN⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact h j hlt
      · exact hN
    · intro h
      exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj),h n (Nat.lt_succ_self n)⟩

theorem prefixFlag_absorbs {Ω : Type*} (b : ℕ → Ω → Bool) (n : ℕ) (ω : Ω)
    (h : prefixFlag b n ω = true) : prefixFlag b (n+1) ω = true := by
  simp [prefixFlag,h]

theorem prefixFlag_measurable {Ω : Type*} [MeasurableSpace Ω]
    (b : ℕ → Ω → Bool) (n : ℕ) (hb : ∀ j < n, Measurable (b j)) :
    Measurable (prefixFlag b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (f := fun p : Bool × Bool ↦ p.1 || p.2)).comp
      ((ih (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj))).prodMk (hb n (Nat.lt_succ_self n)))

/-- Rows and columns are false (safe), true (accepted), respectively. -/
def fairFlagKernel (x y : Bool) : ℝ≥0∞ :=
  if x then (if y then 1 else 0) else 1/2

theorem fairFlagKernel_entries :
    fairFlagKernel false false = 1/2 ∧ fairFlagKernel false true = 1/2 ∧
      fairFlagKernel true false = 0 ∧ fairFlagKernel true true = 1 := by
  norm_num [fairFlagKernel]

theorem fairFlagKernel_stochastic (x : Bool) : ∑ y, fairFlagKernel x y = 1 := by
  cases x
  · simpa only [fairFlagKernel,Bool.false_eq_true,ite_false,Fintype.sum_bool] using
      ENNReal.add_halves (1 : ℝ≥0∞)
  · norm_num [fairFlagKernel,Fintype.sum_bool]

/-- Primitive fresh coin probabilities, tested against the whole past,
give the homogeneous flag kernel. No process transition is a premise. -/
theorem fairFlag_joint {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (past : Filtration ℕ mΩ) (b : ℕ → Ω → Bool)
    (hb : ∀ n j, j < n → Measurable[past n] (b j))
    (fresh : ∀ n (D : Set Ω), MeasurableSet[past n] D → ∀ y : Bool,
      μ (D ∩ {ω | b n ω = y}) = μ D * (1/2))
    (n : ℕ) (D : Set Ω) (hD : MeasurableSet[past n] D) (x y : Bool) :
    μ ((D ∩ {ω | prefixFlag b n ω = x}) ∩ {ω | prefixFlag b (n+1) ω = y}) =
      μ (D ∩ {ω | prefixFlag b n ω = x}) * fairFlagKernel x y := by
  cases x
  · have hm : MeasurableSet[past n] {ω | prefixFlag b n ω = false} :=
      (@prefixFlag_measurable Ω (past n) b n (hb n)) (measurableSet_singleton false)
    have he : ((D ∩ {ω | prefixFlag b n ω = false}) ∩
        {ω | prefixFlag b (n+1) ω = y}) =
        (D ∩ {ω | prefixFlag b n ω = false}) ∩ {ω | b n ω = y} := by
      ext ω
      by_cases h : prefixFlag b n ω = false
      · simp [prefixFlag,h]
      · simp [h]
    rw [he]
    exact fresh n _ (hD.inter hm) y
  · cases y
    · have he : ((D ∩ {ω | prefixFlag b n ω = true}) ∩
          {ω | prefixFlag b (n+1) ω = false}) = ∅ := by
        ext ω
        by_cases h : prefixFlag b n ω = true <;> simp [prefixFlag,h]
      rw [he]
      simp [fairFlagKernel]
    · have he : ((D ∩ {ω | prefixFlag b n ω = true}) ∩
          {ω | prefixFlag b (n+1) ω = true}) = D ∩ {ω | prefixFlag b n ω = true} := by
        ext ω
        by_cases h : prefixFlag b n ω = true <;> simp [prefixFlag,h]
      rw [he]
      simp [fairFlagKernel]

theorem prefixFlag_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (b : ℕ → Ω → Bool)
    (hb : ∀ j, Measurable (b j)) (hi : iIndepFun b μ)
    (hf : ∀ j, μ {ω | b j ω = true} = 1 / 2) (n : ℕ) :
    μ.real {ω | prefixFlag b n ω = true} = 1-(1/2 : ℝ)^n := by
  have hn := A617Choice.independent_nonevent n (fun j : Fin n ↦ b j)
    (iIndepFun.precomp (g := Fin.val) Fin.val_injective hi) (fun j ↦ hb j) (1/2)
    (fun j ↦ by rw [measureReal_def,hf]; norm_num)
  have he : {ω | ∀ j : Fin n, b j ω = false} = {ω | prefixFlag b n ω = false} := by
    ext ω
    rw [Set.mem_ofPred_eq,Set.mem_ofPred_eq,prefixFlag_false]
    exact ⟨fun h j hj ↦ h ⟨j,hj⟩,fun h j ↦ h j j.isLt⟩
  rw [he] at hn
  have hcomp : {ω | prefixFlag b n ω = true} = {ω | prefixFlag b n ω = false}ᶜ := by
    ext ω
    cases prefixFlag b n ω <;> simp
  have hm : MeasurableSet {ω | prefixFlag b n ω = false} :=
    prefixFlag_measurable b n (fun j _ ↦ hb j) (measurableSet_singleton false)
  rw [hcomp,measureReal_compl hm,hn]
  norm_num

end
end MindFormal.CompanionTransactions
