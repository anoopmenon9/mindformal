import MindFormal.Example.A617PaperConsumers.NORReadbackRouting

set_option linter.style.header false

namespace MindFormal.A617PaperConsumers.Moving.NOR
noncomputable section
open Set MeasureTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {N M n : ℕ}
  (hN : 5 ≤ N) (s : ℝ) (hs : 0 < s) (P : PageBank.Program M n)
  (B : EquationGround Ω (Coord N)) (hB : CompletedEquationGround B) (H : ℝ≥0) (ω : Ω)

local notation "bank" => experiment hN s hs P B hB H
local notation "run" => StateExperiment.supportHistory (experiment hN s hs P B hB H) ω

def readbackCorrect (D : ℝ≥0) : Prop :=
  programCorrect hN s hs P B hB H ω D ∧
  ∀ i, ((1 / 5 : ℝ) ≤ mindActivity ((run).state
      (blockClock hN s hs P B hB H (n + 1) ω)) i) ↔
    i ∈ readbackSet hN (toGate
      ((((run).native D false).search n).event.elim (label hN 2) Prod.snd) == 2)

theorem readback_path (D : ℝ≥0) (hD : (1 / 100 : ℝ) + (n + 1) * (1 / 5) ≤ D)
    (hω : (bank).own.data.toPhysicalNoiseData.Good ω)
    (hready : ω ∈ headerReady hN s hs P B hB H)
    (hξx : ∀ k < n + 1, ∀ r ∈ Icc (blockClock hN s hs P B hB H k ω : ℝ)
      (blockClock hN s hs P B hB H (k + 1) ω : ℝ), ∀ i,
      |(run).driver r.toNNReal (.inr (.inl i)) -
        (run).driver (blockClock hN s hs P B hB H k ω) (.inr (.inl i))| ≤ 1 / 1000)
    (hξW : ∀ k < n + 1, ∀ r ∈ Icc (blockClock hN s hs P B hB H k ω : ℝ)
      (blockClock hN s hs P B hB H (k + 1) ω : ℝ), ∀ i j,
      |(run).driver r.toNNReal (.inl (i, j)) -
        (run).driver (blockClock hN s hs P B hB H k ω) (.inl (i, j))| ≤ 1 / 1000) :
    readbackCorrect hN s hs P B hB H ω D := by
  obtain ⟨hc, hbounds⟩ := program_enclosed hN s hs P B hB H ω D (by linarith) hω hready
    (fun k hk ↦ hξx k (by omega)) (fun k hk ↦ hξW k (by omega))
  let τ := cappedFirstAct (run)
  let a (k : ℕ) : ℝ := blockClock hN s hs P B hB H k ω
  let S := (run).native D false
  let c (j : Fin n) : Fin N := ((S.search (j.val + 1)).event).elim (label hN 0) Prod.snd
  let i₀ := (S.search n).event.elim (label hN 2) Prod.snd
  have ha k : a k = (τ : ℝ) + (k : ℝ) * (1 / 5) := by
    simp only [a, blockClock, releaseBlockClock, τ, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have has k : a (k + 1) = a k + 1 / 5 := by
    simp only [a, blockClock_succ, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hτD : τ ≤ D := by
    have ht := cappedFirstAct_le (run)
    have ht' : (τ : ℝ) ≤ 1 / 100 := ht
    exact_mod_cast (show (τ : ℝ) ≤ D by
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg _])
  have hheader := (headerReady_native hN s hs P B hB H ω hready D hτD).1
  have hp j : (S.search (j.val + 1)).event = some (a (j.val + 1), c j) := by
    obtain ⟨i, hi, _⟩ := (hc j).1
    have he : c j = i := by dsimp [c]; rw [hi]; rfl
    rw [he]; exact hi
  have hend : (S.search n).event = some (a n, i₀) := by
    by_cases hn : n = 0
    · have he : (S.search n).event = some (a n, label hN 2) := by
        have hse := congrArg (fun k ↦ (S.search k).event) hn
        have hae : a n = (τ : ℝ) := (congrArg a hn).trans (by
          simp only [ha, Nat.cast_zero, zero_mul, add_zero])
        rw [hse, hae]
        exact hheader
      dsimp [i₀]; rw [he]; rfl
    · let j : Fin n := ⟨n - 1, by omega⟩
      have hj : j.val + 1 = n := by dsimp [j]; omega
      have he := hp j
      rw [hj] at he
      dsimp [i₀]; rw [he]; rfl
  have hinput := input_readback hN s hs P B hB H ω hω D τ.coe_nonneg c i₀
    (by have hh := blockClock_bound hN s hs P B hB H (n + 1) ω
        have hh' : a (n + 1) ≤ (1 / 100 : ℝ) + (n + 1) * (1 / 5) := by exact_mod_cast hh
        rw [has, ha] at hh'
        exact hh'.trans hD)
    hheader (fun j ↦ by simpa only [ha, Nat.cast_add, Nat.cast_one] using hp j)
    (by rw [ ← ha]; exact hend)
  have hx : ∀ i, mindActivity ((run).state (a n)) i ≤ 91 / 100 := by
    simpa only [boundsRegion, mem_ofPred_eq, a, PhysicalGlobalData.state,
        PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hbounds.1
  have hr : ∀ i, mindTrace ((run).state (a n)) i () ≤ 1 := by
    simpa only [boundsRegion, mem_ofPred_eq, a, PhysicalGlobalData.state,
        PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hbounds.2.1
  have hw : ∀ i j, |mindRelation ((run).state (a n)) i j| ≤ relationScale n := by
    simpa only [boundsRegion, mem_ofPred_eq, a, PhysicalGlobalData.state,
        PhysicalGlobalData.realPath,
      ContinuousMap.coe_mk, Real.toNNReal_coe] using hbounds.2.2
  have hxx r (hr : r ∈ Icc (a n) (a n + 1 / 5)) i :
      |(run).driver r.toNNReal (.inr (.inl i)) -
        (run).driver (a n).toNNReal (.inr (.inl i))| ≤ 1 / 1000 := by
    simpa only [a, Real.toNNReal_coe] using hξx n (by omega) r
      (by simpa only [ ← has] using hr) i
  have hww r (hr : r ∈ Icc (a n) (a n + 1 / 5)) i j :
      |(run).driver r.toNNReal (.inl (i, j)) -
        (run).driver (a n).toNNReal (.inl (i, j))| ≤ 1 / 1000 := by
    simpa only [a, Real.toNNReal_coe] using hξW n (by omega) r
      (by simpa only [ ← has] using hr) i j
  have hu : ∀ r ∈ Ioc (a n) (a n + 1 / 5), ∀ i,
      (run).input r i ≤ N ^ 2 * (1000 * (1 + relationScale n)) := by
    simpa only [ha] using hinput.1
  have hret : ∀ r ∈ Ioc (a n) (a n + 1 / 5), ∀ i,
      |(run).input r i - readbackDisplay hN (100 * N ^ 2 * (1 + relationScale n))
        (toGate i₀ == 2) i| ≤ 1 := by
    simpa only [ha, inputScale] using hinput.2
  refine ⟨hc, ?_⟩
  intro i
  change ((1 / 5 : ℝ) ≤ mindActivity ((run).state (a (n + 1))) i) ↔ _
  rw [has]
  exact readback_awareness hN s (run) rfl (by rw [ha]; positivity) (relationScale_ge n)
    (toGate i₀ == 2) hx hr hw hu hret hxx hww rfl i

end
end MindFormal.A617PaperConsumers.Moving.NOR
