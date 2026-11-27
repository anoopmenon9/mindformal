import MindFormal.Example.A705SupportPrograms.SharedRunGates
import MindFormal.Chapters.Ch10.Rules
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false

/-! 06.16's native runtime profiles: the majority of each decoded answer of the one fixed program,
run on the shared completion, has every requested structural-rule profile, with a uniform clearance
from one original-noise event. -/
namespace MindFormal.A705SupportPrograms
noncomputable section
open Set MeasureTheory Shared Logic
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

open A617PaperConsumers.Formation (Billed billedRow)

theorem all_congr' {α : Type*} (l : List α) {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]

set_option maxRecDepth 10000 in
theorem battery_facts :
    (∀ w ∈ binaryBattery 2, ∀ j : Fin 2, w ++ [j] ∈ binaryBattery 3) ∧
    (∀ w ∈ binaryBattery 1, ∀ j : Fin 2, w ++ [j] ∈ binaryBattery 3) ∧
    (∀ w ∈ binaryBattery 1, ∀ j : Fin 2, w ++ [j, j] ∈ binaryBattery 3) ∧
    (∀ w ∈ binaryBattery 2, w ∈ binaryBattery 3) ∧
    (∀ w ∈ binaryBattery 3, wordAddress w < 15) := by
  decide +kernel

/-- A profile reads its relation only on the battery's words. -/
theorem binaryProfile_congr {R R' : List (Fin 2) → Fin 2 → Bool}
    (h : ∀ w ∈ binaryBattery 3, ∀ i, R w i = R' w i) : binaryProfile R = binaryProfile R' := by
  obtain ⟨h1, h1', h2, h3, -⟩ := battery_facts
  have e1 : ((binaryBattery 2).all fun w ↦ [(0 : Fin 2), 1].all fun j ↦ [(0 : Fin 2), 1].all fun i ↦
      !(R w i) || R (w ++ [j]) i) = ((binaryBattery 2).all fun w ↦ [(0 : Fin 2), 1].all fun j ↦
      [(0 : Fin 2), 1].all fun i ↦ !(R' w i) || R' (w ++ [j]) i) :=
    all_congr' _ fun w hw ↦ by
      simp only [List.all_cons, List.all_nil, Bool.and_true, h w (h3 w hw), h (w ++ [0]) (h1 w hw 0),
        h (w ++ [1]) (h1 w hw 1)]
  have e2 : ((binaryBattery 1).all fun w ↦ [(0 : Fin 2), 1].all fun j ↦ [(0 : Fin 2), 1].all fun i ↦
      R (w ++ [j]) i == R (w ++ [j, j]) i) = ((binaryBattery 1).all fun w ↦ [(0 : Fin 2), 1].all fun j ↦
      [(0 : Fin 2), 1].all fun i ↦ R' (w ++ [j]) i == R' (w ++ [j, j]) i) :=
    all_congr' _ fun w hw ↦ by
      simp only [List.all_cons, List.all_nil, Bool.and_true, h (w ++ [0]) (h1' w hw 0),
        h (w ++ [1]) (h1' w hw 1), h (w ++ [0, 0]) (h2 w hw 0), h (w ++ [1, 1]) (h2 w hw 1)]
  have e3 : ((binaryBattery 3).all fun w ↦ (binaryBattery 3).all fun v ↦
      !(decide (w.count 0 = v.count 0 ∧ w.count 1 = v.count 1)) ||
        [(0 : Fin 2), 1].all (fun i ↦ R w i == R v i)) = ((binaryBattery 3).all fun w ↦
      (binaryBattery 3).all fun v ↦ !(decide (w.count 0 = v.count 0 ∧ w.count 1 = v.count 1)) ||
        [(0 : Fin 2), 1].all (fun i ↦ R' w i == R' v i)) :=
    all_congr' _ fun w hw ↦ all_congr' _ fun v hv ↦ by
      simp only [List.all_cons, List.all_nil, Bool.and_true, h w hw, h v hv]
  have e4 : ((binaryBattery 2).all fun w ↦ [(0 : Fin 2), 1].all fun j ↦ [(0 : Fin 2), 1].all fun i ↦
      !(R w j && R (w ++ [j]) i) || R w i) = ((binaryBattery 2).all fun w ↦ [(0 : Fin 2), 1].all fun j ↦
      [(0 : Fin 2), 1].all fun i ↦ !(R' w j && R' (w ++ [j]) i) || R' w i) :=
    all_congr' _ fun w hw ↦ by
      simp only [List.all_cons, List.all_nil, Bool.and_true, h w (h3 w hw), h (w ++ [0]) (h1 w hw 0),
        h (w ++ [1]) (h1 w hw 1)]
  unfold binaryProfile
  dsimp only
  rw [e1, e2, e3, e4]

set_option maxRecDepth 100000 in
theorem program_correct : ∀ x < 512, runtimeAnswer x =
    (if x % 32 < 30 then (Logic.runtimeMasks.getD (x / 32) 0).testBit (x % 32) else false) := by
  decide +kernel

/-- The native bill at `b = 1/2000` through `49.25`. -/
def runBill : ℝ := 108 * Real.exp (-((1 / 2000 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (197 / 4))))

theorem runBill_nonneg : 0 ≤ runBill := by unfold runBill; positivity

theorem runBill_joint : 512 * runBill < 62 / 10 ^ 17 := by
  unfold runBill
  have h1 : Real.exp (-((1 / 2000 : ℝ) ^ 2 / (2 * amplitude ^ 2 * (197 / 4)))) ≤ Real.exp (-50) :=
    Real.exp_le_exp.mpr (by unfold amplitude; norm_num)
  have h2 : Real.exp (-1) < (3679 / 10000 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_one_gt_d9]
  have h3 := pow_le_pow_left₀ (Real.exp_pos (-1)).le h2.le 50
  have he : Real.exp (-50) = Real.exp (-1) ^ 50 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (3679 / 10000 : ℝ) ^ 50 < 62 / 10 ^ 17 / (512 * 108) := by norm_num
  rw [he] at h1
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] (B : EquationGround Ω Coord) (hB : CompletedEquationGround B)

/-- One setting's certificate: the original tube on its run. -/
theorem setting_event (x : ℕ) (hx : x < 512) :
    ∃ good : Set Ω, MeasurableSet good ∧ B.μ.real goodᶜ ≤ runBill ∧
      ∀ ω ∈ good, runAnswer B hB x ω = runtimeAnswer x := by
  obtain ⟨good, hm, hp, hg⟩ := tube_event B hB runHorizon (storeWorld B x) (b := 1 / 2000)
    (by norm_num) (by norm_num [runHorizon])
  refine ⟨good, hm, ?_, fun ω hω ↦ runAnswer_eq B hB hx (hg ω hω).1 (hg ω hω).2⟩
  refine hp.trans_eq ?_
  unfold runBill
  norm_num [runHorizon]

theorem answer_probability (x : ℕ) (hx : x < 512) :
    (runtimeAnswer x = true → 1 - runBill ≤ B.μ.real {ω | runAnswer B hB x ω = true}) ∧
    (runtimeAnswer x = false → B.μ.real {ω | runAnswer B hB x ω = true} ≤ runBill) := by
  have := B.probability
  obtain ⟨good, hm, hp, hg⟩ := setting_event B hB x hx
  have hc := probReal_add_probReal_compl (μ := B.μ) hm
  constructor
  · intro ht
    have hsub : good ⊆ {ω | runAnswer B hB x ω = true} := fun ω hω ↦ by
      simp only [mem_ofPred_eq]; rw [hg ω hω, ht]
    have := measureReal_mono hsub (measure_ne_top B.μ _)
    linarith
  · intro hf
    have hsub : {ω | runAnswer B hB x ω = true} ⊆ goodᶜ := fun ω hω hg' ↦ by
      simp only [mem_ofPred_eq] at hω
      rw [hg ω hg', hf] at hω; cases hω
    exact (measureReal_mono hsub (measure_ne_top B.μ _)).trans hp

/-- The probability-thresholded verdict of setting `p` at word `w` and conclusion `i`: the
majority of the run's decoded answer at address `q = 2·address(w) + i`. -/
def nativeMajority (p : ℕ) (w : List (Fin 2)) (i : Fin 2) : Bool :=
  decide ((1 : ℝ) / 2 < B.μ.real {ω | runAnswer B hB (32 * p + (2 * wordAddress w + i.val)) ω = true})

theorem nativeMajority_eq {p : ℕ} (hp : p < 16) {w : List (Fin 2)} (hw : w ∈ binaryBattery 3) (i : Fin 2) :
    nativeMajority B hB p w i = maskRelation (Logic.runtimeMasks.getD p 0) w i := by
  have ha := battery_facts.2.2.2.2 w hw
  have hq : 2 * wordAddress w + i.val < 30 := by have := i.isLt; omega
  have hx : 32 * p + (2 * wordAddress w + i.val) < 512 := by omega
  have hb : runBill < 1 / 2 := by have := runBill_joint; linarith
  have href : runtimeAnswer (32 * p + (2 * wordAddress w + i.val)) = maskRelation (Logic.runtimeMasks.getD p 0) w i := by
    rw [program_correct _ hx]
    have h1 : (32 * p + (2 * wordAddress w + i.val)) % 32 = 2 * wordAddress w + i.val := by omega
    have h2 : (32 * p + (2 * wordAddress w + i.val)) / 32 = p := by omega
    rw [h1, h2, ite_eq_left hq]
    rfl
  obtain ⟨ht, hf⟩ := answer_probability B hB _ hx
  unfold nativeMajority
  rw [← href]
  cases hr : runtimeAnswer (32 * p + (2 * wordAddress w + i.val))
  · exact decide_eq_false (by have := hf hr; linarith)
  · exact decide_eq_true (by have := ht hr; linarith)

/-- 06.16, clause 2: all sixteen decoded-act majority WCET profiles at one fixed interface. For
any completed original Brownian ground, on 06.16.1's single store (one 197-NOR program, calendar,
operands, registers and decoder) and 02.1's shared completion, each runtime setting `p < 16` and
query address `q = 2·address(w) + c` runs natively; the answer is the stored bit of the program's
last gate decoded from the run's own record (the last V act in its aperture from age `.04`,
`C ↦ 1`, `A, B ↦ 0`, empty `0`); the verdict relation of setting `p` is the majority
`R_p(w, c) = 1{Pr(answer = 1) > 1/2}`. Conclusion: its weakening/contraction/exchange/cut profile on
the length-three two-conclusion battery is `p` for every one of the sixteen settings, and `R_p` is
the setting's Horn-closure mask on every battery word. Supplied steps: none. -/
@[clause "06.16" 2]
theorem result_06_16_2_L706 :
    (∀ p < 16, binaryProfile (nativeMajority B hB p) = p) ∧
    ∀ p < 16, ∀ w ∈ binaryBattery 3, ∀ i, nativeMajority B hB p w i =
      maskRelation (Logic.runtimeMasks.getD p 0) w i := by
  refine ⟨fun p hp ↦ ?_, fun p hp w hw i ↦ nativeMajority_eq B hB hp hw i⟩
  rw [binaryProfile_congr (fun w hw i ↦ nativeMajority_eq B hB hp hw i)]
  have h := Logic.runtime_profiles
  have hlen : Logic.runtimeMasks.length = 16 := by decide
  have hg : Logic.runtimeMasks.getD p 0 = Logic.runtimeMasks[p] := List.getD_eq_getElem _ _ (by omega)
  rw [hg]
  have hm : (Logic.runtimeMasks.map (fun k ↦ binaryProfile (maskRelation k))).getD p 0 =
      (List.range 16).getD p 0 := by rw [h]
  rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_map,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range] at hm
  exact hm

/-- 06.16, clause 3: a uniform strictly positive majority clearance and the original-noise finite
resource bound. On one event of the original Brownian ground failing with probability below
`6.2·10⁻¹⁶` — every one of the fifty-four innovations within `1/2000` through `49.25`, jointly for all
512 runtime inputs, no independence used — every run's decoded answer is the program's answer. For
every setting and address the answer's probability lies within `runBill` of zero or one, so every
majority bit clears `1/2` by more than `1/2 - 6.2·10⁻¹⁶`. The finite resources: one 197-gate program
on 208 registers, gates of a quarter ending at `49.25`, every received input at most
`1000[1 + 5(1.04)^196]`. Supplied steps: none. -/
@[clause "06.16" 3]
theorem result_06_16_3_L706 :
    (∃ good : Set Ω, MeasurableSet good ∧ B.μ.real goodᶜ < 62 / 10 ^ 17 ∧
      ∀ ω ∈ good, ∀ x < 512, runAnswer B hB x ω = runtimeAnswer x) ∧
    (∀ x < 512, (runtimeAnswer x = true →
        1 / 2 + (1 / 2 - 62 / 10 ^ 17) < B.μ.real {ω | runAnswer B hB x ω = true}) ∧
      (runtimeAnswer x = false →
        B.μ.real {ω | runAnswer B hB x ω = true} < 1 / 2 - (1 / 2 - 62 / 10 ^ 17))) ∧
    runtimeGates.length + 11 = 208 ∧ (runHorizon : ℝ) = 197 / 4 ∧
    (∀ x k v i, storeMenu x k v i ≤ 1000 * (1 + 5 * (104 / 100) ^ 196)) := by
  have := B.probability
  have hev (x : Fin 512) := setting_event B hB x.val x.isLt
  choose good hm hp hg using hev
  refine ⟨⟨⋂ x, good x, MeasurableSet.iInter hm, ?_, fun ω hω x hx ↦ ?_⟩, fun x hx ↦ ?_,
    by rw [runtimeGates_length], by norm_num [runHorizon], fun x k v i ↦ ?_⟩
  · rw [compl_iInter]
    refine (measureReal_iUnion_fintype_le _).trans_lt ?_
    calc ∑ x, B.μ.real (good x)ᶜ ≤ ∑ _x : Fin 512, runBill := Finset.sum_le_sum fun x _ ↦ hp x
      _ = 512 * runBill := by simp
      _ < _ := runBill_joint
  · exact hg ⟨x, hx⟩ ω (mem_iInter.mp hω ⟨x, hx⟩)
  · obtain ⟨ht, hf⟩ := answer_probability B hB x hx
    have hj := runBill_joint
    have hb0 := runBill_nonneg
    exact ⟨fun h ↦ by have := ht h; linarith, fun h ↦ by have := hf h; linarith⟩
  · have := storeMenu_le x k v i
    unfold runScale runEnvelope at this
    linarith

end
end MindFormal.A705SupportPrograms
