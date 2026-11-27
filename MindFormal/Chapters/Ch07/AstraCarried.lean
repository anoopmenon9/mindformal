import MindFormal.Chapters.Ch07Concepts
import MindFormal.Example.AstraCarried.Template
import MindFormal.Example.AstraCarried.BlockCalendar
import MindFormal.Example.AstraCarried.DisplayAcquisition
import MindFormal.Example.AstraCarried.ConditionalComparison
import MindFormal.Example.AstraCarried.ReferenceBound
import MindFormal.Example.AstraCarried.NativePulse
import MindFormal.Tools.AstraCarried.PulseChoice
import MindFormal.Tools.AstraCarried.GaussianScale
import MindFormal.Example.AstraCarried.GroupEmbedding
import MindFormal.Example.AstraCarried.BlockLimits
import MindFormal.Example.AstraCarried.BatteryReads
import MindFormal.Example.AstraCarried.ShortRead
import MindFormal.Example.AstraCarried.PulseMargins
import MindFormal.Example.AstraCarried.ReferenceParameters
import MindFormal.Tools.AstraCarried.FiniteMin
import MindFormal.Tools.AstraCarried.ApertureChoice

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.AstraCarried.Check
noncomputable section
open Set MeasureTheory Filter Topology
open scoped BigOperators NNReal

def parameters (α : ℚ) (hα : 0 ≤ α) : Parameters where
  ν := 1
  ν_pos := by norm_num
  m := 1
  m_pos := by norm_num
  rate := 1
  rate_pos := by norm_num
  awareness := α
  awareness_nonneg := hα

def parentFour : RelationBank 4 := fun ij ↦
  if ij.1 < 3 ∧ ij.2 < 3 then 1 / 10 else 0

def parentFive : RelationBank 6 := fun ij ↦
  if ij.1 < 5 ∧ ij.2 < 5 then 1 / 10 else 0

def parentFourDose : ℝ := 125 / 24 * Real.log (15 / 7)
def parentFiveDose : ℝ := 5 * Real.log (9 / 4)
def splitDose : ℝ := 250 * Real.log (100 / 99)
def weakChildDose : ℝ := 125 / 24 * Real.log (25 / 17)
def childIncrement : ℝ := 125 / 24 * Real.log (51 / 35)

theorem source_doses_positive : 0 < parentFourDose ∧ 0 < parentFiveDose ∧
    0 < splitDose ∧ 0 < weakChildDose ∧ 0 < childIncrement := by
  dsimp [parentFourDose, parentFiveDose, splitDose, weakChildDose, childIncrement]
  exact ⟨mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    mul_pos (by norm_num) (Real.log_pos (by norm_num)),
    mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩

/-- The nine links of the original parent are the complete II solution
from zero at the printed finite dose. The fourth content is unseeded. -/
theorem parent_four_acquired (α : ℚ) (hα : 0 ≤ α) :
    heldBank (parameters α hα) ![1 / 5, 1 / 5, 1 / 5, 0] 0 parentFourDose = parentFour := by
  have he : Real.exp (-(24 / 125 * parentFourDose)) = 7 / 15 := by
    rw [show -(24 / 125 * parentFourDose) = -Real.log (15 / 7) by
      dsimp [parentFourDose]; ring, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [heldBank, AstraCarried.coholdRow, parameters, Fin.sum_univ_four,
      parentFour, he]

/-- The five-content original whole is acquired in the six-content
mind; Q's entire row and column remain zero in this comparison. -/
theorem parent_five_acquired (α : ℚ) (hα : 0 ≤ α) :
    heldBank (parameters α hα) ![1 / 5, 1 / 5, 1 / 5, 1 / 5, 1 / 5, 0] 0
      parentFiveDose = parentFive := by
  have he : Real.exp (-(1 / 5 * parentFiveDose)) = 4 / 9 := by
    rw [show -(1 / 5 * parentFiveDose) = -Real.log (9 / 4) by
      dsimp [parentFiveDose]; ring, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [heldBank, AstraCarried.coholdRow, parameters, Fin.sum_univ_succ,
      parentFive, he]

/-- The installed symmetric solution embeds in the complete pool and
the full gain-zero comparison; the other group's content indices remain
present. The actual positive-gain run is separately enclosed. -/
theorem group_system_ode {M L : ℕ} (P : Parameters) {w : ℝ} (hw : 0 ≤ w) (v : ℝ)
    {x : Fin M → ℝ → ℝ}
    (hx : SymSystemSolution P.ν 0 w (17 / 1000) (1 / 10) x)
    (h0 : ∀ i, 0 ≤ x i 0) :
    let y := fun t ↦ groupActivity (L := L) (fun i ↦ x i t)
    ContinuousOn y (Ici 0) ∧ (∀ t, 0 ≤ t → ∀ i, 0 ≤ y t i) ∧
    (∀ t, 0 < t → ∀ i, HasDerivAt (fun s ↦ y s i)
      ((P.ν : ℝ) * (heldTarget (twoGroupBank w v) 0 (y t) i - y t i)) t) := by
  intro y
  have hν : (0 : ℝ) ≤ P.ν := by exact_mod_cast P.ν_pos.le
  have hnn := sym_system_nonneg hν hx h0
  refine ⟨groupActivity_continuous (continuousOn_pi.mpr hx.continuous),
    fun t ht ↦ groupActivity_nonnegative (fun i ↦ hnn i t ht), ?_⟩
  intro t ht i
  have htarget := group_target (L := L) w v hw (fun i ↦ x i t) (fun i ↦ hnn i t ht.le)
  have he (j : Fin (M + L)) : heldTarget (twoGroupBank w v) 0 (y t) j =
      groupActivity (fun _ ↦ symTarget M 0 w (17 / 1000) (1 / 10) (∑ k, x k t)) j := by
    simpa only [symTarget, zero_add] using congrFun htarget j
  rw [he]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa only [y, groupActivity, Fin.addCases_left] using hx.inner j t ht
  · simpa only [y, groupActivity, Fin.addCases_right, sub_self, mul_zero]
      using (hasDerivAt_const t (0 : ℝ))

theorem child_root_gaps :
    (1 / 150 : ℝ) < symRootLow 3 0 (1 / 10) (17 / 1000) (1 / 10) ∧
    symRootLow 3 0 (1 / 10) (17 / 1000) (1 / 10) < 1 / 75 ∧
    (1 / 50 : ℝ) < symRootHigh 3 0 (1 / 10) (17 / 1000) (1 / 10) := by
  obtain ⟨_, _, hl, hu, hlo, hhi, hh, _⟩ := result_10_11_clause_6
    (ν := (1 : ℝ)) (M := 3) (mstar := 2) (I := 0) (W := 1 / 10)
    (Hx := 17 / 1000) (g := 1 / 10) (need := 1 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [symD0]) (by norm_num [symD1]) (by norm_num [symD0, symD1])
    (by norm_num) (by norm_num)
  rw [hl, hu]
  exact ⟨hlo, hhi, hh⟩

/-- A source-derived supercritical launch has a strictly positive
uniform retention clearance after a finite time, simultaneously for all
members. This will feed one joint finite holding event. -/
theorem symmetric_retention {M : ℕ} (hM : 0 < M) {w need : ℝ}
    (hw : 0 < w) (hneed : need < symRootHigh M 0 w (17 / 1000) (1 / 10))
    (hD1 : symD1 M 0 w (17 / 1000) (1 / 10) < 0)
    (hdisc : 4 * ((M : ℝ) ^ 2 * w) * symD0 M 0 (17 / 1000) (1 / 10) <
      symD1 M 0 w (17 / 1000) (1 / 10) ^ 2)
    (a : Fin M → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hstart : symRootLow M 0 w (17 / 1000) (1 / 10) < (∑ i, a i) / M) :
    ∃ x : Fin M → ℝ → ℝ, SymSystemSolution 1 0 w (17 / 1000) (1 / 10) x ∧
      (∀ i, x i 0 = a i) ∧ ∃ T η : ℝ, 0 < T ∧ 0 < η ∧
        ∀ t, T ≤ t → ∀ i, need + η ≤ x i t := by
  obtain ⟨x, hx, hx0⟩ := sym_system_exists (ν := (1 : ℝ)) (g := (1 / 10 : ℝ))
    (by norm_num) hM (by norm_num : (0 : ℝ) ≤ 0) hw.le
    (by norm_num : (0 : ℝ) < 17 / 1000) a ha
  have h0 : ∀ i, 0 ≤ x i 0 := fun i ↦ (hx0 i).symm ▸ ha i
  have hmean := sym_system_mean (by norm_num : (0 : ℝ) ≤ 1) hM hx h0
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp := (sym_phase_line (by norm_num : (0 : ℝ) < 1) hM'
    (by norm_num : (0 : ℝ) ≤ 0) hw (by norm_num : (0 : ℝ) < 17 / 1000)
    (by norm_num [symD0]) hD1 hdisc hmean
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i) (Nat.cast_nonneg M))).2.2
    (by simpa only [hx0] using hstart)
  let η := (symRootHigh M 0 w (17 / 1000) (1 / 10)-need)/2
  have hη : 0 < η := by dsimp [η]; linarith
  have hev : ∀ᶠ t in atTop, ∀ i, need+η < x i t := by
    apply Filter.eventually_all.mpr
    intro i
    exact (sym_members_limit (by norm_num : (0 : ℝ) < 1) hM hx hp i).eventually
      (eventually_gt_nhds (by dsimp [η]; linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  refine ⟨x, hx, hx0, max T 0 + 1, η, by positivity, hη, ?_⟩
  intro t ht i
  exact (hT t (by linarith [le_max_left T 0]) i).le

theorem positive_drift_between_roots {M w y : ℝ}
    (hM : 1 ≤ M) (hw : 0 < w) (hy : 0 < y)
    (hD1 : symD1 M 0 w (17 / 1000) (1 / 10) < 0)
    (hdisc : 4 * (M ^ 2 * w) * symD0 M 0 (17 / 1000) (1 / 10) <
      symD1 M 0 w (17 / 1000) (1 / 10) ^ 2)
    (hpos : 0 < symDrift 1 M 0 w (17 / 1000) (1 / 10) y) :
    symRootLow M 0 w (17 / 1000) (1 / 10) < y ∧
      y < symRootHigh M 0 w (17 / 1000) (1 / 10) := by
  obtain ⟨_, _, _, hl, hh, hneg, _, habove⟩ := sym_roots
    (by norm_num : (0 : ℝ) < 1) hM (by norm_num : (0 : ℝ) ≤ 0)
    hw (by norm_num : (0 : ℝ) < 17 / 1000) (by norm_num [symD0]) hD1 hdisc
  constructor
  · by_contra h
    rcases (le_of_not_gt h).lt_or_eq with hlt | heq
    · exact (not_lt_of_gt hpos) (hneg y ⟨hy, hlt⟩)
    · rw [heq, hl] at hpos
      exact (lt_irrefl 0 hpos)
  · by_contra h
    rcases (le_of_not_gt h).lt_or_eq with hlt | heq
    · exact (not_lt_of_gt hpos) (habove y hlt)
    · rw [← heq, hh] at hpos
      exact (lt_irrefl 0 hpos)

/-- The six supercritical source launches: either pair in the original
five-content whole, its whole cue, the retained A pair/whole cue, and
the new B pair/whole cue. Their starts and awareness bar are fixed. -/
theorem source_recruiting_means :
    ∀ (M : ℕ) (w y : ℝ),
      (M = 5 ∧ w = 1 / 10 ∧ (y = 1 / 125 ∨ y = 1 / 25)) ∨
      (M = 3 ∧ w = 3 / 16 ∧ (y = 1 / 75 ∨ y = 1 / 15)) ∨
      (M = 3 ∧ w = 1 / 10 ∧ (y = 1 / 75 ∨ y = 1 / 15)) →
      symRootLow M 0 w (17 / 1000) (1 / 10) < y ∧
        (1 / 50 : ℝ) < symRootHigh M 0 w (17 / 1000) (1 / 10) := by
  intro M w y h
  rcases h with ⟨rfl,rfl,h | h⟩ | ⟨rfl,rfl,h | h⟩ | ⟨rfl,rfl,h | h⟩ <;> subst y
  all_goals
    constructor
    · exact (positive_drift_between_roots (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [symD1]) (by norm_num [symD0, symD1])
        (by norm_num [symDrift, symTarget])).1
    · exact (positive_drift_between_roots (by norm_num) (by norm_num)
        (by norm_num : (0 : ℝ) < 1 / 50) (by norm_num [symD1])
        (by norm_num [symD0, symD1]) (by norm_num [symDrift, symTarget])).2

/-- A single source seed cannot recruit an unseeded member at any
later time. The uniform bound is below the awareness bar; convergence
to zero alone would not prove this finite-window rejection. -/
theorem child_single_seed_low (seed : Fin 3) {x : Fin 3 → ℝ → ℝ}
    (hx : SymSystemSolution 1 0 (1 / 10) (17 / 1000) (1 / 10) x)
    (hx0 : ∀ i, x i 0 = if i = seed then 1 / 50 else 0) :
    ∀ t, 0 ≤ t → ∀ i, i ≠ seed → x i t < (1 / 75 : ℝ) := by
  have h0 : ∀ i, 0 ≤ x i 0 := by intro i; rw [hx0]; split_ifs <;> norm_num
  have hsum : (∑ i, x i 0) / 3 = (1 / 150 : ℝ) := by norm_num [hx0]
  have hm := sym_system_mean (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 0 < 3) hx h0
  have hlip := symDrift_lipschitz (g := (1 / 10 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) < 17 / 1000)
  have heq := (sym_roots (g := (1 / 10 : ℝ))
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 17 / 1000) (by norm_num [symD0])
    (by norm_num [symD1]) (by norm_num [symD0, symD1])).2.2.2.1
  have hbelow := (scalarSolution_side hlip hm heq).2
    (by simpa only [Nat.cast_ofNat, hsum] using child_root_gaps.1)
  intro t ht i hi
  have hdiff := sym_system_difference (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : 0 < 3) hx i t ht
  simp only [Nat.cast_ofNat, hx0 i, ite_eq_right hi, hsum] at hdiff
  have hmean := (hbelow t ht).trans child_root_gaps.2.1
  nlinarith [Real.exp_pos (-(1 : ℝ)*t)]

theorem weak_target_zero {X : ℝ} (hX : 0 ≤ X) (hX1 : X ≤ 1 / 25) :
    symTarget 3 0 (3 / 50) (17 / 1000) (1 / 10) X = 0 := by
  unfold symTarget
  apply max_eq_right
  rw [sub_nonpos]
  have hden : 0 < 17 / 1000 + 3 * (0 + 3 / 50 * X) := by positivity
  apply (div_le_iff₀ hden).mpr
  linarith

/-- The weak acquired child comparison has an explicit decaying
solution for the same two feature seeds; its unseeded whole stays zero. -/
theorem weak_child_decay (S : Finset (Fin 3)) (hS : S.card = 2) :
    let x := fun i t ↦ sparseLaunch S (1 / 50) i * Real.exp (-t)
    SymSystemSolution 1 0 (3 / 50) (17 / 1000) (1 / 10) x ∧
      (∀ i, x i 0 = sparseLaunch S (1 / 50) i) ∧
      (∀ t, 0 ≤ t → ∀ i ∉ S, x i t = 0) := by
  intro x
  have hsum (t : ℝ) : ∑ i, x i t = (1 / 25 : ℝ) * Real.exp (-t) := by
    dsimp only [x]
    rw [← Finset.sum_mul, sparseLaunch_sum, hS]
    norm_num
  have htarget (t : ℝ) (ht : 0 ≤ t) :
      symTarget 3 0 (3 / 50) (17 / 1000) (1 / 10) (∑ i, x i t) = 0 := by
    rw [hsum]
    apply weak_target_zero (by positivity)
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hd (i : Fin 3) (t : ℝ) : HasDerivAt (x i) (-x i t) t := by
    have hh := ((hasDerivAt_id t).neg.exp).const_mul (sparseLaunch S (1 / 50) i)
    simpa only [x, Pi.neg_apply, id_eq, mul_neg, mul_one] using hh
  refine ⟨⟨fun i ↦ (hd i · |>.continuousAt) |> continuous_iff_continuousAt.mpr
      |>.continuousOn, ?_, ?_⟩, ?_, ?_⟩
  · intro i t ht
    simpa only [Nat.cast_ofNat, htarget t ht, zero_sub, one_mul] using
      (hd i t).hasDerivWithinAt
  · intro i t ht
    simpa only [Nat.cast_ofNat, htarget t ht.le, zero_sub, one_mul] using hd i t
  · intro i
    simp [x]
  · intro t ht i hi
    simp [x, sparseLaunch, hi]

def splitLevels : ℕ → Fin 4 → ℝ
  | 0 => ![1 / 5,1 / 5,1 / 5,0]
  | k+1 => if k % 2 = 0 then ![1 / 5,1 / 5,0,0] else ![0,0,1 / 5,1 / 5]

def splitDurations : ℕ → ℝ
  | 0 => parentFourDose
  | _+1 => splitDose

theorem split_program_admissible :
    (∀ k i, 0 ≤ splitLevels k i) ∧ (∀ k, 0 ≤ splitDurations k) ∧
    (∀ k, 0 < ∑ i, splitLevels k i ^ 2) ∧
    (∀ i, (∑ k : Fin 9, splitLevels k i) ≤ 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k i
    cases k with
    | zero => fin_cases i <;> norm_num [splitLevels]
    | succ k => dsimp only [splitLevels]; split_ifs <;> fin_cases i <;> norm_num
  · intro k
    cases k
    · exact source_doses_positive.1.le
    · exact source_doses_positive.2.2.1.le
  · intro k
    cases k with
    | zero => norm_num [splitLevels, Fin.sum_univ_four]
    | succ k => dsimp only [splitLevels]; split_ifs <;> norm_num [Fin.sum_univ_four]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ, splitLevels]

theorem parentFour_rows :
    (fun i j ↦ parentFour (i,j)) =
      ![![1 / 10,1 / 10,1 / 10,0],![1 / 10,1 / 10,1 / 10,0],
        ![1 / 10,1 / 10,1 / 10,0],![0,0,0,0]] := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [parentFour]

/-- The alternating bank is a prefix of the single primitive block
program begun at zero, not an assigned matrix at the learning cut. -/
theorem split_program_cycles (α : ℚ) (hα : 0 ≤ α) (n : ℕ) :
    blockBank (parameters α hα) splitLevels splitDurations 0 (2*n+1) =
      fun ij ↦ ((splitCycle 1 (9 / 10) (1 / 5) splitDose)^[n]
        (fun i j ↦ parentFour (i,j))) ij.1 ij.2 := by
  induction n with
  | zero => simpa [blockBank,splitLevels,splitDurations] using parent_four_acquired α hα
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
    rw [blockBank,blockBank]
    rw [ih,Function.iterate_succ_apply']
    have hfirst : splitLevels (2*n+1) = ![1 / 5,1 / 5,0,0] := by
      simp [splitLevels]
    have hsecond : splitLevels (2*n+1+1) = ![0,0,1 / 5,1 / 5] := by
      simp [splitLevels, Nat.add_mod]
    rw [hfirst,hsecond]
    ext ⟨i,j⟩
    simp only [heldBank,parameters,splitDurations,Rat.cast_one]
    rfl

def splitComparison (n : ℕ) : RelationBank 4 := fun ij ↦
  splitBank (9 / 10) (1 / 5) (1 / 10) ((99 / 100)^45) ((99 / 100)^2) n ij.1 ij.2

theorem split_program_bank (α : ℚ) (hα : 0 ≤ α) (n : ℕ) :
    blockBank (parameters α hα) splitLevels splitDurations 0 (2*n+1) = splitComparison n := by
  obtain ⟨hr,hs,_⟩ := result_10_15_clause_7 1 splitDose (by simp [splitDose])
  rw [split_program_cycles,parentFour_rows]
  have hh := splitCycle_iterate (by norm_num : (1 / 5 : ℝ) ≠ 0)
    (by norm_num : (1-(9 / 10 : ℝ))*(2*(1 / 5)^2)+(9 / 10)*(1 / 5) ≠ 0) hr hs (1 / 10) n
  rw [hh]
  rfl

def parentGroup : Fin 6 → ℝ := ![1 / 5,1 / 5,1 / 5,0,0,0]
def singletonOne (s : ℝ) : Fin 6 → ℝ := ![0,0,0,s,0,0]
def singletonTwo (s : ℝ) : Fin 6 → ℝ := ![0,0,0,0,s,0]
def singletonLimit (s : ℝ) : ℝ := 9*s/(9+s)

def cleanupOne : RelationBank 6 := fun ij ↦
  if ij.1 < 3 ∧ ij.2 < 3 then 3 / 16 else
    if (ij.1 = 3 ∨ ij.1 = 4) ∧ (ij.2 = 3 ∨ ij.2 = 4) then 1 / 10 else 0

def cleanupTwo (s : ℝ) : RelationBank 6 := fun ij ↦
  if ij.1 < 3 ∧ ij.2 < 3 then 3 / 16 else
    if ij = (3,3) then singletonLimit s else if ij = (4,4) then 1 / 10 else 0

def cleanupIdeal (s : ℝ) : RelationBank 6 := fun ij ↦
  if ij.1 < 3 ∧ ij.2 < 3 then 3 / 16 else
    if ij = (3,3) ∨ ij = (4,4) then singletonLimit s else 0

theorem cleanup_first_limit : heldLimit parentGroup parentFive = cleanupOne := by
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [heldLimit,parentGroup,parentFive,cleanupOne,Fin.sum_univ_succ]

theorem cleanup_second_limit {s : ℝ} (hs : 0 < s) :
    heldLimit (singletonOne s) cleanupOne = cleanupTwo s := by
  have hden : (1 / 10 : ℝ)*s^2+9 / 10*s ≠ 0 := by positivity
  have hden' : (9 : ℝ)+s ≠ 0 := by positivity
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [heldLimit,singletonOne,cleanupOne,cleanupTwo,Fin.sum_univ_succ,
      hs.ne',singletonLimit]
  all_goals (field_simp; ring)

theorem cleanup_third_limit {s : ℝ} (hs : 0 < s) :
    heldLimit (singletonTwo s) (cleanupTwo s) = cleanupIdeal s := by
  have hden : (1 / 10 : ℝ)*s^2+9 / 10*s ≠ 0 := by positivity
  have hden' : (9 : ℝ)+s ≠ 0 := by positivity
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [heldLimit,singletonTwo,cleanupTwo,cleanupIdeal,Fin.sum_univ_succ,
      hs.ne',singletonLimit]
  all_goals (field_simp; ring)

def cleanupBank (P : Parameters) (s T : ℝ) : RelationBank 6 :=
  heldBank P (singletonTwo s)
    (heldBank P (singletonOne s) (heldBank P parentGroup parentFive T) T) T

/-- All three cleanup blocks have finite durations tending together
to infinity. Every intermediate row is carried into the next full-II
map, including the old B subbank and the inactive parent columns. -/
theorem cleanupBank_limit (P : Parameters) {s : ℝ} (hs : 0 < s) :
    Tendsto (cleanupBank P s) atTop (𝓝 (cleanupIdeal s)) := by
  have h1 := heldBank_limit P parentGroup
    (by intro i; fin_cases i <;> norm_num [parentGroup])
    (by norm_num [parentGroup, Fin.sum_univ_succ])
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ parentFive) atTop (𝓝 parentFive))
  rw [cleanup_first_limit] at h1
  have h2 := heldBank_limit P (singletonOne s)
    (by intro i; fin_cases i <;> simp [singletonOne,hs.le])
    (by simpa [singletonOne,Fin.sum_univ_succ] using sq_pos_of_pos hs) h1
  rw [cleanup_second_limit hs] at h2
  have h3 := heldBank_limit P (singletonTwo s)
    (by intro i; fin_cases i <;> simp [singletonTwo,hs.le])
    (by simpa [singletonTwo,Fin.sum_univ_succ] using sq_pos_of_pos hs) h2
  rw [cleanup_third_limit hs] at h3
  exact h3

theorem cleanupIdeal_distance {s : ℝ} (hs : 0 < s) :
    ‖cleanupIdeal s - twoGroupBank (M := 3) (L := 3) (3 / 16) 0‖ ≤ s := by
  have hv : 0 ≤ singletonLimit s := by unfold singletonLimit; positivity
  have hvs : singletonLimit s ≤ s := by
    unfold singletonLimit
    apply (div_le_iff₀ (by linarith : 0 < 9+s)).mpr
    nlinarith
  apply (pi_norm_le_iff_of_nonneg hs.le).mpr
  intro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [cleanupIdeal,twoGroupBank,Fin.addCases,abs_of_nonneg hv] <;>
      first | exact hvs | exact hs.le

theorem finite_cleanup (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∃ s T : ℝ, 0 < s ∧ s ≤ 1 / 100 ∧ 0 < T ∧
      ‖cleanupBank P s T - twoGroupBank (M := 3) (L := 3) (3 / 16) 0‖ < ε := by
  let s := min (1 / 100) (ε/4)
  have hs : 0 < s := lt_min (by norm_num) (by linarith)
  have hse : s ≤ ε/4 := min_le_right _ _
  have hev := (cleanupBank_limit P hs).eventually
    (Metric.ball_mem_nhds _ (show 0 < ε/2 by linarith))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hev
  let T' := max T 0+1
  have ht : T ≤ T' := by dsimp [T']; linarith [le_max_left T 0]
  have hdist := hT T' ht
  change dist (cleanupBank P s T') (cleanupIdeal s) < ε/2 at hdist
  rw [dist_eq_norm] at hdist
  refine ⟨s,T',hs,min_le_left _ _,by dsimp [T']; positivity,?_⟩
  have htri := dist_triangle (cleanupBank P s T') (cleanupIdeal s)
    (twoGroupBank (M := 3) (L := 3) (3 / 16) 0)
  simp only [dist_eq_norm] at htri
  have hclose := cleanupIdeal_distance hs
  linarith

def childGroup : Fin 6 → ℝ := ![0,0,0,1 / 5,1 / 5,1 / 5]

theorem weak_child_acquired (α : ℚ) (hα : 0 ≤ α) :
    heldBank (parameters α hα) childGroup (twoGroupBank (M := 3) (L := 3) (3 / 16) 0)
      weakChildDose = twoGroupBank (M := 3) (L := 3) (3 / 16) (3 / 50) := by
  have he : Real.exp (-(24 / 125*weakChildDose)) = 17 / 25 := by
    rw [show -(24 / 125*weakChildDose) = -Real.log (25 / 17) by
      dsimp [weakChildDose]; ring, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [heldBank,AstraCarried.coholdRow,parameters,childGroup,twoGroupBank,
      Fin.addCases,Fin.sum_univ_succ,he]

theorem strong_child_acquired (α : ℚ) (hα : 0 ≤ α) :
    heldBank (parameters α hα) childGroup (twoGroupBank (M := 3) (L := 3) (3 / 16) (3 / 50))
      childIncrement = twoGroupBank (M := 3) (L := 3) (3 / 16) (1 / 10) := by
  have he : Real.exp (-(24 / 125*childIncrement)) = 35 / 51 := by
    rw [show -(24 / 125*childIncrement) = -Real.log (51 / 35) by
      dsimp [childIncrement]; ring, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [heldBank,AstraCarried.coholdRow,parameters,childGroup,twoGroupBank,
      Fin.addCases,Fin.sum_univ_succ,he]

def coordinatedLevels (s : ℝ) : ℕ → Fin 6 → ℝ
  | 0 => ![1 / 5,1 / 5,1 / 5,1 / 5,1 / 5,0]
  | 1 => parentGroup
  | 2 => singletonOne s
  | 3 => singletonTwo s
  | _ => childGroup

def coordinatedDurations (T : ℝ) : ℕ → ℝ
  | 0 => parentFiveDose
  | 1 | 2 | 3 => T
  | 4 => weakChildDose
  | _ => childIncrement

theorem coordinated_program_admissible {s T : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 100)
    (hT : 0 < T) :
    (∀ k i, 0 ≤ coordinatedLevels s k i) ∧ (∀ k, 0 ≤ coordinatedDurations T k) ∧
    (∀ k < 6, 0 < ∑ i, coordinatedLevels s k i ^ 2) ∧
    (∀ i, (∑ k : Fin 6, coordinatedLevels s k i) ≤ 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k i
    rcases k with _ | _ | _ | _ | k <;> fin_cases i <;>
      simp [coordinatedLevels,parentGroup,singletonOne,singletonTwo,childGroup,hs.le]
  · intro k
    rcases k with _ | _ | _ | _ | _ | k <;>
      simp only [coordinatedDurations]
    all_goals first | exact hT.le | exact source_doses_positive.2.1.le |
      exact source_doses_positive.2.2.2.1.le | exact source_doses_positive.2.2.2.2.le
  · intro k hk
    interval_cases k <;>
      norm_num [coordinatedLevels,parentGroup,singletonOne,singletonTwo,childGroup,
        Fin.sum_univ_succ,sq_pos_of_pos hs]
  · intro i
    fin_cases i <;>
      norm_num [coordinatedLevels,parentGroup,singletonOne,singletonTwo,childGroup,
        Fin.sum_univ_succ] <;> linarith

theorem coordinated_program_banks (α : ℚ) (hα : 0 ≤ α) (s T : ℝ) :
    blockBank (parameters α hα) (coordinatedLevels s) (coordinatedDurations T) 0 1 =
        parentFive ∧
    blockBank (parameters α hα) (coordinatedLevels s) (coordinatedDurations T) 0 5 =
        heldBank (parameters α hα) childGroup (cleanupBank (parameters α hα) s T)
          weakChildDose ∧
    blockBank (parameters α hα) (coordinatedLevels s) (coordinatedDurations T) 0 6 =
        heldBank (parameters α hα) childGroup
          (heldBank (parameters α hα) childGroup (cleanupBank (parameters α hα) s T)
            weakChildDose) childIncrement := by
  simp only [blockBank,coordinatedLevels,coordinatedDurations,parent_five_acquired,
    cleanupBank,and_self]

/-- The weak and strong embedded child banks are consecutive prefixes
of one finite full-writer history. The inherited B bank is reduced by
finite singleton experience, never replaced by a chosen matrix. -/
theorem coordinated_banks_finite (α : ℚ) (hα : 0 ≤ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ s T : ℝ, 0 < s ∧ s ≤ 1 / 100 ∧ 0 < T ∧
      ‖blockBank (parameters α hα) (coordinatedLevels s) (coordinatedDurations T) 0 5 -
        twoGroupBank (M := 3) (L := 3) (3 / 16) (3 / 50)‖ < ε ∧
      ‖blockBank (parameters α hα) (coordinatedLevels s) (coordinatedDurations T) 0 6 -
        twoGroupBank (M := 3) (L := 3) (3 / 16) (1 / 10)‖ < ε := by
  let P := parameters α hα
  let W := twoGroupBank (M := 3) (L := 3) (3 / 16) 0
  let f := fun V ↦ heldBank P childGroup V weakChildDose
  let g := fun V ↦ heldBank P childGroup (f V) childIncrement
  have hf : Continuous f := heldBank_continuous_start P childGroup weakChildDose
  have hg : Continuous g := (heldBank_continuous_start P childGroup childIncrement).comp hf
  have hev : ∀ᶠ V in 𝓝 W, dist (f V) (f W) < ε ∧ dist (g V) (g W) < ε :=
    (hf.continuousAt.eventually (Metric.ball_mem_nhds _ hε)).and
      (hg.continuousAt.eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hev
  obtain ⟨s,T,hs,hs1,hT,hclose⟩ := finite_cleanup P hδ
  have hh := hball (show cleanupBank P s T ∈ Metric.ball W δ by
    simpa only [Metric.mem_ball,dist_eq_norm] using hclose)
  refine ⟨s,T,hs,hs1,hT,?_⟩
  rw [(coordinated_program_banks α hα s T).2.1,
    (coordinated_program_banks α hα s T).2.2]
  have hwf : f W = twoGroupBank (M := 3) (L := 3) (3 / 16) (3 / 50) :=
    weak_child_acquired α hα
  have hwg : g W = twoGroupBank (M := 3) (L := 3) (3 / 16) (1 / 10) := by
    dsimp only [g]
    rw [hwf]
    exact strong_child_acquired α hα
  simp only [Set.mem_ofPred_eq] at hh
  rw [hwf,hwg,dist_eq_norm,dist_eq_norm] at hh
  exact hh

def shedIdeal : RelationBank 4 := fun ij ↦
  if ij.1 < 2 ∧ ij.2 < 2 then 9 / 47 else if ij = (2,2) then 1 / 10 else 0

def fourIdeal (h : Fin 5) : RelationBank 4 :=
  if h = 0 then parentFour else if h = 1 then shedIdeal else
    if h = 4 then splitComparison 4 else twoGroupBank (M := 3) (L := 1) (3 / 16) 0

def fourCue (v : Fin 4) : Fin 4 := ![1,2,0,3] v

def fourHit (h : Fin 5) (v : Fin 4) : Finset (Fin 4) :=
  if v = 0 then {0} else if v = 1 then
    (if h = 4 then {3} else if h = 1 then ∅ else {0})
  else if v = 2 then (if h = 1 ∨ h = 4 then {1} else {1,2})
  else if h = 4 then {2} else ∅

def fourMiss (h : Fin 5) (v : Fin 4) : Finset (Fin 4) :=
  if v = 0 then {3} else if v = 1 then
    (if h = 4 then {0} else if h = 1 then {0,3} else {3})
  else if v = 2 then (if h = 1 ∨ h = 4 then {2,3} else {3})
  else if h = 4 then {0,1} else {0,1,2}

set_option maxHeartbeats 2000000 in
-- The finite exact rational split matrix has large powers in its entries.
/-- Complete-pool margins for initial formation, shedding, no loss,
restoration and the four-cycle split, including both whole-cue returns.
The probe's features and physical read drive are identical at every history. -/
theorem four_start_margins (h : Fin 5) (v : Fin 4) (i : Fin 4) :
    (i ∈ fourHit h v → (1 / 25 : ℝ) < heldTarget (fourIdeal h)
      (cueActivity {fourCue v} (1 / 20)) (cueActivity {fourCue v} (1 / 5)) i) ∧
    (i ∈ fourMiss h v → heldSurplus (fourIdeal h)
      (cueActivity {fourCue v} (1 / 20)) (cueActivity {fourCue v} (1 / 5)) i < 0) ∧
    (i ∈ fourHit h v ∪ fourMiss h v → cueActivity {fourCue v} (1 / 5) i = 0) := by
  fin_cases h <;> fin_cases v <;> fin_cases i <;>
    norm_num [fourHit,fourMiss,fourCue,fourIdeal,parentFour,shedIdeal,
      splitComparison,splitBank,twoGroupBank,Fin.addCases,cueActivity,heldTarget,
      heldSurplus,normalizedTarget,pool,Fin.sum_univ_four]

set_option maxHeartbeats 1200000 in
-- Every entry of five full matrices is evaluated, including the rational powers.
theorem four_ideal_bound (h : Fin 5) : ‖fourIdeal h‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro ⟨i,j⟩
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [fourIdeal,parentFour,shedIdeal,splitComparison,splitBank,twoGroupBank,Fin.addCases]

def fourLength (h : Fin 5) : ℕ := if h = 0 then 1 else if h = 3 then 3 else
  if h = 4 then 9 else 2

def fourLevels (h : Fin 5) (k : ℕ) : Fin 4 → ℝ :=
  if h = 4 then splitLevels k else if k = 0 then ![1 / 5,1 / 5,1 / 5,0] else
    if k = 1 ∧ (h = 1 ∨ h = 3) then ![1 / 5,1 / 5,0,0] else ![1 / 5,1 / 5,1 / 5,0]

def fourDurations (h : Fin 5) (T : ℝ) (k : ℕ) : ℝ :=
  if h = 4 then splitDurations k else if k = 0 then parentFourDose else T

theorem four_program_admissible (h : Fin 5) {T : ℝ} (hT : 0 ≤ T) :
    (∀ k i, 0 ≤ fourLevels h k i) ∧ (∀ k, 0 ≤ fourDurations h T k) ∧
    (∀ k < fourLength h, 0 < ∑ i, fourLevels h k i ^ 2) ∧
    (∀ i, (∑ k : Fin (fourLength h), fourLevels h k i) ≤ 1) := by
  by_cases hh : h = 4
  · subst h
    simpa [fourLength,fourLevels,fourDurations] using
      ⟨split_program_admissible.1,split_program_admissible.2.1,
        fun k (_ : k < 9) ↦ split_program_admissible.2.2.1 k,
        split_program_admissible.2.2.2⟩
  · refine ⟨?_,?_,?_,?_⟩
    · intro k i
      simp only [fourLevels,ite_eq_right hh]
      split_ifs <;> fin_cases i <;> norm_num
    · intro k
      simp only [fourDurations,ite_eq_right hh]
      split_ifs
      · exact source_doses_positive.1.le
      · exact hT
    · intro k hk
      simp only [fourLevels,ite_eq_right hh]
      split_ifs <;> norm_num [Fin.sum_univ_four]
    · intro i
      have hlev (k : ℕ) : fourLevels h k i ≤ (1 / 5 : ℝ) := by
        simp only [fourLevels,ite_eq_right hh]
        split_ifs <;> fin_cases i <;> norm_num
      have hlen : fourLength h ≤ 3 := by
        unfold fourLength
        split_ifs <;> omega
      have hlenR : (fourLength h : ℝ) ≤ 3 := by exact_mod_cast hlen
      calc
        _ ≤ ∑ _ : Fin (fourLength h), (1 / 5 : ℝ) :=
          Finset.sum_le_sum (fun k _ ↦ hlev k)
        _ = (fourLength h : ℝ)*(1 / 5) := by simp
        _ ≤ 1 := by linarith

def fourProgram (h : Fin 5) (T : ℝ) (hT : 0 ≤ T) : BlockProgram 4 where
  length := fourLength h
  level := fourLevels h
  duration := fourDurations h T
  nonnegative := (four_program_admissible h hT).1
  durations_nonnegative := (four_program_admissible h hT).2.1
  nonempty := (four_program_admissible h hT).2.2.1
  budget := (four_program_admissible h hT).2.2.2

theorem four_full_limits :
    heldLimit ![1 / 5,1 / 5,0,0] parentFour = shedIdeal ∧
    heldLimit ![1 / 5,1 / 5,1 / 5,0] parentFour =
      twoGroupBank (M := 3) (L := 1) (3 / 16) 0 ∧
    heldLimit ![1 / 5,1 / 5,1 / 5,0] shedIdeal =
      twoGroupBank (M := 3) (L := 1) (3 / 16) 0 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    ext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [heldLimit,parentFour,shedIdeal,twoGroupBank,Fin.addCases,Fin.sum_univ_four]

/-- Every comparison bank is the limit of the specified finite
history from plain zero. Restoration is the third carried block; the
split uses the exact four-cycle history, with its signed prediction links. -/
theorem four_program_limit (α : ℚ) (hα : 0 ≤ α) (h : Fin 5) :
    Tendsto (fun T ↦ blockBank (parameters α hα) (fourLevels h) (fourDurations h T) 0
      (fourLength h)) atTop (𝓝 (fourIdeal h)) := by
  let P := parameters α hα
  have hp := heldBank_limit P ![1 / 5,1 / 5,0,0]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_four])
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ parentFour) atTop (𝓝 parentFour))
  rw [four_full_limits.1] at hp
  have hn := heldBank_limit P ![1 / 5,1 / 5,1 / 5,0]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_four])
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ parentFour) atTop (𝓝 parentFour))
  rw [four_full_limits.2.1] at hn
  have hr := heldBank_limit P ![1 / 5,1 / 5,1 / 5,0]
    (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_four]) hp
  rw [four_full_limits.2.2] at hr
  have hparent := parent_four_acquired α hα
  simp only [one_div] at hparent
  fin_cases h
  · simp [fourLength,fourLevels,fourDurations,blockBank,hparent,fourIdeal]
  · simpa [fourLength,fourLevels,fourDurations,blockBank,hparent,fourIdeal,P]
      using hp
  · simpa [fourLength,fourLevels,fourDurations,blockBank,hparent,fourIdeal,P]
      using hn
  · simpa [fourLength,fourLevels,fourDurations,blockBank,hparent,fourIdeal,P]
      using hr
  · have he : ∀ T : ℝ, blockBank P (fourLevels 4) (fourDurations 4 T) 0 (fourLength 4) =
        splitComparison 4 := by
      intro T
      have hl : fourLevels 4 = splitLevels := by funext k; simp [fourLevels]
      have hd : fourDurations 4 T = splitDurations := by funext k; simp [fourDurations]
      rw [hl,hd,show fourLength 4 = 9 by norm_num [fourLength]]
      exact split_program_bank α hα 4
    dsimp only [P] at he
    simp_rw [show (⟨4,by decide⟩ : Fin 5) = 4 from rfl,he]
    simp [fourIdeal]

theorem four_banks_finite (α : ℚ) (hα : 0 ≤ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ h : Fin 5,
      ‖blockBank (parameters α hα) (fourLevels h) (fourDurations h T) 0 (fourLength h)-
        fourIdeal h‖ < ε := by
  have hev : ∀ᶠ T in atTop, ∀ h : Fin 5,
      dist (blockBank (parameters α hα) (fourLevels h) (fourDurations h T) 0 (fourLength h))
        (fourIdeal h) < ε := Filter.eventually_all.mpr fun h ↦
          (four_program_limit α hα h).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hev
  refine ⟨max T 0+1,by positivity,?_⟩
  intro h
  simpa only [dist_eq_norm] using hT (max T 0+1) (by linarith [le_max_left T 0]) h

/-- A single rational awareness bar, deadline and strict clearance serve
all twenty before/after and return reads. The printed bar/deadline
identity is retained, and each feature moves throughout the aperture. -/
theorem four_short_reads :
    ∃ (α : ℚ) (hα : 0 < α) (H η : ℝ), 0 < H ∧ 0 < η ∧ 4*η < (α : ℝ) ∧
      (α : ℝ) = (1 / 25)*(1-Real.exp (-H)) ∧
      ∀ h : Fin 5, ∀ v : Fin 4,
        (∀ i ∈ fourHit h v, (α : ℝ)+4*η ≤
          idealActivity (parameters α hα.le) (fourIdeal h)
            (cueActivity {fourCue v} (1 / 20)) (cueActivity_nonnegative _ (by norm_num))
            (cueActivity {fourCue v} (1 / 5)) (cueActivity_nonnegative _ (by norm_num)) H i) ∧
        (∀ t ∈ Icc 0 H, ∀ i ∈ fourMiss h v,
          idealActivity (parameters α hα.le) (fourIdeal h)
            (cueActivity {fourCue v} (1 / 20)) (cueActivity_nonnegative _ (by norm_num))
            (cueActivity {fourCue v} (1 / 5))
              (cueActivity_nonnegative _ (by norm_num)) t i = 0) := by
  let P₀ := parameters 0 le_rfl
  let a := fun v ↦ cueActivity {fourCue v} (1 / 5)
  let U := fun v ↦ cueActivity {fourCue v} (1 / 20)
  have hp (j : Fin 5 × Fin 4) := short_read_activity P₀ (fourIdeal j.1) (U j.2)
    (cueActivity_nonnegative _ (by norm_num)) (a j.2) (cueActivity_nonnegative _ (by norm_num))
    (fourHit j.1 j.2) (fourMiss j.1 j.2) (by norm_num : (0 : ℝ) ≤ 1 / 25)
    (fun i hi ↦ (four_start_margins j.1 j.2 i).1 hi)
    (fun i hi ↦ (four_start_margins j.1 j.2 i).2.1 hi)
    (fun i hi ↦ (four_start_margins j.1 j.2 i).2.2 hi)
  choose H₀ hH₀ hread using hp
  obtain ⟨T,hT,hTH⟩ := finite_positive_min H₀ hH₀
  obtain ⟨α,hα,hαreq,H,hH,hHT,hbar⟩ := small_rational_bar (by norm_num : (0 : ℝ) < 1 / 25) hT
  have hαR : (0 : ℝ) < α := by exact_mod_cast hα
  have hHH (j : Fin 5 × Fin 4) : H ≤ H₀ j := hHT.le.trans (hTH j)
  let gap := fun j : (Fin 5 × Fin 4) × Fin 4 ↦
    if j.2 ∈ fourHit j.1.1 j.1.2 then
      ((1 / 25+heldTarget (fourIdeal j.1.1) (U j.1.2) (a j.1.2) j.2)/2-
        1 / 25)*(1-Real.exp (-H)) else (α : ℝ)
  have hgap (j : (Fin 5 × Fin 4) × Fin 4) : 0 < gap j := by
    dsimp only [gap]
    split_ifs with hi
    · have hh := (four_start_margins j.1.1 j.1.2 j.2).1 hi
      have he : 0 < 1-Real.exp (-H) := by
        linarith [Real.exp_lt_one_iff.mpr (show -H < 0 by linarith)]
      apply mul_pos _ he
      dsimp [U,a]
      linarith
    · exact hαR
  obtain ⟨δ,hδ,hδgap⟩ := finite_positive_min gap hgap
  let η := min δ (α : ℝ)/8
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : 4*η ≤ δ := by dsimp [η]; linarith [min_le_left δ (α : ℝ)]
  have hηα : 4*η < (α : ℝ) := by dsimp [η]; linarith [min_le_right δ (α : ℝ)]
  refine ⟨α,hα,H,η,hH,hη,hηα,hbar,?_⟩
  intro h v
  have he (t : ℝ) (ht : 0 ≤ t) := idealActivity_parameters_congr
    (parameters α hα.le) P₀ (by rfl) (fourIdeal h) (U v)
    (cueActivity_nonnegative _ (by norm_num)) (a v)
    (cueActivity_nonnegative _ (by norm_num)) ht
  constructor
  · intro i hi
    rw [he H hH.le]
    have hlow := (hread (h,v) H ⟨hH.le,hHH (h,v)⟩).1 i hi
    have hbudget := hηδ.trans (hδgap ((h,v),i))
    simp only [gap,ite_eq_left hi] at hbudget
    have hbar' := hbar
    change (α : ℝ) = 1 / 25*(1-Real.exp (-H)) at hbar'
    have hν : (P₀.ν : ℝ) = 1 := by norm_num [P₀,parameters]
    rw [hν] at hlow
    simp only [neg_mul,one_mul] at hlow
    dsimp only [a,U] at hlow hbudget
    nlinarith
  · intro t ht i hi
    rw [he t ht.1]
    exact (hread (h,v) t ⟨ht.1,ht.2.trans (hHH (h,v))⟩).2 i hi

def fourLaunch : ℝ := launchDuration 1 (9 / 10) (1 / 5)

def fourProbe (U : Fin 4 → ℝ) (hU : ∀ v, 0 < U v) (v : Fin 4) : Calendar 4 :=
  Calendar.pulseThen (cueActivity {fourCue v} (U v)) (cueActivity {fourCue v} (1 / 20))
    (cueActivity_nonnegative _ (hU v).le) (cueActivity_nonnegative _ (by norm_num)) fourLaunch

def fourSpec (H : ℝ) (h : Fin 5) (v : Fin 4) : ReadSpec 4 where
  hit := fourHit h v
  miss := fourMiss h v
  retain := ∅
  holdFrom := H

/-- Actual paid split, shedding, no-loss, restoration and no-second-whole
reads. The same four physical probe calendars, awareness bar and deadline
are reused across all five histories, with one positive gain and original
noise amplitude. Each history is the carried full-writer program from zero. -/
theorem four_native {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (α : ℚ) (hα : 0 < α) (H : ℝ≥0), fourLaunch < (H : ℝ) ∧
      (α : ℝ) = (1 / 25)*(1-Real.exp (-((H : ℝ)-fourLaunch))) ∧
      ∃ (T : ℝ) (hT : 0 < T) (U : Fin 4 → ℝ) (hU : ∀ v, 0 < U v),
        NativeBattery (Ω := Ω) (parameters α hα.le)
          (fun j : Fin 5 × Fin 4 ↦ fourProgram j.1 T hT.le)
          (fun j ↦ fourProbe U hU j.2) (fun j ↦ fourSpec H j.1 j.2) H α ε := by
  obtain ⟨α,hα,L,η,hL,hη,hηα,hbar,hread⟩ := four_short_reads
  let P := parameters α hα.le
  have hτ : 0 < fourLaunch :=
    (launchDuration_properties (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) < 9 / 10)).1
  let H : ℝ≥0 := ⟨fourLaunch+L,by positivity⟩
  have hHL : (H : ℝ)-fourLaunch = L := by
    change fourLaunch+L-fourLaunch = L
    ring
  have hp (v : Fin 4) := pulse_read_close P {fourCue v}
    (by simp : 0 < ({fourCue v} : Finset (Fin 4)).card)
    (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) ≤ 1)
    (by norm_num : (1 / 5 : ℝ) < 1/({fourCue v} : Finset (Fin 4)).card-1 / 10)
    (cueActivity {fourCue v} (1 / 20)) (cueActivity_nonnegative _ (by norm_num))
    1 zero_le_one (X := 1) zero_le_one (show 0 < η/2 by linarith) (⟨L,hL.le⟩ : ℝ≥0)
  choose δ hδ U hU hclose using hp
  obtain ⟨δ₀,hδ₀,hδv⟩ := finite_positive_min δ hδ
  obtain ⟨T,hT,hbanks⟩ := four_banks_finite α hα.le hδ₀
  refine ⟨α,hα,H,by dsimp [H]; linarith,by rw [hHL]; exact hbar,T,hT,U,hU,?_⟩
  apply native_battery_of_margins P (by rfl) _ _ _ H (by change (0 : ℝ) < fourLaunch+L; linarith)
    hη hε hε1
  intro j r hr
  let h := j.1
  let v := j.2
  let W := blockBank P (fourLevels h) (fourDurations h T) 0 (fourLength h)
  have hW : ‖W-fourIdeal h‖ ≤ δ v := (hbanks h).le.trans (hδv v)
  have hc := hclose v (fourIdeal h) (four_ideal_bound h) W hW r hr
  have hτv : launchDuration P.ν (1/({fourCue v} : Finset (Fin 4)).card-1 / 10) (1 / 5) =
      fourLaunch := by norm_num [P,parameters,fourLaunch]
  dsimp only at hc
  rw [hτv] at hc
  have hmind : P.withGain 1 (by norm_num) = P := rfl
  change (fourSpec H h v).margin H α η (referencePath (fourProbe U hU v) P
    ⟨blankState (blockBank (P.withGain 1 (by norm_num))
      (fourLevels h) (fourDurations h T) 0 (fourLength h)) r,
      blankState_physical _ r (fun i ↦ (hr i).1)⟩ H)
  rw [hmind]
  apply pulse_reference_margins P {fourCue v} (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (hU v).le hτ.le hη.le (by linarith) (cueActivity {fourCue v} (1 / 20))
    (cueActivity_nonnegative _ (by norm_num)) W (fourIdeal h) r (fun i ↦ (hr i).1) H
    (by dsimp [H]; linarith) (fourSpec H h v) (by dsimp [fourSpec,H]; linarith)
  · intro i hi
    have hz := (four_start_margins h v i).2.2 (Finset.mem_union_right _ hi)
    intro hc
    have hi' : i = fourCue v := Finset.mem_singleton.mp hc
    simp [cueActivity,hi'] at hz
  · rw [hHL]
    intro i hi
    have hh := (hread h v).1 i hi
    linarith
  · rw [hHL]
    intro t ht i hi
    rw [(hread h v).2 t ht i hi]
    linarith
  · intro t ht htime i hi
    exact False.elim (Finset.notMem_empty i hi)
  · exact hc.1
  · rw [hHL]
    exact hc.2


theorem right_group_system_ode {M L : ℕ} (P : Parameters) (w : ℝ) {v : ℝ} (hv : 0 ≤ v)
    {x : Fin L → ℝ → ℝ}
    (hx : SymSystemSolution P.ν 0 v (17 / 1000) (1 / 10) x) (h0 : ∀ i, 0 ≤ x i 0) :
    let y := fun t ↦ rightActivity (M := M) (fun i ↦ x i t)
    ContinuousOn y (Ici 0) ∧ (∀ t, 0 ≤ t → ∀ i, 0 ≤ y t i) ∧
    (∀ t, 0 < t → ∀ i, HasDerivAt (fun s ↦ y s i)
      ((P.ν : ℝ)*(heldTarget (twoGroupBank w v) 0 (y t) i-y t i)) t) := by
  intro y
  have hν : (0 : ℝ) ≤ P.ν := by exact_mod_cast P.ν_pos.le
  have hnn := sym_system_nonneg hν hx h0
  refine ⟨rightActivity_continuous (continuousOn_pi.mpr hx.continuous),
    fun t ht ↦ rightActivity_nonnegative (fun i ↦ hnn i t ht), ?_⟩
  intro t ht i
  have he := right_target (M := M) w v hv (fun i ↦ x i t) (fun i ↦ hnn i t ht.le)
  have htgt (j : Fin (M + L)) : heldTarget (twoGroupBank w v) 0 (y t) j =
      rightActivity (fun _ ↦ symTarget L 0 v (17 / 1000) (1 / 10) (∑ k, x k t)) j := by
    simpa only [symTarget,zero_add] using congrFun he j
  rw [htgt]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa only [y,rightActivity,Fin.addCases_left,sub_self,mul_zero]
      using (hasDerivAt_const t (0 : ℝ))
  · simpa only [y,rightActivity,Fin.addCases_right] using hx.inner j t ht

theorem left_ideal {M L : ℕ} (P : Parameters) {w : ℝ} (hw : 0 ≤ w) (v : ℝ)
    {x : Fin M → ℝ → ℝ} (hx : SymSystemSolution P.ν 0 w (17 / 1000) (1 / 10) x)
    (a : Fin M → ℝ) (ha : ∀ i, 0 ≤ a i) (hx0 : ∀ i, x i 0 = a i)
    {t : ℝ} (ht : 0 ≤ t) :
    idealActivity P (twoGroupBank (M := M) (L := L) w v) 0 (fun _ ↦ le_rfl)
      (groupActivity a) (groupActivity_nonnegative ha) t = groupActivity (fun i ↦ x i t) := by
  obtain ⟨hc,hn,hd⟩ := group_system_ode (L := L) P hw v hx (fun i ↦ (hx0 i).symm ▸ ha i)
  exact idealActivity_of_ode P _ _ _ _ _ hc hn (by simp only [hx0]) hd ht

theorem right_ideal {M L : ℕ} (P : Parameters) (w : ℝ) {v : ℝ} (hv : 0 ≤ v)
    {x : Fin L → ℝ → ℝ} (hx : SymSystemSolution P.ν 0 v (17 / 1000) (1 / 10) x)
    (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i) (hx0 : ∀ i, x i 0 = a i)
    {t : ℝ} (ht : 0 ≤ t) :
    idealActivity P (twoGroupBank (M := M) (L := L) w v) 0 (fun _ ↦ le_rfl)
      (rightActivity a) (rightActivity_nonnegative ha) t = rightActivity (fun i ↦ x i t) := by
  obtain ⟨hc,hn,hd⟩ := right_group_system_ode (M := M) P w hv hx
    (fun i ↦ (hx0 i).symm ▸ ha i)
  exact idealActivity_of_ode P _ _ _ _ _ hc hn (by simp only [hx0]) hd ht

/-- Source profiles before the native cue pulse is inserted. A single
late-time bound supplies both recruitment and simultaneous retention;
rejections are bounded on the entire half-line. -/
def LongProfile {N : ℕ} (x : ℝ → Fin N → ℝ) (hit miss : Finset (Fin N)) : Prop :=
  ∃ T η : ℝ, 0 < T ∧ 0 < η ∧ 4*η < 1 / 50 ∧
    (∀ t, T ≤ t → ∀ i ∈ hit, 1 / 50+4*η ≤ x t i) ∧
    (∀ t, 0 ≤ t → ∀ i ∈ miss, x t i+4*η < 1 / 50)

theorem longProfile_of_bounds {N : ℕ} {x : ℝ → Fin N → ℝ} {hit miss : Finset (Fin N)}
    {T b q : ℝ} (hT : 0 < T) (hb : 1 / 50 < b) (hq : q < 1 / 50)
    (good : ∀ t, T ≤ t → ∀ i ∈ hit, b ≤ x t i)
    (bad : ∀ t, 0 ≤ t → ∀ i ∈ miss, x t i ≤ q) : LongProfile x hit miss := by
  let η := min (min ((b-1 / 50)/8) ((1 / 50-q)/8)) (1 / 400)
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have h1 : η ≤ (b-1 / 50)/8 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : η ≤ (1 / 50-q)/8 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : η ≤ 1 / 400 := min_le_right _ _
  refine ⟨T,η,hT,hη,by linarith,?_,?_⟩
  · intro t ht i hi
    linarith [good t ht i hi]
  · intro t ht i hi
    linarith [bad t ht i hi]

theorem left_profile {M L : ℕ} (hM : 0 < M) {w : ℝ} (hw : 0 < w) (v : ℝ)
    (hhigh : (1 / 50 : ℝ) < symRootHigh M 0 w (17 / 1000) (1 / 10))
    (hD1 : symD1 M 0 w (17 / 1000) (1 / 10) < 0)
    (hdisc : 4 * ((M : ℝ) ^ 2 * w) * symD0 M 0 (17 / 1000) (1 / 10) <
      symD1 M 0 w (17 / 1000) (1 / 10) ^ 2)
    (a : Fin M → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hlow : symRootLow M 0 w (17 / 1000) (1 / 10) < (∑ i, a i) / M)
    (hit miss : Finset (Fin (M + L)))
    (hhit : ∀ i ∈ hit, i.val < M) (hmiss : ∀ i ∈ miss, M ≤ i.val) :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (twoGroupBank w v) 0
      (fun _ ↦ le_rfl) (groupActivity a) (groupActivity_nonnegative ha)) hit miss := by
  obtain ⟨x,hx,hx0,T,η,hT,hη,hr⟩ := symmetric_retention hM hw hhigh hD1 hdisc a ha hlow
  have he {t : ℝ} (ht : 0 ≤ t) := left_ideal (L := L)
    (parameters (1 / 50) (by norm_num)) hw.le v
    (by simpa [parameters] using hx) a ha hx0 ht
  apply longProfile_of_bounds (b := 1 / 50+η) (q := 0) hT (by linarith) (by norm_num)
  · intro t ht i hi
    rw [he (by linarith)]
    have hh := hhit i hi
    simpa [groupActivity,Fin.addCases,Fin.castLT,hh] using hr t ht ⟨i,hh⟩
  · intro t ht i hi
    rw [he ht]
    have hh : ¬i.val < M := not_lt.mpr (hmiss i hi)
    simp [groupActivity,Fin.addCases,hh]

theorem right_profile {M L : ℕ} (hL : 0 < L) (w : ℝ) {v : ℝ} (hv : 0 < v)
    (hhigh : (1 / 50 : ℝ) < symRootHigh L 0 v (17 / 1000) (1 / 10))
    (hD1 : symD1 L 0 v (17 / 1000) (1 / 10) < 0)
    (hdisc : 4 * ((L : ℝ) ^ 2 * v) * symD0 L 0 (17 / 1000) (1 / 10) <
      symD1 L 0 v (17 / 1000) (1 / 10) ^ 2)
    (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hlow : symRootLow L 0 v (17 / 1000) (1 / 10) < (∑ i, a i) / L)
    (hit miss : Finset (Fin (M + L)))
    (hhit : ∀ i ∈ hit, M ≤ i.val) (hmiss : ∀ i ∈ miss, i.val < M) :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (twoGroupBank w v) 0
      (fun _ ↦ le_rfl) (rightActivity a) (rightActivity_nonnegative ha)) hit miss := by
  obtain ⟨x,hx,hx0,T,η,hT,hη,hr⟩ := symmetric_retention hL hv hhigh hD1 hdisc a ha hlow
  have he {t : ℝ} (ht : 0 ≤ t) := right_ideal (M := M)
    (parameters (1 / 50) (by norm_num)) w hv.le
    (by simpa [parameters] using hx) a ha hx0 ht
  apply longProfile_of_bounds (b := 1 / 50+η) (q := 0) hT (by linarith) (by norm_num)
  · intro t ht i hi
    rw [he (by linarith)]
    have hh : ¬i.val < M := not_lt.mpr (hhit i hi)
    have hil : i.val-M < L := by omega
    simpa [rightActivity,Fin.addCases,Fin.subNat,Fin.cast,hh] using hr t ht ⟨i.val-M,hil⟩
  · intro t ht i hi
    rw [he ht]
    simp [rightActivity,Fin.addCases,hmiss i hi]



theorem right_outside_profile {M L : ℕ} (hL : 0 < L) (w : ℝ) {v : ℝ} (hv : 0 ≤ v)
    (a : Fin L → ℝ) (ha : ∀ i, 0 ≤ a i) (miss : Finset (Fin (M + L)))
    (hmiss : ∀ i ∈ miss, i.val < M) :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (twoGroupBank w v) 0
      (fun _ ↦ le_rfl) (rightActivity a) (rightActivity_nonnegative ha)) ∅ miss := by
  obtain ⟨x,hx,hx0⟩ := sym_system_exists (ν := (1 : ℝ)) (g := (1 / 10 : ℝ))
    (by norm_num) hL (by norm_num : (0 : ℝ) ≤ 0) hv (by norm_num : (0 : ℝ) < 17 / 1000) a ha
  apply longProfile_of_bounds (T := 1) (b := 1) (q := 0)
    (by norm_num) (by norm_num) (by norm_num)
  · simp
  · intro t ht i hi
    rw [right_ideal _ w hv (by simpa [parameters] using hx) a ha hx0 ht]
    simp [rightActivity,Fin.addCases,hmiss i hi]

theorem weak_decay_general (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i ≤ 1 / 25) :
    let x := fun i t ↦ a i*Real.exp (-t)
    SymSystemSolution 1 0 (3 / 50) (17 / 1000) (1 / 10) x ∧ (∀ i, x i 0 = a i) := by
  intro x
  have htarget (t : ℝ) (ht : 0 ≤ t) :
      symTarget 3 0 (3 / 50) (17 / 1000) (1 / 10) (∑ i, x i t) = 0 := by
    apply weak_target_zero (Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (Real.exp_pos _).le)
    change (∑ i, a i*Real.exp (-t)) ≤ 1 / 25
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith))
      (Finset.sum_nonneg fun i _ ↦ ha i)).trans (by simpa using hsum)
  have hd (i : Fin 3) (t : ℝ) : HasDerivAt (x i) (-x i t) t := by
    simpa only [x,Pi.neg_apply,id_eq,mul_neg,mul_one] using
      (((hasDerivAt_id t).neg.exp).const_mul (a i))
  refine ⟨⟨fun i ↦ (hd i · |>.continuousAt) |> continuous_iff_continuousAt.mpr
      |>.continuousOn, ?_, ?_⟩, ?_⟩
  · intro i t ht
    simpa only [Nat.cast_ofNat,htarget t ht,zero_sub,one_mul] using (hd i t).hasDerivWithinAt
  · intro i t ht
    simpa only [Nat.cast_ofNat,htarget t ht.le,zero_sub,one_mul] using hd i t
  · simp [x]

theorem right_weak_profile (w : ℝ) (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i ≤ 1 / 25) (miss : Finset (Fin 6))
    (hmiss : ∀ i ∈ miss, 3 ≤ i.val → a ⟨i.val - 3, by omega⟩ = 0) :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num))
      (twoGroupBank (M := 3) (L := 3) w (3 / 50)) 0 (fun _ ↦ le_rfl)
      (rightActivity a) (rightActivity_nonnegative ha)) ∅ miss := by
  obtain ⟨hx,hx0⟩ := weak_decay_general a ha hsum
  apply longProfile_of_bounds (T := 1) (b := 1) (q := 0)
    (by norm_num) (by norm_num) (by norm_num)
  · simp
  · intro t ht i hi
    rw [right_ideal _ w (by norm_num : (0 : ℝ) ≤ 3 / 50)
      (by simpa [parameters] using hx) a ha hx0 ht]
    by_cases hh : i.val < 3
    · simp [rightActivity,Fin.addCases,hh]
    · simp [rightActivity,Fin.addCases,Fin.subNat,Fin.cast,hh,hmiss i hi (by omega)]

theorem right_single_profile (w : ℝ) (seed : Fin 3) (miss : Finset (Fin 6))
    (hmiss : ∀ i ∈ miss, i.val ≠ seed.val + 3) :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num))
      (twoGroupBank (M := 3) (L := 3) w (1 / 10)) 0 (fun _ ↦ le_rfl)
      (rightActivity (fun i ↦ if i = seed then 1 / 50 else 0))
      (rightActivity_nonnegative (by intro i; split_ifs <;> norm_num))) ∅ miss := by
  let a := fun i : Fin 3 ↦ if i = seed then (1 / 50 : ℝ) else 0
  have ha : ∀ i, 0 ≤ a i := by intro i; dsimp [a]; split_ifs <;> norm_num
  obtain ⟨x,hx,hx0⟩ := sym_system_exists (ν := (1 : ℝ)) (g := (1 / 10 : ℝ))
    (by norm_num) (by norm_num : 0 < 3) (by norm_num : (0 : ℝ) ≤ 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) < 17 / 1000) a ha
  apply longProfile_of_bounds (T := 1) (b := 1) (q := 1 / 75)
    (by norm_num) (by norm_num) (by norm_num)
  · simp
  · intro t ht i hi
    rw [right_ideal _ w (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by simpa [parameters] using hx) a ha hx0 ht]
    by_cases hh : i.val < 3
    · norm_num [rightActivity,Fin.addCases,hh]
    · have his : (⟨i.val - 3, by omega⟩ : Fin 3) ≠ seed := by
        intro he
        have hv := congrArg Fin.val he
        have hm := hmiss i hi
        simp only at hv
        omega
      simpa [rightActivity,Fin.addCases,Fin.subNat,Fin.cast,hh] using
        (child_single_seed_low seed hx hx0 t ht ⟨i.val - 3, by omega⟩ his).le

def sixIdeal (h : Fin 3) : RelationBank 6 :=
  if h = 0 then twoGroupBank (M := 5) (L := 1) (1 / 10) 0 else
    twoGroupBank (M := 3) (L := 3) (3 / 16) (if h = 1 then 3 / 50 else 1 / 10)

def sixCue (v : Fin 6) : Finset (Fin 6) := ![{1,2},{3,4},{0},{5},{3},{4}] v

def sixSeed (v : Fin 6) : ℝ := if v = 2 ∨ v = 3 then 1 / 5 else 1 / 50

def sixHit (h : Fin 3) (v : Fin 6) : Finset (Fin 6) :=
  if h = 0 then (if v = 0 ∨ v = 1 ∨ v = 2 then {0,1,2,3,4} else ∅) else
  if v = 0 ∨ v = 2 then {0,1,2} else
  if h = 2 ∧ (v = 1 ∨ v = 3) then {3,4,5} else ∅

def sixMiss (h : Fin 3) (v : Fin 6) : Finset (Fin 6) :=
  if v = 0 ∨ v = 2 then (if h = 0 then {5} else {3,4,5}) else
  if v = 1 then (if h = 0 then {5} else if h = 1 then {0,1,2,5} else {0,1,2}) else
  if v = 3 then (if h = 0 then {0,1,2,3,4} else {0,1,2}) else
  if h = 0 then ∅ else if v = 4 then {0,1,2,4,5} else {0,1,2,3,5}

theorem six_seed_nonnegative (v : Fin 6) : 0 ≤ sixSeed v := by
  unfold sixSeed
  split_ifs <;> norm_num


attribute [local irreducible] idealActivity

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_0_0 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 0) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 0) (sixSeed 0))
        (cueActivity_nonnegative _ (six_seed_nonnegative 0)))
      (sixHit 0 0) (sixMiss 0 0) := by
  let a : Fin 5 → ℝ := ![0,1 / 50,1 / 50,0,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 0) (sixSeed 0) = groupActivity (L := 1) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,groupActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hm := source_recruiting_means 5 (1 / 10) (1 / 125) (by norm_num)
  have hl : symRootLow 5 0 (1 / 10) (17 / 1000) (1 / 10) < (∑ i, a i)/5 := by
    convert hm.1 using 1; norm_num [a,Fin.sum_univ_succ]
  have hh := left_profile (L := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10) (0)
    hm.2 (by norm_num [symD1]) (by norm_num [symD0,symD1]) a ha hl (sixHit 0 0) (sixMiss 0 0)
    (by intro i hi; fin_cases i <;> simp_all [sixHit])
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (groupActivity_nonnegative (L := 1) ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_0_1 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 0) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 1) (sixSeed 1))
        (cueActivity_nonnegative _ (six_seed_nonnegative 1)))
      (sixHit 0 1) (sixMiss 0 1) := by
  let a : Fin 5 → ℝ := ![0,0,0,1 / 50,1 / 50]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 1) (sixSeed 1) = groupActivity (L := 1) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,groupActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hm := source_recruiting_means 5 (1 / 10) (1 / 125) (by norm_num)
  have hl : symRootLow 5 0 (1 / 10) (17 / 1000) (1 / 10) < (∑ i, a i)/5 := by
    convert hm.1 using 1; norm_num [a,Fin.sum_univ_succ]
  have hh := left_profile (L := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10) (0)
    hm.2 (by norm_num [symD1]) (by norm_num [symD0,symD1]) a ha hl (sixHit 0 1) (sixMiss 0 1)
    (by intro i hi; fin_cases i <;> simp_all [sixHit])
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (groupActivity_nonnegative (L := 1) ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_0_2 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 0) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 2) (sixSeed 2))
        (cueActivity_nonnegative _ (six_seed_nonnegative 2)))
      (sixHit 0 2) (sixMiss 0 2) := by
  let a : Fin 5 → ℝ := ![1 / 5,0,0,0,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 2) (sixSeed 2) = groupActivity (L := 1) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,groupActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hm := source_recruiting_means 5 (1 / 10) (1 / 25) (by norm_num)
  have hl : symRootLow 5 0 (1 / 10) (17 / 1000) (1 / 10) < (∑ i, a i)/5 := by
    convert hm.1 using 1; norm_num [a,Fin.sum_univ_succ]
  have hh := left_profile (L := 1) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10) (0)
    hm.2 (by norm_num [symD1]) (by norm_num [symD0,symD1]) a ha hl (sixHit 0 2) (sixMiss 0 2)
    (by intro i hi; fin_cases i <;> simp_all [sixHit])
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (groupActivity_nonnegative (L := 1) ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_0_3 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 0) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 3) (sixSeed 3))
        (cueActivity_nonnegative _ (six_seed_nonnegative 3)))
      (sixHit 0 3) (sixMiss 0 3) := by
  let a : Fin 1 → ℝ := ![1 / 5]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i; norm_num [a]
  have he : cueActivity (sixCue 3) (sixSeed 3) = rightActivity (M := 5) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,rightActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hh := right_outside_profile (M := 5) (by norm_num) (1 / 10)
    (by norm_num : (0 : ℝ) ≤ 0) a ha (sixMiss 0 3)
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (rightActivity_nonnegative ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_0_4 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 0) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 4) (sixSeed 4))
        (cueActivity_nonnegative _ (six_seed_nonnegative 4)))
      (sixHit 0 4) (sixMiss 0 4) := by
  apply longProfile_of_bounds (T := 1) (b := 1) (q := 0)
    (by norm_num) (by norm_num) (by norm_num)
  · simp [sixHit]
  · simp [sixMiss]

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_0_5 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 0) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 5) (sixSeed 5))
        (cueActivity_nonnegative _ (six_seed_nonnegative 5)))
      (sixHit 0 5) (sixMiss 0 5) := by
  apply longProfile_of_bounds (T := 1) (b := 1) (q := 0)
    (by norm_num) (by norm_num) (by norm_num)
  · simp [sixHit]
  · simp [sixMiss]

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_1_0 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 1) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 0) (sixSeed 0))
        (cueActivity_nonnegative _ (six_seed_nonnegative 0)))
      (sixHit 1 0) (sixMiss 1 0) := by
  let a : Fin 3 → ℝ := ![0,1 / 50,1 / 50]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 0) (sixSeed 0) = groupActivity (L := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,groupActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hm := source_recruiting_means 3 (3 / 16) (1 / 75) (by norm_num)
  have hl : symRootLow 3 0 (3 / 16) (17 / 1000) (1 / 10) < (∑ i, a i)/3 := by
    convert hm.1 using 1; norm_num [a,Fin.sum_univ_succ]
  have hh := left_profile (L := 3) (by norm_num) (by norm_num : (0 : ℝ) < 3 / 16) (3 / 50)
    hm.2 (by norm_num [symD1]) (by norm_num [symD0,symD1]) a ha hl (sixHit 1 0) (sixMiss 1 0)
    (by intro i hi; fin_cases i <;> simp_all [sixHit])
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (groupActivity_nonnegative (L := 3) ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_1_1 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 1) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 1) (sixSeed 1))
        (cueActivity_nonnegative _ (six_seed_nonnegative 1)))
      (sixHit 1 1) (sixMiss 1 1) := by
  let a : Fin 3 → ℝ := ![1 / 50,1 / 50,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 1) (sixSeed 1) = rightActivity (M := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,rightActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hh := right_weak_profile (3 / 16) a ha (by norm_num [a,Fin.sum_univ_succ]) (sixMiss 1 1)
    (by intro i hi hge; fin_cases i <;> simp_all [sixMiss,a])
  rw [idealActivity_seed_congr _ _ _ _ _ (rightActivity_nonnegative ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_1_2 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 1) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 2) (sixSeed 2))
        (cueActivity_nonnegative _ (six_seed_nonnegative 2)))
      (sixHit 1 2) (sixMiss 1 2) := by
  let a : Fin 3 → ℝ := ![1 / 5,0,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 2) (sixSeed 2) = groupActivity (L := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,groupActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hm := source_recruiting_means 3 (3 / 16) (1 / 15) (by norm_num)
  have hl : symRootLow 3 0 (3 / 16) (17 / 1000) (1 / 10) < (∑ i, a i)/3 := by
    convert hm.1 using 1; norm_num [a,Fin.sum_univ_succ]
  have hh := left_profile (L := 3) (by norm_num) (by norm_num : (0 : ℝ) < 3 / 16) (3 / 50)
    hm.2 (by norm_num [symD1]) (by norm_num [symD0,symD1]) a ha hl (sixHit 1 2) (sixMiss 1 2)
    (by intro i hi; fin_cases i <;> simp_all [sixHit])
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (groupActivity_nonnegative (L := 3) ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_1_3 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 1) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 3) (sixSeed 3))
        (cueActivity_nonnegative _ (six_seed_nonnegative 3)))
      (sixHit 1 3) (sixMiss 1 3) := by
  let a : Fin 3 → ℝ := ![0,0,1 / 5]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 3) (sixSeed 3) = rightActivity (M := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,rightActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hh := right_outside_profile (M := 3) (by norm_num) (3 / 16)
    (by norm_num : (0 : ℝ) ≤ 3 / 50) a ha (sixMiss 1 3)
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (rightActivity_nonnegative ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_1_4 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 1) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 4) (sixSeed 4))
        (cueActivity_nonnegative _ (six_seed_nonnegative 4)))
      (sixHit 1 4) (sixMiss 1 4) := by
  let a : Fin 3 → ℝ := ![1 / 50,0,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 4) (sixSeed 4) = rightActivity (M := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,rightActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hh := right_weak_profile (3 / 16) a ha (by norm_num [a,Fin.sum_univ_succ]) (sixMiss 1 4)
    (by intro i hi hge; fin_cases i <;> simp_all [sixMiss,a])
  rw [idealActivity_seed_congr _ _ _ _ _ (rightActivity_nonnegative ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_1_5 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 1) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 5) (sixSeed 5))
        (cueActivity_nonnegative _ (six_seed_nonnegative 5)))
      (sixHit 1 5) (sixMiss 1 5) := by
  let a : Fin 3 → ℝ := ![0,1 / 50,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 5) (sixSeed 5) = rightActivity (M := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,rightActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hh := right_weak_profile (3 / 16) a ha (by norm_num [a,Fin.sum_univ_succ]) (sixMiss 1 5)
    (by intro i hi hge; fin_cases i <;> simp_all [sixMiss,a])
  rw [idealActivity_seed_congr _ _ _ _ _ (rightActivity_nonnegative ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_2_0 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 2) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 0) (sixSeed 0))
        (cueActivity_nonnegative _ (six_seed_nonnegative 0)))
      (sixHit 2 0) (sixMiss 2 0) := by
  let a : Fin 3 → ℝ := ![0,1 / 50,1 / 50]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 0) (sixSeed 0) = groupActivity (L := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,groupActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hm := source_recruiting_means 3 (3 / 16) (1 / 75) (by norm_num)
  have hl : symRootLow 3 0 (3 / 16) (17 / 1000) (1 / 10) < (∑ i, a i)/3 := by
    convert hm.1 using 1; norm_num [a,Fin.sum_univ_succ]
  have hh := left_profile (L := 3) (by norm_num) (by norm_num : (0 : ℝ) < 3 / 16) (1 / 10)
    hm.2 (by norm_num [symD1]) (by norm_num [symD0,symD1]) a ha hl (sixHit 2 0) (sixMiss 2 0)
    (by intro i hi; fin_cases i <;> simp_all [sixHit])
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (groupActivity_nonnegative (L := 3) ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_2_1 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 2) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 1) (sixSeed 1))
        (cueActivity_nonnegative _ (six_seed_nonnegative 1)))
      (sixHit 2 1) (sixMiss 2 1) := by
  let a : Fin 3 → ℝ := ![1 / 50,1 / 50,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 1) (sixSeed 1) = rightActivity (M := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,rightActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hm := source_recruiting_means 3 (1 / 10) (1 / 75) (by norm_num)
  have hl : symRootLow 3 0 (1 / 10) (17 / 1000) (1 / 10) < (∑ i, a i)/3 := by
    convert hm.1 using 1; norm_num [a,Fin.sum_univ_succ]
  have hh := right_profile (M := 3) (by norm_num) (3 / 16) (by norm_num : (0 : ℝ) < 1 / 10)
    hm.2 (by norm_num [symD1]) (by norm_num [symD0,symD1]) a ha hl (sixHit 2 1) (sixMiss 2 1)
    (by intro i hi; fin_cases i <;> simp_all [sixHit])
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (rightActivity_nonnegative ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_2_2 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 2) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 2) (sixSeed 2))
        (cueActivity_nonnegative _ (six_seed_nonnegative 2)))
      (sixHit 2 2) (sixMiss 2 2) := by
  let a : Fin 3 → ℝ := ![1 / 5,0,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 2) (sixSeed 2) = groupActivity (L := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,groupActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hm := source_recruiting_means 3 (3 / 16) (1 / 15) (by norm_num)
  have hl : symRootLow 3 0 (3 / 16) (17 / 1000) (1 / 10) < (∑ i, a i)/3 := by
    convert hm.1 using 1; norm_num [a,Fin.sum_univ_succ]
  have hh := left_profile (L := 3) (by norm_num) (by norm_num : (0 : ℝ) < 3 / 16) (1 / 10)
    hm.2 (by norm_num [symD1]) (by norm_num [symD0,symD1]) a ha hl (sixHit 2 2) (sixMiss 2 2)
    (by intro i hi; fin_cases i <;> simp_all [sixHit])
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (groupActivity_nonnegative (L := 3) ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_2_3 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 2) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 3) (sixSeed 3))
        (cueActivity_nonnegative _ (six_seed_nonnegative 3)))
      (sixHit 2 3) (sixMiss 2 3) := by
  let a : Fin 3 → ℝ := ![0,0,1 / 5]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 3) (sixSeed 3) = rightActivity (M := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,rightActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hm := source_recruiting_means 3 (1 / 10) (1 / 15) (by norm_num)
  have hl : symRootLow 3 0 (1 / 10) (17 / 1000) (1 / 10) < (∑ i, a i)/3 := by
    convert hm.1 using 1; norm_num [a,Fin.sum_univ_succ]
  have hh := right_profile (M := 3) (by norm_num) (3 / 16) (by norm_num : (0 : ℝ) < 1 / 10)
    hm.2 (by norm_num [symD1]) (by norm_num [symD0,symD1]) a ha hl (sixHit 2 3) (sixMiss 2 3)
    (by intro i hi; fin_cases i <;> simp_all [sixHit])
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (rightActivity_nonnegative ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_2_4 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 2) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 4) (sixSeed 4))
        (cueActivity_nonnegative _ (six_seed_nonnegative 4)))
      (sixHit 2 4) (sixMiss 2 4) := by
  let a : Fin 3 → ℝ := (fun i : Fin 3 ↦ if i = 0 then 1 / 50 else 0)
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 4) (sixSeed 4) = rightActivity (M := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,rightActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hh := right_single_profile (3 / 16) 0 (sixMiss 2 4)
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (rightActivity_nonnegative ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

set_option maxHeartbeats 800000 in
-- Each entry checks a complete six-content reference and its fixed seed.
private theorem six_profile_2_5 :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal 2) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue 5) (sixSeed 5))
        (cueActivity_nonnegative _ (six_seed_nonnegative 5)))
      (sixHit 2 5) (sixMiss 2 5) := by
  let a : Fin 3 → ℝ := (fun i : Fin 3 ↦ if i = 1 then 1 / 50 else 0)
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> norm_num [a]
  have he : cueActivity (sixCue 5) (sixSeed 5) = rightActivity (M := 3) a := by
    ext i
    fin_cases i <;> norm_num [sixCue,sixSeed,cueActivity,rightActivity,
      Fin.addCases,Fin.castPred,Fin.castLT,a]
  have hh := right_single_profile (3 / 16) 1 (sixMiss 2 5)
    (by intro i hi; fin_cases i <;> simp_all [sixMiss])
  rw [idealActivity_seed_congr _ _ _ _ _ (rightActivity_nonnegative ha) he]
  simpa [sixIdeal,sixHit,sixMiss,a] using hh

/-- All eighteen reads use the same feature seeds before and after
experience. The strong child rejects either single-feature partial launch
on the whole half-line, while the two-feature launch retains all three. -/
theorem six_profiles (h : Fin 3) (v : Fin 6) :
    LongProfile (idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal h) 0
      (fun _ ↦ le_rfl) (cueActivity (sixCue v) (sixSeed v))
        (cueActivity_nonnegative _ (six_seed_nonnegative v))) (sixHit h v) (sixMiss h v) := by
  fin_cases h <;> fin_cases v
  · exact six_profile_0_0
  · exact six_profile_0_1
  · exact six_profile_0_2
  · exact six_profile_0_3
  · exact six_profile_0_4
  · exact six_profile_0_5
  · exact six_profile_1_0
  · exact six_profile_1_1
  · exact six_profile_1_2
  · exact six_profile_1_3
  · exact six_profile_1_4
  · exact six_profile_1_5
  · exact six_profile_2_0
  · exact six_profile_2_1
  · exact six_profile_2_2
  · exact six_profile_2_3
  · exact six_profile_2_4
  · exact six_profile_2_5


def sixLength (h : Fin 3) : ℕ := if h = 0 then 1 else if h = 1 then 5 else 6

def sixProgram (h : Fin 3) (s T : ℝ) (hs : 0 < s) (hs1 : s ≤ 1 / 100) (hT : 0 < T) :
    BlockProgram 6 where
  length := sixLength h
  level := coordinatedLevels s
  duration := coordinatedDurations T
  nonnegative := (coordinated_program_admissible hs hs1 hT).1
  durations_nonnegative := (coordinated_program_admissible hs hs1 hT).2.1
  nonempty := by
    intro k hk
    have hn : sixLength h ≤ 6 := by fin_cases h <;> norm_num [sixLength]
    exact (coordinated_program_admissible hs hs1 hT).2.2.1 k (lt_of_lt_of_le hk hn)
  budget := by
    intro i
    fin_cases h
    · change (∑ k : Fin 1, coordinatedLevels s k i) ≤ 1
      fin_cases i <;> norm_num [coordinatedLevels,Fin.sum_univ_succ]
    · change (∑ k : Fin 5, coordinatedLevels s k i) ≤ 1
      fin_cases i <;> norm_num [coordinatedLevels,parentGroup,singletonOne,singletonTwo,
        childGroup,Fin.sum_univ_succ] <;> linarith
    · exact (coordinated_program_admissible hs hs1 hT).2.2.2 i

theorem six_banks_finite {ε : ℝ} (hε : 0 < ε) :
    ∃ s T : ℝ, ∃ (_hs : 0 < s) (_hs1 : s ≤ 1 / 100) (_hT : 0 < T),
      ∀ h : Fin 3,
      ‖blockBank (parameters (1 / 50) (by norm_num)) (coordinatedLevels s)
        (coordinatedDurations T) 0 (sixLength h)-sixIdeal h‖ < ε := by
  obtain ⟨s,T,hs,hs1,hT,hw,hstrong⟩ := coordinated_banks_finite (1 / 50) (by norm_num) hε
  refine ⟨s,T,hs,hs1,hT,?_⟩
  intro h
  fin_cases h
  · have hp : parentFive = twoGroupBank (M := 5) (L := 1) (1 / 10) 0 := by
      ext ⟨i,j⟩
      fin_cases i <;> fin_cases j <;> norm_num [parentFive,twoGroupBank,Fin.addCases]
    change ‖blockBank (parameters (1 / 50) (by norm_num)) (coordinatedLevels s)
      (coordinatedDurations T) 0 1-twoGroupBank (M := 5) (L := 1) (1 / 10) 0‖ < ε
    rw [(coordinated_program_banks (1 / 50) (by norm_num) s T).1,hp,sub_self,norm_zero]
    exact hε
  · simpa [sixLength,sixIdeal] using hw
  · simpa [sixLength,sixIdeal] using hstrong

theorem six_ideal_bound (h : Fin 3) : ‖sixIdeal h‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro ⟨i,j⟩
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [sixIdeal,twoGroupBank,Fin.addCases]

def sixLaunch (v : Fin 6) : ℝ := launchDuration 1 (1/(sixCue v).card-1 / 10) (sixSeed v)

theorem six_cue_properties (v : Fin 6) :
    0 < (sixCue v).card ∧ 0 < sixSeed v ∧ sixSeed v ≤ 1 ∧
      sixSeed v < 1/(sixCue v).card-1 / 10 ∧ 0 < sixLaunch v := by
  have hn : 0 < (sixCue v).card := by fin_cases v <;> norm_num [sixCue]
  have hs : 0 < sixSeed v := by fin_cases v <;> norm_num [sixSeed]
  have hs1 : sixSeed v ≤ 1 := by fin_cases v <;> norm_num [sixSeed]
  have htar : sixSeed v < 1/(sixCue v).card-1 / 10 := by
    fin_cases v <;> norm_num [sixCue,sixSeed]
  exact ⟨hn,hs,hs1,htar,(launchDuration_properties (by norm_num) hs htar).1⟩

def sixProbe (U : Fin 6 → ℝ) (hU : ∀ v, 0 < U v) (v : Fin 6) : Calendar 6 :=
  Calendar.pulseThen (cueActivity (sixCue v) (U v)) 0
    (cueActivity_nonnegative _ (hU v).le) (fun _ ↦ le_rfl) (sixLaunch v)

def sixSpec (hold : ℝ) (h : Fin 3) (v : Fin 6) : ReadSpec 6 where
  hit := sixHit h v
  miss := sixMiss h v
  retain := sixHit h v
  holdFrom := hold

/-- One deadline, one nonempty holding interval and one strict clearance
serve every source history/view entry, including partial launches. -/
theorem six_uniform_read :
    ∃ (H : ℝ≥0) (hold η : ℝ), 0 < η ∧ 4*η < 1 / 50 ∧ hold < H ∧
      (∀ v, sixLaunch v < hold) ∧
      ∀ h v,
      (∀ t, hold-sixLaunch v ≤ t → ∀ i ∈ sixHit h v,
        1 / 50+4*η ≤ idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal h) 0
          (fun _ ↦ le_rfl) (cueActivity (sixCue v) (sixSeed v))
            (cueActivity_nonnegative _ (six_seed_nonnegative v)) t i) ∧
      (∀ t, 0 ≤ t → ∀ i ∈ sixMiss h v,
        idealActivity (parameters (1 / 50) (by norm_num)) (sixIdeal h) 0
          (fun _ ↦ le_rfl) (cueActivity (sixCue v) (sixSeed v))
            (cueActivity_nonnegative _ (six_seed_nonnegative v)) t i+4*η < 1 / 50) := by
  have hp (j : Fin 3 × Fin 6) := six_profiles j.1 j.2
  choose T η hT hη hα hg hb using hp
  obtain ⟨η₀,hη₀,hηmin⟩ := finite_positive_min η hη
  let hold := (∑ j, T j)+(∑ v, sixLaunch v)+1
  have hhold : 0 < hold := by
    dsimp [hold]
    have hh := Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ (hT j).le)
    have hh' := Finset.sum_nonneg (s := Finset.univ)
      (fun v _ ↦ (six_cue_properties v).2.2.2.2.le)
    linarith
  refine ⟨⟨hold+1,by positivity⟩,hold,η₀,hη₀,?_,by change hold < hold+1; linarith,?_,?_⟩
  · linarith [hα (0,0),hηmin (0,0)]
  · intro v
    have hv := Finset.single_le_sum (fun j _ ↦ (six_cue_properties j).2.2.2.2.le)
      (Finset.mem_univ v)
    have ht := Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ (hT j).le)
    dsimp [hold]
    linarith
  · intro h v
    constructor
    · intro t ht i hi
      have htt := Finset.single_le_sum (fun j _ ↦ (hT j).le) (Finset.mem_univ (h,v))
      have hvt := Finset.single_le_sum (fun j _ ↦ (six_cue_properties j).2.2.2.2.le)
        (Finset.mem_univ v)
      have htime : T (h,v) ≤ t := by dsimp [hold] at ht; linarith
      linarith [hg (h,v) t htime i hi,hηmin (h,v)]
    · intro t ht i hi
      linarith [hb (h,v) t ht i hi,hηmin (h,v)]



/-- The coordinated completion in the actual six-content mind, including
both whole returns and rejection of either partial child launch. The native
pulse, blank read, awareness and deadline are fixed across history prefixes. -/
theorem six_native {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (H : ℝ≥0) (hold : ℝ), hold < H ∧ (∀ v, sixLaunch v < hold) ∧
      ∃ (s T : ℝ) (hs : 0 < s) (hs1 : s ≤ 1 / 100) (hT : 0 < T)
        (U : Fin 6 → ℝ) (hU : ∀ v, 0 < U v),
      NativeBattery (Ω := Ω) (parameters (1 / 50) (by norm_num))
        (fun j : Fin 3 × Fin 6 ↦ sixProgram j.1 s T hs hs1 hT)
        (fun j ↦ sixProbe U hU j.2) (fun j ↦ sixSpec hold j.1 j.2) H (1 / 50) ε := by
  obtain ⟨H,hold,η,hη,hηα,hhold,htime,hread⟩ := six_uniform_read
  let P := parameters (1 / 50) (by norm_num)
  have hτH (v : Fin 6) : sixLaunch v < H := (htime v).trans hhold
  have hp (v : Fin 6) := pulse_read_close P (sixCue v) (six_cue_properties v).1
    (six_cue_properties v).2.1 (six_cue_properties v).2.2.1
    (six_cue_properties v).2.2.2.1 0 (fun _ ↦ le_rfl)
    1 zero_le_one (X := 1) zero_le_one (show 0 < η/2 by linarith)
      (⟨H-sixLaunch v,sub_nonneg.mpr (hτH v).le⟩ : ℝ≥0)
  choose δ hδ U hU hclose using hp
  obtain ⟨δ₀,hδ₀,hδmin⟩ := finite_positive_min δ hδ
  obtain ⟨s,T,hs,hs1,hT,hbanks⟩ := six_banks_finite hδ₀
  refine ⟨H,hold,hhold,htime,s,T,hs,hs1,hT,U,hU,?_⟩
  apply native_battery_of_margins P rfl _ _ _ H
    (by change (0 : ℝ) < (H : ℝ)
        exact lt_trans (six_cue_properties 0).2.2.2.2 (hτH 0)) hη hε hε1
  intro j r hr
  let h := j.1
  let v := j.2
  let W := blockBank P (coordinatedLevels s) (coordinatedDurations T) 0 (sixLength h)
  have hW : ‖W-sixIdeal h‖ ≤ δ v := (hbanks h).le.trans (hδmin v)
  have hc := hclose v (sixIdeal h) (six_ideal_bound h) W hW r hr
  have hτv : launchDuration P.ν (1/(sixCue v).card-1 / 10) (sixSeed v) = sixLaunch v := by
    norm_num [P,parameters,sixLaunch]
  dsimp only at hc
  rw [hτv] at hc
  change (sixSpec hold h v).margin H (1 / 50) η (referencePath (sixProbe U hU v) P
    ⟨blankState (blockBank (P.withGain 1 (by norm_num))
      (coordinatedLevels s) (coordinatedDurations T) 0 (sixLength h)) r,
      blankState_physical _ r (fun i ↦ (hr i).1)⟩ H)
  rw [show P.withGain 1 (by norm_num) = P from rfl]
  apply pulse_reference_margins P (sixCue v) (six_seed_nonnegative v) (hU v).le
    (six_cue_properties v).2.2.2.2.le hη.le (by linarith) 0 (fun _ ↦ le_rfl)
    W (sixIdeal h) r (fun i ↦ (hr i).1) H (hτH v).le (sixSpec hold h v) (htime v).le
  · intro i hi
    have hm : ∀ h v i, i ∈ sixMiss h v → i ∉ sixCue v := by
      intro h v i
      fin_cases h <;> fin_cases v <;> fin_cases i <;> simp [sixMiss,sixCue]
    exact hm h v i hi
  · intro i hi
    have hh := (hread h v).1 (H-sixLaunch v) (by linarith) i hi
    linarith
  · intro t ht i hi
    have hh := (hread h v).2 t ht.1 i hi
    linarith
  · intro t ht hh i hi
    have hg := (hread h v).1 t hh i hi
    linarith
  · exact hc.1
  · intro t ht i
    simpa only [idealActivity] using hc.2 t ⟨ht.1,ht.2⟩ i



/-- 10.15.10, independent F2 check (L610).
Parameters: an arbitrary measurable Brownian sample space and requested
failure probability ε. Hypotheses: 0 < ε < 1; no supplied proof steps.
Conclusion: two admitted finite-source native families, each with one
strictly positive constant rational gain and strictly positive original
activity/relation/value innovations, reflected only in activity at zero.
Every history is acquired from the plain start by its full-II block program,
with finite ramps, carried D4 trace and strictly positive CT1 entrance price.
The four-content battery contains the initial parent, finite shedding without
a second whole, continuing-parent no-loss, restoration and the four-cycle
signed split, including both new and retained returns. The embedded
five-content-plus-Q battery uses consecutive initial, weak-child and
strong-child prefixes, with the finite singleton cleanup of inherited B
links. The identical pair/whole cue calendars, blank coordinated reads,
feature identities, native q=0 rule, awareness and deadline are reused
before and after experience. Either single B feature is rejected by the
strong child on its entire window; the pair recruits and retains all three
members on one nonempty joint interval. At each history the whole fixed
probe/return battery has conditional probability at least 1-ε on one common
paid entrance, with no independence assumption between its reads and no
division of the future-noise error by the acquisition price. All actual
II/III/D4 coordinates, original innovations, IV/V records and residual
clocks continue; neither learned rows nor internal activities are reset. -/
@[clause "10.15" 10]
theorem result_10_15_clause_10_L610 {Ω : Type*} [MeasurableSpace Ω] {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    (∃ (α : ℚ) (hα : 0 < α) (H : ℝ≥0), fourLaunch < (H : ℝ) ∧
      (α : ℝ) = (1/25)*(1-Real.exp (-((H : ℝ)-fourLaunch))) ∧
      ∃ (T : ℝ) (hT : 0 < T) (U : Fin 4 → ℝ) (hU : ∀ v, 0 < U v),
        JointNativeBattery (Ω := Ω) (parameters α hα.le)
          (fun h ↦ fourProgram h T hT.le) (fourProbe U hU) (fourSpec H) H α ε) ∧
    (∃ (H : ℝ≥0) (hold : ℝ), hold < H ∧ (∀ v, sixLaunch v < hold) ∧
      ∃ (s T : ℝ) (hs : 0 < s) (hs1 : s ≤ 1/100) (hT : 0 < T)
        (U : Fin 6 → ℝ) (hU : ∀ v, 0 < U v),
        JointNativeBattery (Ω := Ω) (parameters (1/50) (by norm_num))
          (fun h ↦ sixProgram h s T hs hs1 hT) (sixProbe U hU) (sixSpec hold) H (1/50) ε) := by
  constructor
  · obtain ⟨α,hα,H,hH,hbar,T,hT,U,hU,hbattery⟩ :=
      four_native (Ω := Ω) (ε := ε/4) (by positivity) (by linarith)
    refine ⟨α,hα,H,hH,hbar,T,hT,U,hU,?_⟩
    apply native_battery_joint
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using hbattery
  · obtain ⟨H,hold,hhold,htime,s,T,hs,hs1,hT,U,hU,hbattery⟩ :=
      six_native (Ω := Ω) (ε := ε/6) (by positivity) (by linarith)
    refine ⟨H,hold,hhold,htime,s,T,hs,hs1,hT,U,hU,?_⟩
    apply native_battery_joint
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using hbattery


end
end MindFormal.AstraCarried.Check
