import MindFormal.Example.ChanceControls.Quiet
set_option linter.style.header false

/-! The exact PC1.5 equilibrium is approached by forty finite blocks of
the carried reflected contrast activity. Both position directions enter
the pool throughout this comparison. -/
namespace MindFormal.ChanceControls.Native
noncomputable section
open Set MeasureTheory Protocol
open scoped NNReal

def control (z : Preparation) : Fin 2 := if z = 1 then 1 else 0
def referenceContrast (z : Preparation) (q : Fin 3) : ℝ := Arithmetic.contrast (control z) q

theorem chi_control (z : Preparation) (hz : z ≠ 3) :
    chi z = Arithmetic.coupling (control z) := by
  fin_cases z <;> norm_num [chi, chiQ, control, Arithmetic.coupling] at *

theorem referenceContrast_bounds (z : Preparation) (q : Fin 3) :
    0 ≤ referenceContrast z q ∧ referenceContrast z q < 3/50 := by
  refine ⟨Arithmetic.contrast_nonnegative _ _, ?_⟩
  obtain ⟨h0, h1, _, h2⟩ := Arithmetic.contrast_bounds (control z)
  fin_cases q
  · simp [referenceContrast, h0]
  · simp [referenceContrast, h1]
  · exact h2

theorem contrast_pair_sum (b : Bool) (s : MindState Content 2 Unit Unit) :
    mindActivity s 2 + mindActivity s 3 =
      mindActivity s (contrastContent b) + mindActivity s (oppositeContrast b) := by
  cases b <;> simp [contrastContent, oppositeContrast, add_comm]

variable {Ω : Type*} [MeasurableSpace Ω]
  (G : EquationGround Ω Coord) (hG : CompletedEquationGround G)
  (z : Preparation) (p : Plan) (ω : Ω)
local notation "R" => StateExperiment.supportHistory (experiment G hG z p) ω

theorem contrast_target_error (hω : GoodRun G hG z p ω) (hz : z ≠ 3)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) {t : ℝ}
    (ht : t ∈ Ioc (prepStart j) (queryStart j + 1)) :
    |(R).target (contrastContent (side p j)) t - referenceContrast z q| ≤
      (1/10)*|mindActivity ((R).state t) (contrastContent (side p j)) -
        referenceContrast z q| + 1/10^9 := by
  let a := mindActivity ((R).state t) (contrastContent (side p j))
  let b := mindActivity ((R).state t) (oppositeContrast (side p j))
  let c := referenceContrast z q
  have htH := trial_horizon j ⟨by dsimp [prepStart] at ht; linarith [ht.1], ht.2⟩
  have ha : 0 ≤ a := ((R).realPath t).property.1 _
  have hb : 0 ≤ b := ((R).realPath t).property.1 _
  have hc := (referenceContrast_bounds z q).1
  have hb' := inactive_activity G hG z p ω hω j ⟨ht.1.le, ht.2⟩
  change b ≤ 1/10^10 at hb'
  have he := target_error G hG z p ω hω htH (contrastContent (side p j))
  rw [displayed_at p ht, ideal_contrast_target, hq,
    (critical_table q).1, (critical_table q).2.1, contrast_pair_sum (side p j)] at he
  have hχ := chi_bounds z
  have hP : (1 : ℝ) ≤ Arithmetic.controlPool q := by
    fin_cases q <;> norm_num [Arithmetic.controlPool]
  have hd : 0 ≤ (6/5 : ℝ)*(![1/12, 1/12, 1/6] q) ∧
      (6/5 : ℝ)*(![1/12, 1/12, 1/6] q) ≤ 1/5 := by
    fin_cases q <;> norm_num
  have hf := Arithmetic.contrast_contractive hP hχ.1 hχ.2 hd.1 hd.2
    (add_nonneg ha hb) hc
  have hfixed : Arithmetic.contrastTarget (Arithmetic.controlPool q) (chi z)
      ((6/5)*(![1/12, 1/12, 1/6] q)) c = c := by
    rw [chi_control z hz]
    exact Arithmetic.equilibrium_fixed (control z) q
  change |Arithmetic.contrastTarget (Arithmetic.controlPool q) (chi z)
    ((6/5)*(![1/12, 1/12, 1/6] q)) (a+b) -
    Arithmetic.contrastTarget (Arithmetic.controlPool q) (chi z)
    ((6/5)*(![1/12, 1/12, 1/6] q)) c| ≤ (1/10)*|a+b-c| at hf
  rw [hfixed] at hf
  have hsum : |a+b-c| ≤ |a-c|+b := by
    calc
      _ = |(a-c)+b| := by congr 1; ring
      _ ≤ |a-c|+|b| := abs_add_le _ _
      _ = _ := by rw [abs_of_nonneg hb]
  have htriangle := abs_sub_le ((R).target (contrastContent (side p j)) t)
    (Arithmetic.contrastTarget (Arithmetic.controlPool q) (chi z)
      ((6/5)*(![1/12, 1/12, 1/6] q)) (a+b)) c
  change |(R).target (contrastContent (side p j)) t - c| ≤ (1/10)*|a-c|+1/10^9
  change |(R).target (contrastContent (side p j)) t -
    Arithmetic.contrastTarget (Arithmetic.controlPool q) (chi z)
      ((6/5)*(![1/12, 1/12, 1/6] q)) (a+b)| ≤ 1/10^12 at he
  nlinarith

theorem settled_contrast (hω : GoodRun G hG z p ω) (hz : z ≠ 3)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) :
    |mindActivity ((R).state (queryStart j)) (contrastContent (side p j)) -
      referenceContrast z q| ≤ 1/10^8 := by
  have hpH : prepStart j ∈ Icc (0 : ℝ) horizon :=
    trial_horizon j ⟨by dsimp [prepStart]; linarith,
      by dsimp [prepStart, queryStart]; linarith⟩
  have hend : prepStart j + 10*(40 : ℕ) = queryStart j := by
    norm_num [prepStart, queryStart]
    ring
  have hc := referenceContrast_bounds z q
  have hx := (box_arrays (hω.2 (prepStart j) hpH).1).2.1 (contrastContent (side p j))
  have hx0 := ((R).realPath (prepStart j)).property.1 (contrastContent (side p j))
  change 0 ≤ mindActivity ((R).state (prepStart j)) (contrastContent (side p j)) at hx0
  have hi : |mindActivity ((R).state (prepStart j)) (contrastContent (side p j)) -
      referenceContrast z q| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hx).2, hc.1, hc.2]
  have h := finite_settling (R) (contrastContent (side p j)) (nu_eq G hG z p ω) 40
    hpH.1 hc.1 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1/10^9)
    (by norm_num [allowance] : 0 ≤ 2*allowance) hi
    (fun s hs ↦ contrast_target_error G hG z p ω hω hz j q hq
      ⟨hs.1, by rw [hend] at hs; linarith [hs.2]⟩)
    (fun u hu s hs ↦ noise_increment G hG z p ω hω
      (trial_horizon j ⟨by dsimp [prepStart] at hu; linarith [hu.1],
        by rw [hend] at hu; linarith [hu.2]⟩)
      (trial_horizon j ⟨by dsimp [prepStart] at hu; linarith [hu.1, hs.1],
        by rw [hend] at hs; linarith [hs.2]⟩) _)
  rw [hend] at h
  norm_num [allowance] at h
  linarith

theorem query_contrast (hω : GoodRun G hG z p ω) (hz : z ≠ 3)
    (j : Trial) (q : Fin 3) (hq : pair p j = q.castAdd 7) {t : ℝ}
    (ht : t ∈ Icc (queryStart j) (queryStart j + 1)) :
    |mindActivity ((R).state t) (contrastContent (side p j)) -
      referenceContrast z q| ≤ 1/10^7 := by
  have h := contracting_enclosure (R) (contrastContent (side p j))
    ((query_horizon j).1.trans (by dsimp [queryStart]; linarith)) ht.1
    (referenceContrast_bounds z q).1 (by norm_num : (0 : ℝ) ≤ 1/10^8)
    (by norm_num : (0 : ℝ) ≤ 1/10^9) (by norm_num [allowance] : 0 ≤ 2*allowance)
    (by norm_num : (0 : ℝ) ≤ 1/10) (by norm_num : (1/10 : ℝ) < 1)
    (settled_contrast G hG z p ω hω hz j q hq)
    (fun s hs ↦ contrast_target_error G hG z p ω hω hz j q hq
      ⟨by dsimp [prepStart, queryStart] at *; linarith [hs.1], hs.2.trans ht.2⟩)
    (fun s hs ↦ noise_increment G hG z p ω hω
      (trial_horizon j ⟨by dsimp [queryStart]; linarith, by linarith⟩)
      (trial_horizon j ⟨by dsimp [queryStart] at hs; linarith [hs.1], hs.2.trans ht.2⟩) _)
  exact (h t ⟨ht.1, le_rfl⟩).trans (by norm_num [allowance])

end
end MindFormal.ChanceControls.Native
