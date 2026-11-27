import MindFormal.Example.RedundantPrice.Coefficients
import MindFormal.Example.RedundantPrice.Worlds
import MindFormal.Equations.TargetLipschitz

set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

/-! The reference input retains the actual moving cue activity in the refusal row.
All thirteen sensory and recurrent contributions enter the pool estimates. -/
namespace MindFormal.RedundantPrice
noncomputable section
open Set
open scoped BigOperators

abbrev baseInputs (u : Fin 13 → ℝ) (x : ℝ) (i : Fin 13) : ℝ :=
  u i+if i=1 then x else 0

theorem input_eq (ε : ℝ) (s : MindState (Fin 13) 2 Unit Unit)
    (u q : Fin 13 → ℝ) (i : Fin 13) :
    assembledInputs (mind ε).drift u q s i =
      max (PageFamily.drive ε (u i) (q i) (mindValue s i)-ε*mindTrace s i ()+
        ∑ j,mindRelation s i j*mindActivity s j) 0 := by
  simp [assembledInputs,rawInput,mind,EquationInstance.drift,RationalMind.toInstance,
    positivePartTransform,oneContentDriftData,data,sub_eq_add_neg]

theorem base_nonneg (u : Fin 13 → ℝ) (hu : 0 ≤ u) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ baseInputs u x := by
  intro i
  have hi : 0 ≤ u i := hu i
  dsimp [baseInputs]
  split_ifs <;> linarith

theorem input_error {ε : ℝ} (hε : 0 < ε) (s : MindState (Fin 13) 2 Unit Unit)
    (hx : ∀ i,mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i,mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hW : ∀ i j,|mindRelation s i j-mindRelation start.val i j| ≤ 30*ε)
    (u q : Fin 13 → ℝ) (hu : 0 ≤ u) (hq : ∀ i,q i ∈ ({0,1}:Set ℝ)) (i : Fin 13) :
    |assembledInputs (mind ε).drift u q s i-baseInputs u (mindActivity s 2) i|
      ≤ 394*ε := by
  rw [input_eq]
  have hd := PageFamily.drive_bounds hε.le (hu i) (hq i) (mindValue s i)
  have hp := recurrent_error hε.le s hx hW i
  have hraw : |(PageFamily.drive ε (u i) (q i) (mindValue s i)-ε*mindTrace s i ()+
      ∑ j,mindRelation s i j*mindActivity s j)-baseInputs u (mindActivity s 2) i|
      ≤ 394*ε := by
    dsimp [baseInputs]
    apply abs_le.mpr
    constructor <;> nlinarith [(abs_le.mp hp).1,(abs_le.mp hp).2,(hr i).1,(hr i).2]
  have hh := abs_max_sub_max_le_abs
    (PageFamily.drive ε (u i) (q i) (mindValue s i)-ε*mindTrace s i ()+
      ∑ j,mindRelation s i j*mindActivity s j) (baseInputs u (mindActivity s 2) i) 0
  have hbase : 0 ≤ baseInputs u (mindActivity s 2) i := base_nonneg u hu _ (hx 2).1 i
  rw [max_eq_left hbase] at hh
  exact hh.trans hraw

theorem pool_error {ε : ℝ} (hε : 0 < ε) (s : MindState (Fin 13) 2 Unit Unit)
    (hx : ∀ i,mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i,mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hW : ∀ i j,|mindRelation s i j-mindRelation start.val i j| ≤ 30*ε)
    (u q : Fin 13 → ℝ) (hu : 0 ≤ u) (hq : ∀ i,q i ∈ ({0,1}:Set ℝ)) :
    |pool (1/2) (assembledInputs (mind ε).drift u q s)-
      pool (1/2) (baseInputs u (mindActivity s 2))| ≤ 5122*ε := by
  have hh := TaskPreparations.sum_bound
    (fun i ↦ assembledInputs (mind ε).drift u q s i-baseInputs u (mindActivity s 2) i)
    (input_error hε s hx hr hW u q hu hq)
  simp only [Finset.sum_sub_distrib,Nat.cast_ofNat] at hh
  dsimp [pool]
  rw [add_sub_add_left_eq_sub]
  linarith

theorem target_error {ε : ℝ} (hε : 0 < ε) (s : MindState (Fin 13) 2 Unit Unit)
    (hx : ∀ i,mindActivity s i ∈ Icc (0:ℝ) 1)
    (hr : ∀ i,mindTrace s i () ∈ Icc (0:ℝ) 1)
    (hW : ∀ i j,|mindRelation s i j-mindRelation start.val i j| ≤ 30*ε)
    (u q : Fin 13 → ℝ) (hu : 0 ≤ u) (hq : ∀ i,q i ∈ ({0,1}:Set ℝ)) (i : Fin 13) :
    |normalizedTarget (1/2) (1/20) (assembledInputs (mind ε).drift u q s) i-
      normalizedTarget (1/2) (1/20) (baseInputs u (mindActivity s 2)) i| ≤ 11032*ε := by
  have hh := normalizedTarget_lipschitz (g := (1/20:ℝ)) (by norm_num : (0:ℝ)<1/2)
    (assembledInputs (mind ε).drift u q s) (baseInputs u (mindActivity s 2))
    (fun j ↦ by rw [input_eq]; exact le_max_right _ _)
    (base_nonneg u hu _ (hx 2).1) i
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ input_error hε s hx hr hW u q hu hq j)
  norm_num at hh hs
  linarith

def basePool (expanded : Bool) (x : ℝ) : ℝ := (if expanded then 8 else 6)+x

def baseTarget (expanded : Bool) (x : ℝ) (i : Fin 13) : ℝ :=
  normalizedTarget (1/2) (1/20) (baseInputs (presentation expanded none) x) i

theorem base_pool (expanded : Bool) (x : ℝ) :
    pool (1/2) (baseInputs (presentation expanded none) x)=basePool expanded x := by
  cases expanded <;> norm_num [basePool,pool,baseInputs,presentation,Fin.sum_univ_succ] <;> ring

theorem base_pool_bounds (expanded : Bool) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    6 ≤ basePool expanded x ∧ basePool expanded x ≤ 9 := by
  cases expanded <;> dsimp [basePool] <;> constructor <;> linarith [hx.1,hx.2]

theorem base_formula (expanded : Bool) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    baseTarget expanded x 0=1/basePool expanded x-1/20 ∧
    baseTarget expanded x 1=(2+x)/basePool expanded x-1/20 ∧
    baseTarget expanded x 2=2/basePool expanded x-1/20 := by
  have hp := base_pool_bounds expanded hx
  have hp0 : 0 < basePool expanded x := by linarith [hp.1]
  have h1 : 1/20 ≤ 1/basePool expanded x := by
    apply (le_div_iff₀ hp0).mpr; linarith [hp.2]
  have h2 : 1/20 ≤ (2+x)/basePool expanded x := by
    apply (le_div_iff₀ hp0).mpr; linarith [hp.2,hx.1]
  have h3 : 1/20 ≤ 2/basePool expanded x := by
    apply (le_div_iff₀ hp0).mpr; linarith [hp.2]
  unfold baseTarget normalizedTarget
  rw [base_pool]
  norm_num [baseInputs,presentation]
  simpa only [one_div] using And.intro h1 (And.intro h2 h3)

theorem coarse_cue (expanded : Bool) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    2/9-1/20 ≤ baseTarget expanded x 2 ∧ baseTarget expanded x 2 ≤ 2/6-1/20 := by
  rw [(base_formula expanded hx).2.2]
  have hp := base_pool_bounds expanded hx
  have hp0 : 0 < basePool expanded x := by linarith [hp.1]
  constructor
  · have hh : 2/9 ≤ 2/basePool expanded x := (le_div_iff₀ hp0).mpr (by linarith [hp.2])
    linarith
  · have hh : 2/basePool expanded x ≤ 2/6 := (div_le_iff₀ hp0).mpr (by linarith [hp.1])
    linarith

/-- Bounds used after the cue interval is proved, rather than assumed. -/
theorem refined_targets {x : ℝ} (hx : x ∈ Icc (17/100:ℝ) (31/100)) :
    200/631-1/20 ≤ baseTarget false x 2 ∧
    baseTarget true x 2 ≤ 200/817-1/20 ∧
    baseTarget false x 0-baseTarget false x 1 ≤ -(117/617) ∧
    -(131/831) ≤ baseTarget true x 0-baseTarget true x 1 ∧
    217/617-1/20 ≤ baseTarget false x 1 ∧
    100/831-1/20 ≤ baseTarget true x 0 := by
  have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hf := base_formula false hx1
  have ht := base_formula true hx1
  rw [hf.1,hf.2.1,hf.2.2,ht.1,ht.2.1,ht.2.2]
  dsimp [basePool]
  have h6 : 0 < 6+x := by linarith [hx.1]
  have h8 : 0 < 8+x := by linarith [hx.1]
  have hd6 : 1/(6+x)-1/20-((2+x)/(6+x)-1/20)=-(1+x)/(6+x) := by
    field_simp; ring
  have hd8 : 1/(8+x)-1/20-((2+x)/(8+x)-1/20)=-(1+x)/(8+x) := by
    field_simp; ring
  rw [hd6,hd8]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have hh : 200/631 ≤ 2/(6+x) := (le_div_iff₀ h6).mpr (by linarith [hx.2])
    linarith
  · have hh : 2/(8+x) ≤ 200/817 := (div_le_iff₀ h8).mpr (by linarith [hx.1])
    linarith
  · exact (div_le_iff₀ h6).mpr (by linarith [hx.1])
  · exact (le_div_iff₀ h8).mpr (by linarith [hx.2])
  · have hh : 217/617 ≤ (2+x)/(6+x) := (le_div_iff₀ h6).mpr (by linarith [hx.1])
    linarith
  · have hh : 100/831 ≤ 1/(8+x) := (le_div_iff₀ h8).mpr (by linarith [hx.2])
    linarith

end
end MindFormal.RedundantPrice
