import MindFormal.Tools.A695LogicPaper.PaperGameAlgebra
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PaperGames
noncomputable section
open Set
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A missing zero denominator or out-of-menu string receives the declared
fallback zero. Every other submitted rational is scored at its actual value. -/
def submitted (w : Fin 2 → ℕ) : ℝ :=
  if 0 < w 1 ∧ w 0 ≤ 35*w 1 then (w 0 : ℝ)/(w 1 : ℝ) else 0

theorem submitted_bounds (w : Fin 2 → ℕ) : 0 ≤ submitted w ∧ submitted w ≤ 35 := by
  unfold submitted
  split_ifs with h
  · have hd : (0 : ℝ) < w 1:=by exact_mod_cast h.1
    have hn : (w 0 : ℝ) ≤ 35*(w 1 : ℝ):=by exact_mod_cast h.2
    exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le,(div_le_iff₀ hd).mpr hn⟩
  · norm_num

def closenessScore (w : Fin 2 → ℕ) (y : Fin 2 → Fin 2 → ℕ) : ℝ :=
  1225-closenessLoss 3 (2/3) ((submitted (y 0)+submitted (y 1))/2) (submitted w)

theorem closeness_score_bounds (w : Fin 2 → ℕ) (y : Fin 2 → Fin 2 → ℕ) :
    0 ≤ closenessScore w y ∧ closenessScore w y ≤ 1225 := by
  have hz:=submitted_bounds w
  have h0:=submitted_bounds (y 0)
  have h1:=submitted_bounds (y 1)
  let z:=submitted w
  let mean:=(submitted (y 0)+submitted (y 1))/2
  let d:=(7/9 : ℝ)*z-(4/9)*mean
  have hm : 0 ≤ mean ∧ mean ≤ 35:=by dsimp only [mean];constructor <;> linarith
  have he : closenessLoss 3 (2/3) mean z=d^2:=by
    dsimp only [closenessLoss,responseFactor,d]
    ring
  have hl : -35 ≤ d:=by dsimp only [d,z];linarith
  have hu : d ≤ 35:=by dsimp only [d,z];linarith
  have hplus : 0 ≤ 35+d:=by linarith
  have hproduct:=mul_nonneg (sub_nonneg.mpr hu) hplus
  have hb : d^2 ≤ 1225:=by nlinarith [hproduct]
  change 0 ≤ 1225-closenessLoss 3 (2/3) mean z ∧
    1225-closenessLoss 3 (2/3) mean z ≤ 1225
  rw [he]
  constructor <;> nlinarith [sq_nonneg d]

def centipedeScore (w : Fin 2 → ℕ) (y : Fin 1 → Fin 2 → ℕ) : ℝ :=
  if w 0 ≤ 1 ∧ w 1 ≤ 1 ∧ y 0 0 ≤ 1 ∧ y 0 1 ≤ 1 then
    if w 0=0 then 2 else if y 0 0=0 then 1 else
      if w 1=1 then 4 else if y 0 1=0 then 3 else 6
  else 0

theorem centipede_score_bounds (w : Fin 2 → ℕ) (y : Fin 1 → Fin 2 → ℕ) :
    0 ≤ centipedeScore w y ∧ centipedeScore w y ≤ 6 := by
  unfold centipedeScore
  split_ifs <;> norm_num

end
end MindFormal.A695LogicPaper.PaperGames
