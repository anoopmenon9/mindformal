import MindFormal.Tools.A695LearningValue.AntitoneInterpolation

set_option linter.style.header false

namespace MindFormal.A695LearningValue.HoldingClock
noncomputable section
open Set
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq
variable {N S : ℕ}

def offset (i : Fin N) : ℝ := (i:ℕ)-(N-1:ℝ)/2

def point (h : Fin (S + 1) → ℝ) (p : Fin (S + 1) × Fin N) (b : Fin 2) : ℝ :=
  -(N:ℝ)+(if b=0 then offset p.2 else -offset p.2)+h p.1

def bonus (choose : Fin (S + 1) → Fin N) (p : Fin (S + 1) × Fin N) : ℝ :=
  if p.1.val<S ∧ p.2=choose p.1 then 1 else 0

def score (choose : Fin (S + 1) → Fin N) (p : Fin (S + 1) × Fin N) : ℝ :=
  -3*(p.1:ℕ)+bonus choose p

theorem bonus_bounds (choose : Fin (S + 1) → Fin N) (p : Fin (S + 1) × Fin N) :
    0 ≤ bonus choose p ∧ bonus choose p ≤ 1 := by
  unfold bonus
  split_ifs <;> norm_num

/-- The opposite priority offsets keep distinct contents incomparable
throughout the small common value translation. -/
theorem point_order (h : Fin (S + 1) → ℝ)
    (hb : ∀ l, 0 ≤ h l ∧ h l ≤ 1 / 16) (hmono : StrictMono h)
    (p q : Fin (S + 1) × Fin N) (hpq : point h p ≤ point h q) :
    p.2=q.2 ∧ p.1≤q.1 := by
  have h0 := hpq 0
  have h1 := hpq 1
  norm_num only [point,Fin.isValue,ite_true,one_ne_zero,ite_false] at h0 h1
  have hl := hb p.1
  have hr := hb q.1
  have hlt0 : (p.2.val:ℝ)<q.2.val+1 := by dsimp [offset] at h0 h1; linarith
  have hlt1 : (q.2.val:ℝ)<p.2.val+1 := by dsimp [offset] at h0 h1; linarith
  have hn0 : p.2.val<q.2.val+1 := by exact_mod_cast hlt0
  have hn1 : q.2.val<p.2.val+1 := by exact_mod_cast hlt1
  have hi : p.2=q.2 := Fin.ext (by omega)
  refine ⟨hi,?_⟩
  rw [hi] at h0
  exact hmono.le_iff_le.mp (by linarith)

theorem data_antitone (h : Fin (S + 1) → ℝ)
    (hb : ∀ l, 0 ≤ h l ∧ h l ≤ 1 / 16) (hmono : StrictMono h)
    (choose : Fin (S + 1) → Fin N) (p q : Fin (S + 1) × Fin N)
    (hpq : point h p ≤ point h q) : score choose q ≤ score choose p := by
  obtain ⟨hi,hl⟩ := point_order h hb hmono p q hpq
  by_cases he : p.1=q.1
  · have hh : p=q := Prod.ext he hi
    rw [hh]
  · have hlt : p.1.val<q.1.val := lt_of_le_of_ne hl (fun hh ↦ he (Fin.ext hh))
    have hd : (p.1.val:ℝ)+1 ≤ q.1.val := by exact_mod_cast (show p.1.val+1≤q.1.val by omega)
    have hp := bonus_bounds choose p
    have hq := bonus_bounds choose q
    unfold score
    linarith

variable [NeZero N]

def read (h : Fin (S + 1) → ℝ) (choose : Fin (S + 1) → Fin N) : (Fin 2 → ℝ) → ℝ :=
  AntitoneInterpolation.read (point h) (score choose)
    (AntitoneInterpolation.coefficient (point h) (score choose))

theorem read_data (h : Fin (S + 1) → ℝ)
    (hb : ∀ l, 0 ≤ h l ∧ h l ≤ 1 / 16) (hmono : StrictMono h)
    (choose : Fin (S + 1) → Fin N) (p : Fin (S + 1) × Fin N) :
    read h choose (point h p)=score choose p :=
  AntitoneInterpolation.read_data _ _ (data_antitone h hb hmono choose) p

theorem read_antitone (h : Fin (S + 1) → ℝ) (choose : Fin (S + 1) → Fin N) :
    Antitone (read h choose) :=
  AntitoneInterpolation.read_antitone _ _ (AntitoneInterpolation.coefficient_nonnegative _ _)

theorem read_lipschitz (h : Fin (S + 1) → ℝ) (choose : Fin (S + 1) → Fin N) :
    ∃ K,LipschitzWith K (read h choose) :=
  ⟨_,AntitoneInterpolation.read_lipschitz _ _ (AntitoneInterpolation.coefficient_nonnegative _ _)⟩

end
end MindFormal.A695LearningValue.HoldingClock
