import MindFormal.Chapters.Ch06.A761WidthSharpness.Mind
import MindFormal.Run.PhysicalNativeReads
import MindFormal.Equations.TargetLipschitz
import MindFormal.Equations.BoxCoefficients
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! The member's reads, read off its definition: the attention guard of each content is
`min (x - 1/5) (v₂(1) + 1)` and its score `v₂(1)`; every transformed input is
`[D(u, q, v) + Σ_l W x_l]₊`; and the gain `m` and learning rate `m` scale both writers, so
the relation and value drifts are `m` times the member's at `m = 1`. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set
open scoped NNReal BigOperators

variable {m χ ς : ℝ}

theorem mind_ν : (mind m χ ς).activity.ν = 1 := by
  change ((1 : ℚ) : ℝ) = 1; norm_num
theorem mind_σ : (mind m χ ς).activity.σ = 1 := by
  change ((1 : ℚ) : ℝ) = 1; norm_num
theorem mind_g : (mind m χ ς).activity.g = 1 / 10 := by
  change ((1 / 10 : ℚ) : ℝ) = 1 / 10; norm_num
theorem mind_awareness : (mind m χ ς).reads.awarenessBar = 1 / 5 := by
  change ((1 / 5 : ℚ) : ℝ) = 1 / 5; norm_num
theorem mind_attentionBar : (mind m χ ς).reads.attentionBar = -1 := by
  change ((-1 : ℚ) : ℝ) = -1; norm_num
theorem mind_pause_attention : (mind m χ ς).pause true = 2 := by
  change ((if true then 2 else 1 : ℚ) : ℝ) = 2; norm_num
theorem mind_pause_pos (c : Bool) : 0 < (mind m χ ς).pause c := by
  change (0 : ℝ) < ((if c then 2 else 1 : ℚ) : ℝ)
  cases c <;> norm_num

/-- The attention read of a content is its second value component at the horizon. -/
theorem attention_eq (z : NativeReadState 2 Unit) :
    (mind m χ ς).reads.attention z = z.val.2 1 () := by
  change linearRead ((0 : ℚ) : ℝ) (fun b t ↦ ((if b = 1 then 1 else 0 : ℚ) : ℝ)) z.val = _
  rw [linearRead_apply]
  simp [Fin.sum_univ_two]

/-- The attention guard: aware, and its score at least the threshold `-1`. -/
theorem guard_eq (s : PhysicalState 3 2 Unit Unit) (k : Fin 3) :
    (mind m χ ς).reads.guards true s k =
      min (mindActivity s.val k - 1 / 5) (mindValue s.val k 1 () + 1) := by
  change min (mindActivity s.val k - (mind m χ ς).reads.awarenessBar)
    ((mind m χ ς).reads.attention (physicalReadState k s) -
      (mind m χ ς).reads.attentionBar) = _
  rw [attention_eq, mind_awareness, mind_attentionBar, sub_neg_eq_add]
  rfl

/-- The attention score is the second value component at the horizon. -/
theorem score_eq (s : PhysicalState 3 2 Unit Unit) (k : Fin 3) :
    (mind m χ ς).reads.scores true s k = mindValue s.val k 1 () := by
  change (mind m χ ς).reads.attention (physicalReadState k s) = _
  rw [attention_eq]
  rfl

/-- Every transformed input: `[D(u_k, q_k, v_k) + Σ_l W_kl x_l]₊`. -/
theorem inputs_eq (u q : Fin 3 → ℝ) (s : State) (k : Fin 3) :
    assembledInputs (mind m χ ς).drift u q s k =
      max (drive (u k) (q k) (mindValue s k) +
        ∑ l, mindRelation s k l * mindActivity s l) 0 := by
  change max (rawInput (fun j ↦ drive (u j) (q j) (mindValue s j))
    (fun j ↦ ∑ l : Unit, ((0 : ℚ) : ℝ) * mindTrace s j l) (mindRelation s) (mindActivity s) k)
      0 = _
  simp [rawInput]

/-- The normalized target of a content, from the member's transformed inputs. -/
theorem target_eq (u q : Fin 3 → ℝ) (s : State) (k : Fin 3) :
    normalizedTarget (mind m χ ς).activity.σ (mind m χ ς).activity.g
      (assembledInputs (mind m χ ς).drift u q s) k =
    normalizedTarget 1 (1 / 10) (assembledInputs (mind m χ ς).drift u q s) k := by
  rw [mind_σ, mind_g]

/-- The relation writer is `m` times the member's at `m = 1`. -/
theorem drift_relation_scale (u q : Fin 3 → ℝ) (s : State) (i j : Fin 3) :
    assembledDrift (mind m χ ς).drift u q s (.inl (i, j)) =
      m * assembledDrift (mind 1 χ ς).drift u q s (.inl (i, j)) := by
  simp only [assembledDrift, Sum.elim_inl]
  change _ * m = m * (_ * 1)
  exact (by intro a; ring : ∀ a : ℝ, a * m = m * (a * 1)) _

/-- The value writer is `m` times the member's at `m = 1`. -/
theorem drift_value_scale (u q : Fin 3 → ℝ) (s : State) (i : Fin 3) (b : Fin 2) (t : Unit) :
    assembledDrift (mind m χ ς).drift u q s (.inr (.inr (.inl (i, b, t)))) =
      m * assembledDrift (mind 1 χ ς).drift u q s (.inr (.inr (.inl (i, b, t)))) := by
  simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl]
  change _ * m * _ = m * (_ * 1 * _)
  exact (by intro a c; ring : ∀ a c : ℝ, a * m * c = m * (a * 1 * c)) _ _

theorem sat_le_abs (z : ℝ) : sat z ≤ |z| := by
  unfold sat
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg z]

/-- `79/210`: the sought target with `j` attended, at zero relations and the entering values. -/
theorem target_star :
    normalizedTarget (C := Fin 3) 1 (1 / 10) ![1 / 10, 0, 1] 2 = 79 / 210 := by
  simp [normalizedTarget, pool, Fin.sum_univ_three]
  norm_num

end
end MindFormal.A761WidthSharpness
