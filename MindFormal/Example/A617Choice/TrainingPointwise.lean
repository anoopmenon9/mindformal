import MindFormal.Example.A617Choice.TrainingNativeWriters
import MindFormal.Example.A617Choice.TrainingDrive

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A617Choice.TrainingFamily
noncomputable section
open Set Matrix A617Judgment.SupportLearning
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} (P : Parameters d)

def slowState (s : State d) : Slow d → ℝ
  | .inl (i, j) => mindRelation s i j
  | .inr (i, b) => mindValue s i b ()

def slowCoordinate : Slow d → PageFamily.Coord (d + 3)
  | .inl c => .inl c
  | .inr (i, b) => .inr (.inr (.inl (i, b, ())))

theorem slowState_apply (s : State d) (c : Slow d) : slowState s c = s (slowCoordinate c) := by
  cases c <;> rfl

def slowDrift (s : State d) (u q : Fin (d + 3) → ℝ) : Slow d → ℝ :=
  fun c ↦ assembledDrift (driftData P) u q s (slowCoordinate c)

def trainingFW (U D εA X K : ℝ) : ℝ :=
  X * ((1 - P.base.β) * trainingDriveMax P U D εA + P.base.β * X) +
    ((d + 3 : ℝ) * (1 - P.base.β) * X ^ 2 + P.base.β * X) * K

def trainingLip (U X : ℝ) : ℝ := max
  (P.base.m * ((d + 3 : ℝ) * (1 - P.base.β) * X ^ 2 + P.base.β * X + (1 - P.base.β) * X * U))
  (2 * P.η * (d + 3 : ℝ) * (2 * P.base.rate + 1) * X ^ 2)

def trainingGW (U D εA X K δ : ℝ) : ℝ :=
  P.base.m * (((1 - P.base.β) * U * (P.ε₀ + P.L) + P.base.β * (X + (1 - P.base.activity.g)) +
    ((d + 3 : ℝ) * (1 - P.base.β) * (X + (1 - P.base.activity.g)) + P.base.β) * K) * δ +
    (1 - P.base.β) * X * trainingExtra P D εA + P.εM * trainingFW P U D εA X K)

def trainingGv (b : Fin 2) (D εκ X V δ : ℝ) : ℝ :=
  (mind P).η b * ((D + (d + 3 : ℝ) * (2 * P.base.rate + 1) * (X + (1 - P.base.activity.g)) * V)
    * δ + X * εκ)

def trainingGap (U D εA εκ X K V δ : ℝ) : ℝ :=
  max (trainingGW P U D εA X K δ)
    (max (trainingGv P 0 D εκ X V δ) (trainingGv P 1 D εκ X V δ))

def baselineWriter (U : ℝ) (reward : Fin 2 → Fin d → ℝ) (a : Fin d)
    (xb rb : Fin d → ℝ) (v : Slow d → ℝ) : Slow d → ℝ
  | .inl (i, j) => relationWriter P.base.β P.base.m
      (fun k ↦ U * requested a k * (P.ε₀ + v (.inr (k, 0)))) (expand xb) (expand rb)
      (fun k l ↦ v (.inl (k, l))) i j
  | .inr (i, b) => valueWriter ((mind P).η b) P.base.rate 1 (fun k ↦ reward k a)
      (expand xb) (expand rb) (fun k b ↦ v (.inr (k, b))) i b

theorem block_affine (U : ℝ) (reward : Fin 2 → Fin d → ℝ) (a : Fin d)
    (xb rb : Fin d → ℝ) (v : Slow d → ℝ) :
    (fun c ↦ ((block P U).force reward c).eval a xb rb) -
      (fun c k ↦ ((block P U).coefficient c k).eval a xb rb) *ᵥ v =
      baselineWriter P U reward a xb rb v := by
  funext c
  rw [Pi.sub_apply, (block P U).affine_identity]
  rcases c with ⟨i, j⟩|⟨i, b⟩ <;>
    simp only [block, Training.Block.rowRate, Training.Block.unitParameters,
      SlowParameters.affineWriter, baselineWriter, relationWriter, valueWriter]
  all_goals ring

/-- The RT1.12 drift inequality on the full original state, before any
stopping argument. Only the reference positive bank is on the affine
branch; actual signed values, links, both writers and focus remain live. -/
theorem training_pointwise {U D εA εκ X K V δ : ℝ}
    (hU : 0 ≤ U) (hD : 0 ≤ D) (hA : 0 ≤ εA)
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hV : 0 ≤ V) (hδ : 0 ≤ δ)
    (s : State d) (hs : PhysicalMindState s)
    (hx : ∀ i, |mindActivity s i| ≤ X) (hr : ∀ i, |mindTrace s i ()| ≤ X)
    (hW : ∀ i j, |mindRelation s i j| ≤ K)
    (u q : Fin (d + 3) → ℝ) (hu : 0 ≤ u) (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ))
    (reward : Fin 2 → Fin d → ℝ) (a : Fin d)
    (hua : u (a.castAdd 3) = U)
    (hur : ∀ i, i ≠ a.castAdd 3 → u i ≤ εA + (if i ∈ primarySet d then P.dp * D else 0))
    (hdose : ∀ b, |reward b a| ≤ D)
    (hrew : ∀ b, |u (primaryPort d b) / P.dp - reward b a| ≤ εκ)
    (xb rb : Fin d → ℝ)
    (hxb : ∀ i, |expand xb i| ≤ 1 - P.base.activity.g)
    (hrb : ∀ i, |expand rb i| ≤ 1 - P.base.activity.g)
    (hxd : ∀ i, |mindActivity s i - expand xb i| ≤ δ)
    (hrd : ∀ i, |mindTrace s i () - expand rb i| ≤ δ)
    (v : Slow d → ℝ) (hWb : ∀ i j, |v (.inl (i, j))| ≤ K)
    (hvb : ∀ i b, |v (.inr (i, b))| ≤ V)
    (hbranch : ∀ i, 0 ≤ v (.inr (i, 0)) ∧ v (.inr (i, 0)) ≤ P.L) :
    ‖slowDrift P s u q - baselineWriter P U reward a xb rb v‖ ≤
      trainingLip P U X * ‖slowState s - v‖ + trainingGap P U D εA εκ X K V δ := by
  let e := ‖slowState s - v‖
  have he : 0 ≤ e := norm_nonneg _
  have hc (c : Slow d) : |slowState s c - v c| ≤ e := by
    simpa only [e, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (slowState s - v) c
  have hβ := P.base.β_pos.le
  have hβ1 := P.base.β_lt_one.le
  have hβ' : 0 ≤ 1 - P.base.β := sub_nonneg.mpr hβ1
  have hm := P.base.m_pos.le
  have hη := P.η_pos.le
  have hrate := P.base.rate_pos.le
  have hε := P.ε₀_pos.le
  have hL := P.L_pos.le
  have hF := P.εF_pos.le
  have hM := P.εM_pos.le
  have hdp := P.dp_pos.le
  have hAb : 0 ≤ 1 - P.base.activity.g := sub_nonneg.mpr P.base.activity.g_lt_one.le
  have hd := training_drive_bounds P hU hD hA he a u q hu hq hua hur
    (mindValue s) (fun i ↦ v (.inr (i, 0))) hbranch (fun i ↦ hc (.inr (i, 0)))
  have hreq (i : Fin (d + 3)) : U * requested a i * (P.ε₀ + v (.inr (i, 0))) =
      if i = a.castAdd 3 then U * (P.ε₀ + v (.inr (i, 0))) else 0 := by
    have hi : i.val = a.val ↔ i = a.castAdd 3 := ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    simp only [requested, hi]
    split_ifs <;> ring
  have hFW : 0 ≤ trainingFW P U D εA X K := by
    unfold trainingFW trainingDriveMax
    positivity
  have hGW : 0 ≤ trainingGW P U D εA X K δ := by
    unfold trainingGW trainingExtra
    positivity
  have hLip : 0 ≤ trainingLip P U X :=
    (by positivity : 0 ≤ P.base.m * ((d + 3 : ℝ) * (1 - P.base.β) * X ^ 2 + P.base.β * X +
      (1 - P.base.β) * X * U)).trans (le_max_left _ _)
  have hbound : 0 ≤ trainingLip P U X * e + trainingGap P U D εA εκ X K V δ :=
    add_nonneg (mul_nonneg hLip he) (hGW.trans (le_max_left _ _))
  apply (pi_norm_le_iff_of_nonneg hbound).2
  intro c
  rw [Real.norm_eq_abs, Pi.sub_apply]
  rcases c with ⟨i, j⟩|⟨i, b⟩
  · have hactual := Training.relation_writer_bound (E := trainingDriveMax P U D εA)
      hβ hβ1 hm hX hK
      (fun k ↦ drive P.ε₀ P.L P.εF (u k) (q k) (mindValue s k))
      (mindActivity s) (fun k ↦ mindTrace s k ()) (mindRelation s) hd.2.2 hx hr hW
    have hh := Training.relation_training_distance (extra := trainingExtra P D εA)
      (FW := trainingFW P U D εA X K) hβ hβ1 hm hX hδ he hU hε hL hK
      (by unfold trainingExtra; positivity) hM (native_gain_ratio P s u)
      (fun k ↦ drive P.ε₀ P.L P.εF (u k) (q k) (mindValue s k))
      (fun k ↦ U * requested a k * (P.ε₀ + v (.inr (k, 0))))
      (mindActivity s) (fun k ↦ mindTrace s k ()) (expand xb) (expand rb)
      (mindRelation s) (fun k l ↦ v (.inl (k, l))) hx hr hxb hxd hrd
      (fun k l ↦ hc (.inl (k, l))) hWb
      (fun k ↦ by rw [hreq]; exact hd.1 k) (fun k ↦ by rw [hreq]; exact hd.2.1 k)
      (fun k l ↦ by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, trainingFW]
        using hactual k l) i j
    change |assembledDrift (driftData P) u q s (.inl (i, j)) - _| ≤ _
    rw [native_relation_writer]
    apply hh.trans
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) he) (le_max_left _ _)
  · have hηb := (admission P).learning_positive b |>.le
    have hh := Training.value_training_distance hηb hrate (by norm_num : (0 : ℝ) < 1)
      hX hδ he hV hD (fun k ↦ u (primaryPort d k) / P.dp) (fun k ↦ reward k a)
      hdose hrew (mindActivity s) (fun k ↦ mindTrace s k ()) (expand xb) (expand rb)
      (fun k b ↦ mindValue s k b ()) (fun k b ↦ v (.inr (k, b))) hx hr hxb hrb hxd hrd
      (fun k b ↦ hc (.inr (k, b))) hvb i b
    change |assembledDrift (driftData P) u q s (.inr (.inr (.inl (i, b, ())))) - _| ≤ _
    rw [native_value_writer P s hs]
    apply hh.trans
    have hηmax : (mind P).η b ≤ 2 * P.η := by fin_cases b <;> simp [mind]; linarith
    have hl := mul_le_mul_of_nonneg_right hηmax
      (by positivity : 0 ≤ (d + 3 : ℝ) * (2 * P.base.rate + 1) * X ^ 2)
    have hgv : trainingGv P b D εκ X V δ ≤
        max (trainingGv P 0 D εκ X V δ) (trainingGv P 1 D εκ X V δ) := by
      fin_cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, div_one]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ he
      exact (by nlinarith [hl] : (mind P).η b * (d + 3 : ℝ) * (2 * P.base.rate + 1) * X ^ 2 ≤
        2 * P.η * (d + 3 : ℝ) * (2 * P.base.rate + 1) * X ^ 2).trans (le_max_right _ _)
    · exact hgv.trans (le_max_right _ _)

end
end MindFormal.A617Choice.TrainingFamily
