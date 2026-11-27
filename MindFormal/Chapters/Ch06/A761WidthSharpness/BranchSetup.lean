import MindFormal.Chapters.Ch06.A761WidthSharpness.Sought
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

/-! Section 7's current condition and the two-branch box. The member enters with the
activities `(x_j, x_ℓ, x_i) = (1, 1, 1/10)`, each trace equal to its activity, first value
components `(0, 1, 0)` on `(j, ℓ, i)`, every second component zero, every relation zero, a
previous `j`-pulse with residual refractory time `d` and the attention clock released at
`d`. On a draw where every non-sought innovation stays within `b` and the sought one within
`χK` through time one, the run stays in a fixed box: links within `d³C + b` of zero and
values within `d³C + b` of their entering values, both writers moving at rate `m = d³`. -/
namespace MindFormal.A761WidthSharpness
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld CountableContinuationRepair
open MindFormal.DeterministicBrownianShift.Joint
open scoped NNReal

/-- Section 7's entering state. -/
def branchState : State
  | .inl _ => 0
  | .inr (.inl k) => if k = 2 then 1 / 10 else 1
  | .inr (.inr (.inl (k, b, _))) => if k = 1 ∧ b = 0 then 1 else 0
  | .inr (.inr (.inr (k, _))) => if k = 2 then 1 / 10 else 1

theorem branchState_physical : PhysicalMindState branchState := by
  refine ⟨fun k ↦ ?_, fun k l ↦ ?_⟩
  · change (0 : ℝ) ≤ if k = 2 then 1 / 10 else 1
    split_ifs <;> norm_num
  · change (0 : ℝ) ≤ if k = 2 then 1 / 10 else 1
    split_ifs <;> norm_num

def branchStart : PhysicalState 3 2 Unit Unit := ⟨branchState, branchState_physical⟩

/-- Section 7's complete entering condition: the state, the attention release at `d` and the
residual `j`-pulse of length `d`. -/
def branchEntry (d : ℝ≥0) : Entry := ⟨branchStart, d, d⟩

theorem branchState_coord_le (c : Coord) : |branchState c| ≤ 1 := by
  rcases c with ij | (k | (⟨k, b, _⟩ | ⟨k, _⟩))
  · change |(0 : ℝ)| ≤ 1; norm_num
  · change |(if k = 2 then 1 / 10 else 1 : ℝ)| ≤ 1; split_ifs <;> norm_num
  · change |(if k = 1 ∧ b = 0 then 1 else 0 : ℝ)| ≤ 1; split_ifs <;> norm_num
  · change |(if k = 2 then 1 / 10 else 1 : ℝ)| ≤ 1; split_ifs <;> norm_num

/-- The box's activity and trace cap. -/
def boxX (χ K : ℝ) : ℝ := 3 + 2 * (χ * K)

/-- The member's writer bound on the box at unit rate. -/
def boxC (χ K : ℝ) : ℝ :=
  fullBoxDriftBound (mind 1 1 1).drift (mind_regular one_pos one_pos one_pos) 1 (boxX χ K + 2)

theorem boxC_nonneg {χ K : ℝ} (hχ : 0 ≤ χ) (hK : 0 ≤ K) : 0 ≤ boxC χ K :=
  fullBoxDriftBound_nonneg _ _ zero_le_one (by unfold boxX; positivity)

theorem box_norm {χ K : ℝ} (hχ : 0 ≤ χ) (hK : 0 ≤ K) (s : State)
    (hs : InCorridorBox branchState (boxX χ K) (boxX χ K) (1 / 2) (1 / 2) s) :
    ‖s‖ ≤ boxX χ K + 2 := by
  have hX : 3 ≤ boxX χ K := by unfold boxX; nlinarith [mul_nonneg hχ hK]
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun c ↦ ?_
  rw [Real.norm_eq_abs]
  rcases c with ⟨i, j⟩ | (k | (⟨k, b, t⟩ | ⟨k, l⟩))
  · have h := hs.2.2.1 i j
    have h0 := branchState_coord_le (.inl (i, j))
    change |s (.inl (i, j)) - branchState (.inl (i, j))| ≤ 1 / 2 at h
    have := abs_sub_abs_le_abs_sub (s (.inl (i, j))) (branchState (.inl (i, j)))
    linarith
  · have h := hs.1 k
    change 0 ≤ s (.inr (.inl k)) ∧ s (.inr (.inl k)) ≤ boxX χ K at h
    rw [abs_of_nonneg h.1]; linarith [h.2]
  · have h := hs.2.2.2 k b t
    have h0 := branchState_coord_le (.inr (.inr (.inl (k, b, t))))
    change |s (.inr (.inr (.inl (k, b, t)))) - branchState (.inr (.inr (.inl (k, b, t))))|
      ≤ 1 / 2 at h
    have := abs_sub_abs_le_abs_sub (s (.inr (.inr (.inl (k, b, t)))))
      (branchState (.inr (.inr (.inl (k, b, t)))))
    linarith
  · have h := hs.2.1 k l
    change 0 ≤ s (.inr (.inr (.inr (k, l)))) ∧ s (.inr (.inr (.inr (k, l)))) ≤ boxX χ K at h
    rw [abs_of_nonneg h.1]; linarith [h.2]

/-- Both writers are at most `m C` on the box. -/
theorem box_writer {χ ς χ' K : ℝ} (hχ' : 0 ≤ χ') (hK : 0 ≤ K) (s : State)
    (hs : InCorridorBox branchState (boxX χ' K) (boxX χ' K) (1 / 2) (1 / 2) s)
    (u q : Fin 3 → ℝ) (hu0 : 0 ≤ u) (hu : u ∈ ({input} : Set (Fin 3 → ℝ)))
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (c : Coord) :
    |assembledDrift (mind 1 χ ς).drift u q s c| ≤ boxC χ' K := by
  have hun : ‖u‖ ≤ 1 := by
    rw [mem_singleton_iff.mp hu]; exact_mod_cast input_norm
  have hqn : ‖q‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rcases hq i with h | h <;> simp_all
  have hb := physicalDrift_box_bound (mind 1 1 1).drift
    (mind_regular one_pos one_pos one_pos) zero_le_one
    (by unfold boxX; positivity) u q s hun hqn (box_norm hχ' hK s hs) hu0 hq
    (fun i l ↦ (hs.2.1 i l).1)
  have hc := norm_le_pi_norm (assembledDrift (mind 1 1 1).drift u q s) c
  rw [Real.norm_eq_abs] at hc
  exact hc.trans hb

theorem box_relation {m χ ς χ' K : ℝ} (hm : 0 ≤ m) (hχ' : 0 ≤ χ') (hK : 0 ≤ K) (s : State)
    (hs : InCorridorBox branchState (boxX χ' K) (boxX χ' K) (1 / 2) (1 / 2) s)
    (u q : Fin 3 → ℝ) (hu0 : 0 ≤ u) (hu : u ∈ ({input} : Set (Fin 3 → ℝ)))
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i j : Fin 3) :
    |assembledDrift (mind m χ ς).drift u q s (.inl (i, j))| ≤ m * boxC χ' K := by
  rw [drift_relation_scale, abs_mul, abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (box_writer hχ' hK s hs u q hu0 hu hq _) hm

theorem box_value {m χ ς χ' K : ℝ} (hm : 0 ≤ m) (hχ' : 0 ≤ χ') (hK : 0 ≤ K) (s : State)
    (hs : InCorridorBox branchState (boxX χ' K) (boxX χ' K) (1 / 2) (1 / 2) s)
    (u q : Fin 3 → ℝ) (hu0 : 0 ≤ u) (hu : u ∈ ({input} : Set (Fin 3 → ℝ)))
    (hq : ∀ i, q i ∈ ({0, 1} : Set ℝ)) (i : Fin 3) (b : Fin 2) (t : Unit) :
    |assembledDrift (mind m χ ς).drift u q s (.inr (.inr (.inl (i, b, t))))| ≤
      m * boxC χ' K := by
  rw [drift_value_scale, abs_mul, abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (box_writer hχ' hK s hs u q hu0 hu hq _) hm

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous] {B : Coord → ℝ≥0 → Ω → ℝ}
  {hB : BrownianFiltration μ ℱ B} {hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s}

/-- The member of the two-branch family at `d`: gain and learning `d³`, noise `d` off the
sought activity, `χ` on it, and the entering condition of section 7. -/
abbrev BranchDraw (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) {χ : ℝ} (hχ : 0 < χ) (d : ℝ≥0)
    (hd : 0 < d) (ω : Ω) :=
  Draw hB hnull (pow_pos (NNReal.coe_pos.mpr hd) 3) hχ (NNReal.coe_pos.mpr hd)
    (branchEntry d) 1 ω

/-- The good draw's innovation bounds through time one. -/
structure Quiet (hB : BrownianFiltration μ ℱ B) (χ K b : ℝ) (d : ℝ≥0) (ω : Ω) : Prop where
  others : ∀ s : ℝ≥0, s ≤ 1 → ∀ c : Coord, c ≠ ci → (d : ℝ) * |continuousSource hB c s ω| ≤ b
  sought : ∀ s : ℝ≥0, s ≤ 1 → |continuousSource hB ci s ω| ≤ K
  early : ∀ s : ℝ≥0, s ≤ d → χ * |continuousSource hB ci s ω| ≤ 1 / 40

/-- The two-branch family's smallness conditions. -/
structure Small (χ K b : ℝ) (d : ℝ≥0) : Prop where
  χ_pos : 0 < χ
  K_pos : 0 < K
  b_pos : 0 < b
  b_le : b ≤ 1 / 8
  d_pos : 0 < d
  d_le : (d : ℝ) ≤ 1 / 20
  close : (d : ℝ) ^ 3 * boxC χ K + b < 1 / 2
  ell : ((d : ℝ) ^ 3 * boxC χ K + b) * (20 + 30 * boxX χ K) < 2

namespace Small
variable {χ K b : ℝ} {d : ℝ≥0}

/-- The links' and values' motion bound. -/
def wbar (_S : Small χ K b d) : ℝ := (d : ℝ) ^ 3 * boxC χ K + b

theorem wbar_nonneg (S : Small χ K b d) : 0 ≤ S.wbar := by
  unfold wbar
  have := boxC_nonneg S.χ_pos.le S.K_pos.le
  have := S.b_pos
  positivity

end Small

theorem level_ne (χ ς : ℝ) {c : Coord} (hc : c ≠ ci) (hct : ∀ i l, c ≠ .inr (.inr (.inr (i, l)))) :
    level χ ς c = ς := by
  rcases c with ij | (k | (ibt | il))
  · rfl
  · change (if k = 2 then χ else ς) = ς
    split_ifs with h
    · subst h; exact absurd rfl hc
    · rfl
  · rfl
  · exact absurd rfl (hct il.1 il.2)

/-- The box on a good draw: links and values within `wbar` of entry through time one. -/
theorem branch_box {χ : ℝ} {hχ : 0 < χ} {K b : ℝ} {d : ℝ≥0} (S : Small χ K b d) {ω : Ω}
    (D : BranchDraw hB hnull hχ d S.d_pos ω) (Q : Quiet hB χ K b d ω) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      InCorridorBox branchState (boxX χ K) (boxX χ K) (1 / 2) (1 / 2) (D.real.path.state t) ∧
      (∀ i j, |mindRelation (D.real.path.state t) i j| ≤ S.wbar) ∧
      (∀ i b' τ, |mindValue (D.real.path.state t) i b' τ - mindValue branchState i b' τ| ≤
        S.wbar) := by
  set P := D.real.path
  have h0 : P.state 0 = branchState := D.state0
  have hd0 : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  have hK := S.K_pos.le
  have hχ0 := hχ.le
  have hb := S.b_pos.le
  have hdriver (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (c : Coord) (hc : c ≠ ci)
      (hct : ∀ i l, c ≠ .inr (.inr (.inr (i, l)))) : |P.driver s.toNNReal c| ≤ b := by
    have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr hs.2
    rw [D.driver _ hs1, level_ne χ (d : ℝ) hc hct, abs_mul,
      abs_of_nonneg (NNReal.coe_nonneg d)]
    exact Q.others _ hs1 c hc
  have hbox := P.box_closure (t1 := 1) (H := 1) (X := boxX χ K) (Xr := boxX χ K)
    (ρW := 1 / 2) (ρv := 1 / 2) (KW := (d : ℝ) ^ 3 * boxC χ K) (Kv := (d : ℝ) ^ 3 * boxC χ K)
    (ϖx := χ * K + b) (ϖW := b) (ϖv := b) (lam := 1) (Ureg := {input}) le_rfl le_rfl
    (by intro i l; rw [h0]; change (if i = 2 then 1 / 10 else 1 : ℝ) ≤ boxX χ K
        unfold boxX; split_ifs <;> nlinarith [mul_nonneg hχ0 hK])
    (by intro l; rw [D.data]; change ((1 : ℚ) : ℝ) ≤ 1; norm_num)
    (mul_nonneg hd0 (boxC_nonneg hχ0 hK)) (mul_nonneg hd0 (boxC_nonneg hχ0 hK))
    (fun s _ ↦ by rw [D.input]; exact mem_singleton _)
    (by intro s hs u q hu0 hu hq i j; rw [D.data]; rw [h0] at hs
        exact box_relation hd0 hχ0 hK s hs u q hu0 hu hq i j)
    (by intro s hs u q hu0 hu hq i b' τ; rw [D.data]; rw [h0] at hs
        exact box_value hd0 hχ0 hK s hs u q hu0 hu hq i b' τ)
    (by
      intro s hs i
      by_cases hi : i = 2
      · subst hi
        have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr hs.2
        rw [D.driver _ hs1]
        change |(if (2 : Fin 3) = 2 then χ else (d : ℝ)) * _| ≤ _
        simp only [↓reduceIte, abs_mul, abs_of_pos hχ]
        nlinarith [Q.sought _ hs1]
      · have := hdriver s hs (.inr (.inl i)) (fun h ↦ hi (by cases h; rfl))
          (fun _ _ h ↦ by cases h)
        linarith [mul_nonneg hχ0 hK])
    (fun s hs i j ↦ hdriver s hs (.inl (i, j)) (fun h ↦ by cases h) (fun _ _ h ↦ by cases h))
    (fun s hs i b' τ ↦ hdriver s hs (.inr (.inr (.inl (i, b', τ)))) (fun h ↦ by cases h)
      (fun _ _ h ↦ by cases h))
    (by have := S.close; linarith) (by have := S.close; linarith)
    (by
      intro i
      rw [h0, D.data]
      have hx : mindActivity branchState i ≤ 1 := by
        change (if i = 2 then 1 / 10 else 1 : ℝ) ≤ 1; split_ifs <;> norm_num
      have hg : (mind ((d : ℝ) ^ 3) χ (d : ℝ)).drift.activity.g = 1 / 10 :=
        mind_g (m := (d : ℝ) ^ 3) (χ := χ) (ς := (d : ℝ))
      rw [hg]
      unfold boxX
      have := S.b_le
      have hm : max (mindActivity branchState i) (1 - 1 / 10) ≤ 1 := max_le hx (by norm_num)
      linarith)
  intro t ht
  obtain ⟨hin, -, hW, hv, -⟩ := hbox t ht
  refine ⟨h0 ▸ hin, fun i j ↦ ?_, fun i b' τ ↦ ?_⟩
  · have h := hW i j
    rw [h0] at h
    change |mindRelation (P.state t) i j - 0| ≤ _ at h
    rw [sub_zero] at h
    unfold Small.wbar
    nlinarith [mul_nonneg hd0 (boxC_nonneg hχ0 hK), ht.2]
  · have h := hv i b' τ
    rw [h0] at h
    unfold Small.wbar
    nlinarith [mul_nonneg hd0 (boxC_nonneg hχ0 hK), ht.2]

end
end MindFormal.A761WidthSharpness
