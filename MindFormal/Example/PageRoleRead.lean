import MindFormal.Example.PageRoleBounds
set_option linter.style.header false

/-! PG1.11: sharp query targets in the full normalized pool. -/
namespace MindFormal.PageFamily
noncomputable section
open Set
open scoped BigOperators

variable {N : ℕ}

/-- The query's directly presented instruction, before its bounded return. -/
def roleCueInput (P : Parameters N) (cue : Fin N) (i : Fin N) : ℝ :=
  if i = cue then P.activity.σ else 0

def roleCueTarget (P : Parameters N) (X Q : ℝ) : ℝ :=
  (P.activity.σ-roleRawError P X Q)/(2*P.activity.σ+N*roleRawError P X Q)-P.activity.g

def roleCueActivity (P : Parameters N) (X Q b : ℝ) : ℝ := roleCueTarget P X Q/2-4*b

def roleRightTarget (P : Parameters N) (X Q w Δ b : ℝ) : ℝ :=
  max (((w-Δ)*roleCueActivity P X Q b-(N-1)*Δ*X)/
    (2*P.activity.σ+N*roleRawError P X Q)-P.activity.g) 0

def roleLeftTarget (P : Parameters N) (X Δ : ℝ) : ℝ :=
  (4*P.a+P.a*X+N*Δ*X)/P.activity.σ

def roleLeftScore (P : Parameters N) (X Δ x₀ b : ℝ) : ℝ :=
  x₀+roleLeftTarget P X Δ+4*b+2*P.a

def roleRightScore (P : Parameters N) (X Q w Δ b h : ℝ) : ℝ :=
  roleRightTarget P X Q w Δ b*(1-Real.exp (-P.activity.ν*(h-Real.log 2/P.activity.ν)))-4*b-2*P.a

/-- PG1.12's entering-activity allowance after a blank of length t. -/
def roleBlankBound (P : Parameters N) (X K b t : ℝ) : ℝ :=
  X*Real.exp (-P.activity.ν*(1-N*K/P.activity.σ)*t)+
    (P.a*(X+4)/P.activity.σ+4*b)/(1-N*K/P.activity.σ)

/-- The sharp full-pool upper bound for an instruction or a presented copy.
Every recurrent competitor is included, also those below awareness. -/
theorem role_query_pool (P : Parameters N) (z : MindState (Fin N) 2 Unit Unit)
    (u q : Fin N → ℝ) (cue : Fin N) {X Q : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hr : ∀ i, mindTrace z i () ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ Q)
    (hu : 0 ≤ u) (hret : ∀ i, |u i - roleCueInput P cue i| ≤ P.a)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    let J := assembledInputs (canonicalPresenceData (mind P).drift) u q z
    pool P.activity.σ J ≤ 2*P.activity.σ+N*roleRawError P X Q ∧
      P.activity.σ-roleRawError P X Q ≤ J cue := by
  let J := assembledInputs (canonicalPresenceData (mind P).drift) u q z
  have hσ := P.activity.σ_pos
  have hi : ∀ i, |J i - roleCueInput P cue i| ≤ roleRawError P X Q := by
    intro i
    exact (input_perturbation P z u (roleCueInput P cue) q hz hx hr hW hu
      (fun k ↦ by unfold roleCueInput; split_ifs <;> positivity) hret hq i).trans_eq
        (by unfold roleRawError; ring)
  have hs : (∑ i, roleCueInput P cue i) = P.activity.σ := by simp [roleCueInput]
  constructor
  · change P.activity.σ+∑ i, J i ≤ _
    calc
      _ ≤ P.activity.σ+∑ i, (roleCueInput P cue i+roleRawError P X Q) :=
        add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ by linarith [(abs_le.mp (hi i)).2])
      _ = _ := by rw [Finset.sum_add_distrib, hs]; simp; ring
  · have hh := (abs_le.mp (hi cue)).1
    simp only [roleCueInput, ite_true] at hh
    linarith

/-- A raw numerator lower bound and full-pool upper bound give the clipped
lower target, including when the proposed numerator is negative. -/
theorem normalizedTarget_lower {σ g A D : ℝ} (J : Fin N → ℝ) (i : Fin N)
    (hσ : 0 < σ) (hJ : 0 ≤ J) (hA : A ≤ J i) (hD : pool σ J ≤ D) :
    max (A/D-g) 0 ≤ normalizedTarget σ g J i := by
  exact max_le_max (sub_le_sub_right (div_le_div₀ (hJ i) hA (pool_pos σ J hσ hJ) hD) g) le_rfl

/-- The floor alone gives the unshown-role target's upper bound. -/
theorem normalizedTarget_upper {σ g A : ℝ} (J : Fin N → ℝ) (i : Fin N)
    (hσ : 0 < σ) (hg : 0 ≤ g) (hJ : 0 ≤ J) (hA : J i ≤ A) :
    normalizedTarget σ g J i ≤ A/σ := by
  have hA0 : 0 ≤ A := (hJ i).trans hA
  have hp : σ ≤ pool σ J := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hJ j)
  have hh := div_le_div₀ hA0 hA hσ hp
  exact max_le (by linarith) (div_nonneg hA0 hσ.le)

/-- PG1.11's direct cue target, also used unchanged for the copied literal. -/
theorem role_cue_target_lower (P : Parameters N) (z : MindState (Fin N) 2 Unit Unit)
    (u q : Fin N → ℝ) (cue : Fin N) {X Q : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hr : ∀ i, mindTrace z i () ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ Q)
    (hu : 0 ≤ u) (hret : ∀ i, |u i - roleCueInput P cue i| ≤ P.a)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    roleCueTarget P X Q ≤ normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift) u q z) cue := by
  have hh := role_query_pool P z u q cue hz hx hr hW hu hret hq
  exact (le_max_left _ _).trans (normalizedTarget_lower _ cue P.activity.σ_pos
    (fun _ ↦ le_max_right _ _) hh.2 hh.1)

/-- The full right row keeps the learned cue contribution and every adverse
competitor. All arguments are local coefficient bounds, discharged on the run. -/
theorem role_row_lower {w Δ X Xo : ℝ} (W x : Fin N → ℝ) (cue : Fin N)
    (hw : 0 ≤ w) (hΔ : 0 ≤ Δ) (hcue : w ≤ W cue) (hxcue : Xo ≤ x cue)
    (hW : ∀ j, j ≠ cue → -Δ ≤ W j) (hx : ∀ j, 0 ≤ x j ∧ x j ≤ X) :
    w*Xo-(N-1)*Δ*X ≤ ∑ j, W j*x j := by
  classical
  have hc : w*Xo ≤ W cue*x cue :=
    (mul_le_mul_of_nonneg_left hxcue hw).trans
      (mul_le_mul_of_nonneg_right hcue (hx cue).1)
  have ho : ∑ j ∈ Finset.univ.erase cue, -(Δ*X) ≤ ∑ j ∈ Finset.univ.erase cue, W j*x j :=
    Finset.sum_le_sum fun j hj ↦ by
      have hh := mul_le_mul_of_nonneg_right (hW j (Finset.ne_of_mem_erase hj)) (hx j).1
      nlinarith [mul_le_mul_of_nonneg_left (hx j).2 hΔ]
  have hn : ((Finset.univ.erase cue).card : ℝ) = N-1 := by
    have hh : ((Finset.univ.erase cue).card : ℝ)+1=N := by
      exact_mod_cast (show (Finset.univ.erase cue).card+1=N by
        simpa using Finset.card_erase_add_one (Finset.mem_univ cue))
    linarith
  simp only [Finset.sum_const, nsmul_eq_mul, hn] at ho
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cue)]
  linarith

/-- PG1.11's right-role target lower bound uses the cue link and every
other right-row entry. No competitor, diagonal or value contribution is reset. -/
theorem role_right_target_lower (P : Parameters N) (z : MindState (Fin N) 2 Unit Unit)
    (u q : Fin N → ℝ) (role cue : Fin N) {X Q w Δ b : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hr : ∀ i, mindTrace z i () ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ Q)
    (hu : 0 ≤ u) (hret : ∀ i, |u i - roleCueInput P cue i| ≤ P.a)
    (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (hw : Δ ≤ w) (hΔ : 0 ≤ Δ)
    (hcue : w - Δ ≤ mindRelation z role cue)
    (hrow : ∀ j, j ≠ cue → -Δ ≤ mindRelation z role j)
    (hxcue : roleCueActivity P X Q b ≤ mindActivity z cue) :
    roleRightTarget P X Q w Δ b ≤ normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift) u q z) role := by
  let J := assembledInputs (canonicalPresenceData (mind P).drift) u q z
  have hp := (role_query_pool P z u q cue hz hx hr hW hu hret hq).1
  have hs := role_row_lower (mindRelation z role) (mindActivity z) cue (sub_nonneg.mpr hw)
    hΔ hcue hxcue hrow (fun k ↦ ⟨hz.1 k, hx k⟩)
  have hd := (drive_bounds P.a_pos.le (hu role) (hq role) (mindValue z role)).1
  have hres := mul_nonneg P.a_pos.le (hz.2 role ())
  have hraw : (w-Δ)*roleCueActivity P X Q b-(N-1)*Δ*X ≤
      corridorRaw (canonicalPresenceData (mind P).drift) u q z role := by
    change _ ≤ drive P.a (u role) (q role) (mindValue z role)+P.a*mindTrace z role ()+
      ∑ j, mindRelation z role j*mindActivity z j
    linarith [show (0 : ℝ) ≤ u role from hu role]
  exact normalizedTarget_lower J role P.activity.σ_pos (fun _ ↦ le_max_right _ _)
    (hraw.trans (le_max_left _ _)) hp

/-- PG1.11's unshown-role target upper bound, with the actual nonzero
bounded return, native pulse and both value reads retained. -/
theorem role_left_target_upper (P : Parameters N) (z : MindState (Fin N) 2 Unit Unit)
    (u q : Fin N → ℝ) (role cue : Fin N) (hne : role ≠ cue) {X Δ : ℝ}
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ X)
    (hr : mindTrace z role () ≤ X) (hrow : ∀ j, |mindRelation z role j| ≤ Δ)
    (hu : 0 ≤ u) (hret : |u role - roleCueInput P cue role| ≤ P.a)
    (hq : q role ∈ ({0,1} : Set ℝ)) (hΔ : 0 ≤ Δ) :
    normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift) u q z) role ≤
        roleLeftTarget P X Δ := by
  have hX : 0 ≤ X := (hz.1 role).trans (hx role)
  have ha := P.a_pos.le
  have hinput : u role ≤ P.a := by simpa [roleCueInput, hne] using (abs_le.mp hret).2
  have hd := (drive_bounds ha (hu role) hq (mindValue z role)).2
  have hres := mul_le_mul_of_nonneg_left hr ha
  have hp := prediction_bound z (fun k ↦ by
    rw [abs_of_nonneg (hz.1 k)]; exact hx k) role hrow
  have hraw : corridorRaw (canonicalPresenceData (mind P).drift) u q z role ≤
      4*P.a+P.a*X+N*Δ*X := by
    change drive P.a (u role) (q role) (mindValue z role)+P.a*mindTrace z role ()+
      ∑ j, mindRelation z role j*mindActivity z j ≤ _
    linarith [(abs_le.mp hp).2]
  have hA : 0 ≤ 4*P.a+P.a*X+N*Δ*X := by positivity
  exact normalizedTarget_upper _ role P.activity.σ_pos P.activity.g_pos.le
    (fun _ ↦ le_max_right _ _) (max_le hraw hA)

/-- A blank's target retains both value terms, the pulse, return and trace
residue. Recurrent input is bounded by the current activity maximum Y. -/
theorem role_blank_target_upper (P : Parameters N) (z : MindState (Fin N) 2 Unit Unit)
    (u q : Fin N → ℝ) {X K Y : ℝ} (hK : 0 ≤ K)
    (hz : PhysicalMindState z) (hx : ∀ i, mindActivity z i ≤ Y)
    (hr : ∀ i, mindTrace z i () ≤ X) (hW : ∀ i j, |mindRelation z i j| ≤ K)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ P.a) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) (i : Fin N) :
    normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (mind P).drift) u q z) i ≤
        (N*K/P.activity.σ)*Y+P.a*(X+4)/P.activity.σ := by
  have hX : 0 ≤ X := (hz.2 i ()).trans (hr i)
  have hY : 0 ≤ Y := (hz.1 i).trans (hx i)
  have ha := P.a_pos.le
  have hd := (drive_bounds P.a_pos.le (hu i).1 (hq i) (mindValue z i)).2
  have hp := prediction_bound z (fun j ↦ by
    rw [abs_of_nonneg (hz.1 j)]; exact hx j) i (hW i)
  have hr' := mul_le_mul_of_nonneg_left (hr i) P.a_pos.le
  have hb : corridorRaw (canonicalPresenceData (mind P).drift) u q z i ≤
      N*K*Y+P.a*(X+4) := by
    change drive P.a (u i) (q i) (mindValue z i)+P.a*mindTrace z i ()+
      ∑ j, mindRelation z i j*mindActivity z j ≤ _
    linarith [(abs_le.mp hp).2, (hu i).2]
  have hn : 0 ≤ N*K*Y+P.a*(X+4) := by positivity
  have hh := normalizedTarget_upper _ i P.activity.σ_pos P.activity.g_pos.le
    (fun _ ↦ le_max_right _ _) (max_le hb hn)
  exact hh.trans_eq (by ring)


end
end MindFormal.PageFamily
