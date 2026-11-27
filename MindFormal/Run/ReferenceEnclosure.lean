import MindFormal.Tools.TubeEnclosure
import MindFormal.Run.ReferenceConvolution
import MindFormal.Run.FrozenScoreBounds
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
02.20: the reference path of an admitted mind enclosed in a tube around an approximate path given
piece by piece, by Mathlib's bound between a true and an approximate trajectory; and the read
margins the clause theorems take, carried from the approximate path to the reference.
-/

namespace MindFormal
noncomputable section
open Set MeasureTheory Filter
open scoped NNReal Topology

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- 02.20: the physical tube of width r around a state c: the physical states (activities and
traces nonnegative) within r of c in the full-state norm. -/
def physicalTube (c : MindState (Fin N) n T Λ) (r : ℝ) : Set (MindState (Fin N) n T Λ) :=
  {z | ‖z - c‖ ≤ r} ∩ {z | PhysicalMindState z}

/-- 02.20: on an interval [a,b] ⊆ [0,H] where its input and focus are continuous, a verified
continuing reference of a mind with physical C1 coefficients has, at each t ∈ [a,b), right
derivative equal to its complete drift at its own input and focus. The floor never acts on it,
so its path is the start plus the integral of the drift, which is continuous along it. -/
theorem learningReference_hasDerivWithinAt {d : MindDriftData (Fin N) n T Λ}
    (hd : PhysicalCoefficientRegularity d) {H : ℝ≥0} (R : LearningReference d H) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ H) (ht : t ∈ Ico a b)
    (input : ContinuousOn R.input (Ico a b)) (focus : ContinuousOn R.mode (Ico a b)) :
    HasDerivWithinAt (R.path.IccExtend H.coe_nonneg)
      (assembledDrift d (R.input t) (R.mode t) (R.path.IccExtend H.coe_nonneg t)) (Ici t) t := by
  have hH := H.coe_nonneg
  set x := R.path.IccExtend hH
  set F := learningForcing d hH R.input R.mode R.path
  have hsub : Ico a b ⊆ Icc 0 (H : ℝ) := fun s hs ↦ ⟨ha.trans hs.1, hs.2.le.trans hb⟩
  -- the drift along the reference is continuous on [a,b)
  have hG : ContinuousOn (fun s ↦ extendedCompleteDrift d (R.input s, R.mode s, x s)) (Ico a b) :=
    (assembledDrift_localLipschitz (extendMindData d)
      (extendMindData_regular d hd)).continuous.comp_continuousOn
      (input.prodMk (focus.prodMk x.continuous.continuousOn))
  have hFG : EqOn F (fun s ↦ extendedCompleteDrift d (R.input s, R.mode s, x s)) (Ico a b) := by
    intro s hs
    exact (extendMindData_drift_eq d _ _ _ (R.input_nonnegative s (hsub hs))
      (R.mode_binary s (hsub hs)) (R.physical _).2).symm
  have hFc : ContinuousWithinAt F (Ioi t) t :=
    ((hG t ht).congr hFG (hFG ht)).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT_of_mem ht)
  -- the path is the start plus the integral of the drift on [0,H]
  have hint : IntervalIntegrable F volume 0 t := R.integrable.mono_set (by
    rw [uIcc_of_le (ha.trans ht.1), uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl (ht.2.le.trans hb))
  have hmeas : StronglyMeasurableAtFilter F (𝓝[>] t) := ⟨Ioo t b, Ioo_mem_nhdsGT ht.2,
    (R.integrable.1.mono_set (fun s hs ↦ ⟨(ha.trans ht.1).trans_lt hs.1,
      hs.2.le.trans hb⟩)).aestronglyMeasurable⟩
  have hd' : HasDerivWithinAt (fun s ↦ R.start.val + ∫ u in (0:ℝ)..s, F u) (F t) (Ici t) t :=
    (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hFc).const_add _
  have hpath : ∀ s ∈ Icc 0 (H : ℝ), x s = R.start.val + ∫ u in (0:ℝ)..s, F u := by
    intro s hs
    have he := congrArg (fun p : C(HorizonTime (H : ℝ), MindState (Fin N) n T Λ) ↦ p ⟨s, hs⟩)
      (learningReference_floor_inactive R)
    change R.path ⟨s, hs⟩ = R.start.val + (∫ u in (0:ℝ)..s, F u) + 0 at he
    rw [add_zero] at he
    change R.path.IccExtend hH s = _
    rw [ContinuousMap.coe_IccExtend, IccExtend_of_mem hH _ hs]
    exact he
  refine hd'.congr_of_eventuallyEq ?_ (hpath t (hsub ⟨ht.1, ht.2⟩))
  filter_upwards [Icc_mem_nhdsGE_of_mem ht] with s hs
  exact hpath s ⟨ha.trans hs.1, hs.2.trans hb⟩

/-- 02.20: THE ENCLOSURE THEOREM. Let d have physical C1 coefficients and R be a verified
continuing reference of it on [0,H]. Breakpoints with 0 ≤ τ k ≤ τ (k+1) ≤ H for k < m (any finite
number of pieces); on each piece [τ k, τ (k+1)) the reference's input and prescribed focus are
continuous (in particular, constant). On piece k an approximate path y k is continuous with right
derivative y' k, physical, of defect ‖y' k − drift(y k)‖ ≤ ε k against the complete drift at the
reference's input and focus, and the drift is K k-Lipschitz on the physical tube of width r k
around it. If the reference starts within δ 0 of y 0, each break's Grönwall bound plus the jump
between the pieces' paths is at most the next δ, and each piece's end bound is below its width,
then on each piece ‖R(t) − y k(t)‖ ≤ gronwallBound (δ k) (K k) (ε k) (t − τ k). -/
theorem learningReference_enclosure {d : MindDriftData (Fin N) n T Λ}
    (hd : PhysicalCoefficientRegularity d) {H : ℝ≥0} (R : LearningReference d H)
    {m : ℕ} {τ : ℕ → ℝ} {y y' : ℕ → ℝ → MindState (Fin N) n T Λ} {δ ε r : ℕ → ℝ}
    {K : ℕ → ℝ≥0}
    (pieces : ∀ k < m, 0 ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ H)
    (input : ∀ k < m, ContinuousOn R.input (Ico (τ k) (τ (k + 1))))
    (focus : ∀ k < m, ContinuousOn R.mode (Ico (τ k) (τ (k + 1))))
    (hy : ∀ k < m, ContinuousOn (y k) (Icc (τ k) (τ (k + 1))))
    (hy' : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), HasDerivWithinAt (y k) (y' k t) (Ici t) t)
    (physical : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)), PhysicalMindState (y k t))
    (defect : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)),
      ‖y' k t - assembledDrift d (R.input t) (R.mode t) (y k t)‖ ≤ ε k)
    (lip : ∀ k < m, ∀ t ∈ Ico (τ k) (τ (k + 1)),
      LipschitzOnWith (K k) (assembledDrift d (R.input t) (R.mode t)) (physicalTube (y k t) (r k)))
    (start : ‖R.path.IccExtend H.coe_nonneg (τ 0) - y 0 (τ 0)‖ ≤ δ 0)
    (carry : ∀ k, k + 1 < m → gronwallBound (δ k) (K k) (ε k) (τ (k + 1) - τ k) +
      ‖y k (τ (k + 1)) - y (k + 1) (τ (k + 1))‖ ≤ δ (k + 1))
    (room : ∀ k < m, gronwallBound (δ k) (K k) (ε k) (τ (k + 1) - τ k) < r k) :
    ∀ k < m, ∀ t ∈ Icc (τ k) (τ (k + 1)),
      ‖R.path.IccExtend H.coe_nonneg t - y k t‖ ≤ gronwallBound (δ k) (K k) (ε k) (t - τ k) :=
  tube_enclosure_pieces (v := fun t ↦ assembledDrift d (R.input t) (R.mode t))
    (P := {z | PhysicalMindState z}) (fun k hk ↦ (pieces k hk).2.1)
    (fun _ _ ↦ (R.path.IccExtend H.coe_nonneg).continuous.continuousOn)
    (fun k hk t ht ↦ learningReference_hasDerivWithinAt hd R (pieces k hk).1 (pieces k hk).2.2 ht
      (input k hk) (focus k hk))
    (fun _ _ t _ ↦ by
      change PhysicalMindState (R.path.IccExtend H.coe_nonneg t)
      rw [ContinuousMap.coe_IccExtend]
      exact R.physical _)
    hy hy' physical defect lip start carry room

/-- 02.20: from the tube to coordinate margins (an activity above or below a bar over a window;
the same for any coordinate). If over a window W the reference is within ρ(t) of a path y, a bar
that y's coordinate j clears by ρ(t) from above, or from below, is cleared by the reference. -/
theorem learningReference_coordinate_margins {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (y : ℝ → MindState (Fin N) n T Λ) (ρ : ℝ → ℝ) (W : Set ℝ)
    (j : CoordinateIndex (Fin N) n T Λ) (bar : ℝ)
    (tube : ∀ t ∈ W, ‖R.path.IccExtend H.coe_nonneg t - y t‖ ≤ ρ t) :
    ((∀ t ∈ W, bar + ρ t ≤ y t j) → ∀ t ∈ W, bar ≤ R.path.IccExtend H.coe_nonneg t j) ∧
    ((∀ t ∈ W, y t j ≤ bar - ρ t) → ∀ t ∈ W, R.path.IccExtend H.coe_nonneg t j ≤ bar) := by
  have hc (t : ℝ) (ht : t ∈ W) : |R.path.IccExtend H.coe_nonneg t j - y t j| ≤ ρ t :=
    (norm_le_pi_norm (R.path.IccExtend H.coe_nonneg t - y t) j).trans (tube t ht)
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · linarith [(abs_le.mp (hc t ht)).1, h t ht]
  · linarith [(abs_le.mp (hc t ht)).2, h t ht]

/-- 02.20: from the tube to target margins (a complete target above or below a level over a
window). Over W let the reference be within ρ(t) ≤ r of a physical path y, with the complete drift
at the reference's input and focus K-Lipschitz on the physical tube of width r around y(t). The
target is the activity plus the activity drift over ν, so it moves by at most (1+K/ν)ρ(t); a level
that y's target clears by that much, from above or from below, is cleared by the reference's. -/
theorem learningReference_target_margins {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (y : ℝ → MindState (Fin N) n T Λ) (ρ : ℝ → ℝ) (W : Set ℝ)
    (i : Fin N) (level r : ℝ) (K : ℝ≥0)
    (tube : ∀ t ∈ W, ‖R.path.IccExtend H.coe_nonneg t - y t‖ ≤ ρ t)
    (width : ∀ t ∈ W, ρ t ≤ r) (physical : ∀ t ∈ W, PhysicalMindState (y t))
    (lip : ∀ t ∈ W,
      LipschitzOnWith K (assembledDrift d (R.input t) (R.mode t)) (physicalTube (y t) r)) :
    ((∀ t ∈ W, level + (1 + K / d.activity.ν) * ρ t ≤ normalizedTarget d.activity.σ
        d.activity.g (assembledInputs d (R.input t) (R.mode t) (y t)) i) →
      ∀ t ∈ W, level ≤ R.target i t) ∧
    ((∀ t ∈ W, normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (R.input t) (R.mode t) (y t)) i ≤ level - (1 + K / d.activity.ν) * ρ t) →
      ∀ t ∈ W, R.target i t ≤ level) := by
  have hν := d.activity.ν_pos
  have hgap (t : ℝ) (ht : t ∈ W) :
      |R.target i t - normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (R.input t) (R.mode t) (y t)) i| ≤ (1 + K / d.activity.ν) * ρ t := by
    set x := R.path.IccExtend H.coe_nonneg t
    set f := assembledDrift d (R.input t) (R.mode t)
    have hx : x ∈ physicalTube (y t) r := ⟨(tube t ht).trans (width t ht), by
      change PhysicalMindState (R.path.IccExtend H.coe_nonneg t)
      rw [ContinuousMap.coe_IccExtend]
      exact R.physical _⟩
    have hy : y t ∈ physicalTube (y t) r :=
      ⟨by simpa using (norm_nonneg _).trans ((tube t ht).trans (width t ht)), physical t ht⟩
    have hT (s : MindState (Fin N) n T Λ) : normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (R.input t) (R.mode t) s) i =
        mindActivity s i + f s (.inr (.inl i)) / d.activity.ν := by
      change _ = mindActivity s i + d.activity.ν * (normalizedTarget d.activity.σ d.activity.g
        (assembledInputs d (R.input t) (R.mode t) s) i - mindActivity s i) / d.activity.ν
      field_simp
      ring
    have hact : |mindActivity x i - mindActivity (y t) i| ≤ ‖x - y t‖ :=
      norm_le_pi_norm (x - y t) (.inr (.inl i))
    have hdr : |f x (.inr (.inl i)) - f (y t) (.inr (.inl i))| ≤ K * ‖x - y t‖ := by
      have h := (lip t ht).dist_le_mul x hx (y t) hy
      rw [dist_eq_norm, dist_eq_norm] at h
      exact (norm_le_pi_norm (f x - f (y t)) (.inr (.inl i))).trans h
    have hρ := tube t ht
    change |normalizedTarget d.activity.σ d.activity.g
      (assembledInputs d (R.input t) (R.mode t) x) i - _| ≤ _
    rw [hT x, hT (y t)]
    have he : mindActivity x i + f x (.inr (.inl i)) / d.activity.ν -
        (mindActivity (y t) i + f (y t) (.inr (.inl i)) / d.activity.ν) =
        (mindActivity x i - mindActivity (y t) i) +
          (f x (.inr (.inl i)) - f (y t) (.inr (.inl i))) / d.activity.ν := by ring
    rw [he]
    calc _ ≤ |mindActivity x i - mindActivity (y t) i| +
          |f x (.inr (.inl i)) - f (y t) (.inr (.inl i))| / d.activity.ν := by
          rw [← abs_of_pos hν, ← abs_div, abs_of_pos hν]
          exact abs_add_le _ _
      _ ≤ ‖x - y t‖ + K * ‖x - y t‖ / d.activity.ν := by
          gcongr
      _ = (1 + K / d.activity.ν) * ‖x - y t‖ := by ring
      _ ≤ _ := by gcongr
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · linarith [(abs_le.mp (hgap t ht)).1, h t ht]
  · linarith [(abs_le.mp (hgap t ht)).2, h t ht]

/-- 02.20: from the tube to read margins (a winner's lead). Over W let the reference be within
ρ(t) of a physical path y, both within radius B, and let f be a locally Lipschitz native read with
L = 2·physicalScoreConstant f B. A read of content i that y holds at or above a bar by Lρ(t), or
strictly below it by Lρ(t), is held so by the reference; and a lead of i's read over j's that y
holds by 2Lρ(t) is held by the reference. -/
theorem learningReference_read_margins {d : MindDriftData (Fin N) n T Λ} {H : ℝ≥0}
    (R : LearningReference d H) (f : C(NativeReadState n T, ℝ)) (hf : LocallyLipschitz f)
    (B : ℝ) (y : ℝ → PhysicalState N n T Λ) (ρ : ℝ → ℝ) (W : Set ℝ) (i j : Fin N) (bar lead : ℝ)
    (tube : ∀ t ∈ W, ‖(R.realPath t).val - (y t).val‖ ≤ ρ t)
    (radius : ∀ t ∈ W, ‖(R.realPath t).val‖ ≤ B ∧ ‖(y t).val‖ ≤ B) :
    ((∀ t ∈ W, bar + 2 * physicalScoreConstant f hf B * ρ t ≤ f (physicalReadState i (y t))) →
      ∀ t ∈ W, bar ≤ f (physicalReadState i (R.realPath t))) ∧
    ((∀ t ∈ W, f (physicalReadState i (y t)) < bar - 2 * physicalScoreConstant f hf B * ρ t) →
      ∀ t ∈ W, f (physicalReadState i (R.realPath t)) < bar) ∧
    ((∀ t ∈ W, lead + 2 * (2 * physicalScoreConstant f hf B * ρ t) ≤
        f (physicalReadState i (y t)) - f (physicalReadState j (y t))) →
      ∀ t ∈ W, lead ≤ f (physicalReadState i (R.realPath t)) -
        f (physicalReadState j (R.realPath t))) := by
  have hc (k : Fin N) (t : ℝ) (ht : t ∈ W) :
      |f (physicalReadState k (R.realPath t)) - f (physicalReadState k (y t))| ≤
        2 * physicalScoreConstant f hf B * ρ t :=
    (physicalScore_fullState_bound f hf _ _ (radius t ht).1 (radius t ht).2 k).trans
      (mul_le_mul_of_nonneg_left (tube t ht) (by positivity))
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · linarith [(abs_le.mp (hc i t ht)).1, h t ht]
  · linarith [(abs_le.mp (hc i t ht)).2, h t ht]
  · linarith [(abs_le.mp (hc i t ht)).1, (abs_le.mp (hc j t ht)).2, h t ht]

end
end MindFormal
