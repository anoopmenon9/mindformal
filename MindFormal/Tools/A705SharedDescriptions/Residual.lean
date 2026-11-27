import MindFormal.Tools.A705SharedDescriptions.Carvings

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.openClassical false

/-! MT1.1: the within-block squared residual of a declared finite target on
positive-mass atoms, its optimality and uniqueness, the exact positivity
criterion and the coarse residual of a finer block's indicator. Targets take
values in any real inner product space (a description vector in `ℝ^d` is the
Euclidean case). The weights are the atoms' masses under the actual history
law (`atom_weights_integral`). -/

namespace MindFormal.A705SharedDescriptions
noncomputable section
open Classical Finset

variable {X E : Type*} [Fintype X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mass of the block of `z`. -/
def blockMass (w : X → ℝ) (P : Setoid X) (z : X) : ℝ := ∑ y, if P z y then w y else 0

/-- The weighted sum of the target over the block of `z`. -/
def blockSum (w : X → ℝ) (P : Setoid X) (f : X → E) (z : X) : E :=
  ∑ y, if P z y then w y • f y else 0

/-- The block mean, the best block-constant approximation. -/
def blockMean (w : X → ℝ) (P : Setoid X) (f : X → E) (z : X) : E :=
  (blockMass w P z)⁻¹ • blockSum w P f z

/-- The weighted squared loss of an approximation `g` to the target `f`. -/
def loss (w : X → ℝ) (f g : X → E) : ℝ := ∑ z, w z * ‖f z - g z‖ ^ 2

/-- MT1.1's residual: the loss of the block mean. -/
def residual (w : X → ℝ) (P : Setoid X) (f : X → E) : ℝ := loss w f (blockMean w P f)

/-- A block-constant approximation, in the target's space. -/
def BlockConstant (P : Setoid X) (g : X → E) : Prop := ∀ ⦃z z' : X⦄, P z z' → g z = g z'

omit [Fintype X] in
theorem blockConstant_iff_mem (P : Setoid X) (g : X → ℝ) :
    BlockConstant P g ↔ g ∈ blockSpace P := Iff.rfl

variable {w : X → ℝ} {P : Setoid X}

omit [Fintype X] in
theorem block_filter_congr {z z' : X} (h : P z z') (y : X) : P z y ↔ P z' y :=
  ⟨fun h' ↦ P.trans (P.symm h) h', fun h' ↦ P.trans h h'⟩

theorem blockMass_congr {z z' : X} (h : P z z') : blockMass w P z = blockMass w P z' := by
  simp only [blockMass, block_filter_congr h]

theorem blockMass_pos (hw : ∀ z, 0 < w z) (z : X) : 0 < blockMass w P z := by
  unfold blockMass
  calc (0 : ℝ) < w z := hw z
    _ = if P z z then w z else 0 := by simp
    _ ≤ _ := single_le_sum (f := fun y ↦ if P z y then w y else 0)
          (fun y _ ↦ by split_ifs; exacts [(hw y).le, le_rfl]) (mem_univ z)

theorem blockMean_constant (f : X → E) : BlockConstant P (blockMean w P f) := by
  intro z z' h
  simp only [blockMean, blockSum, blockMass, block_filter_congr h]

/-- The tower identity: averaging against a block-constant function does not
see the difference between the target and its block mean. -/
theorem tower (hw : ∀ z, 0 < w z) (f h : X → E) (hh : BlockConstant P h) :
    ∑ z, w z * inner ℝ (blockMean w P f z) (h z) = ∑ z, w z * inner ℝ (f z) (h z) := by
  have hm := fun z ↦ (blockMass_pos (P := P) hw z).ne'
  calc ∑ z, w z * inner ℝ (blockMean w P f z) (h z)
      = ∑ z, ∑ y, if P z y then w z / blockMass w P y * (w y * inner ℝ (f y) (h y)) else 0 := by
        refine sum_congr rfl fun z _ ↦ ?_
        simp only [blockMean, blockSum, real_inner_smul_left, sum_inner, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        split_ifs with hzy
        · rw [real_inner_smul_left, hh hzy, blockMass_congr hzy]; ring
        · simp
    _ = ∑ y, w y * inner ℝ (f y) (h y) * ((∑ z, if P y z then w z else 0) / blockMass w P y) := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sum_div, mul_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        have : P z y ↔ P y z := ⟨P.symm, P.symm⟩
        simp only [this]
        split_ifs <;> ring
    _ = _ := by
        refine sum_congr rfl fun y _ ↦ ?_
        change _ * (blockMass w P y / blockMass w P y) = _
        rw [div_self (hm y), mul_one]

/-- The square expansion: any block-constant approximation loses the
residual plus the weighted distance to the block mean. -/
theorem loss_expansion (hw : ∀ z, 0 < w z) (f g : X → E) (hg : BlockConstant P g) :
    loss w f g = residual w P f + ∑ z, w z * ‖blockMean w P f z - g z‖ ^ 2 := by
  set m := blockMean w P f
  have hd : BlockConstant P (fun z ↦ m z - g z) := fun z z' h ↦ by
    simp only [blockMean_constant (w := w) f h, hg h, m]
  have ht : ∑ z, w z * inner ℝ (m z) (m z - g z) = ∑ z, w z * inner ℝ (f z) (m z - g z) :=
    tower hw f (fun z ↦ m z - g z) hd
  have hc : ∑ z, w z * inner ℝ (f z - m z) (m z - g z) = 0 := by
    simp only [inner_sub_left, mul_sub, sum_sub_distrib]
    rw [ht, sub_self]
  unfold residual loss
  rw [← add_zero (∑ z, w z * ‖f z - m z‖ ^ 2 + _), ← mul_zero 2, ← hc, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun z _ ↦ ?_
  have := norm_add_sq_real (f z - m z) (m z - g z)
  rw [sub_add_sub_cancel] at this
  rw [this]; ring

/-- MT1.1: the block mean is the unique optimum among block-constant
approximations (atoms have positive mass, so uniqueness is pointwise). -/
theorem residual_optimal (hw : ∀ z, 0 < w z) (f g : X → E) (hg : BlockConstant P g) :
    residual w P f ≤ loss w f g ∧ (loss w f g = residual w P f ↔ g = blockMean w P f) := by
  rw [loss_expansion hw f g hg]
  have hnn : ∀ z, 0 ≤ w z * ‖blockMean w P f z - g z‖ ^ 2 := fun z ↦
    mul_nonneg (hw z).le (sq_nonneg _)
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun z _ ↦ hnn z), ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h0 : ∑ z, w z * ‖blockMean w P f z - g z‖ ^ 2 = 0 := by linarith
    rw [sum_eq_zero_iff_of_nonneg fun z _ ↦ hnn z] at h0
    funext z
    have := h0 z (mem_univ z)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hw z).ne'
    · exact (sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp h |> norm_eq_zero.mp)).symm
  · subst h; simp

/-- MT1.1 in its displayed form: the within-block squared variation. -/
theorem residual_formula (hw : ∀ z, 0 < w z) (f : X → E) :
    residual w P f = ∑ c : Quotient P,
      ((∑ z with (Quotient.mk P z) = c, w z * ‖f z‖ ^ 2) -
        ‖∑ z with (Quotient.mk P z) = c, w z • f z‖ ^ 2 / blockMass w P c.out) := by
  have h0 := loss_expansion (P := P) hw f 0 (fun _ _ _ ↦ rfl)
  simp only [loss, Pi.zero_apply, sub_zero] at h0
  rw [show residual w P f = ∑ z, w z * ‖f z‖ ^ 2 - ∑ z, w z * ‖blockMean w P f z‖ ^ 2 by linarith,
    ← sum_fiberwise (s := univ) (g := Quotient.mk P) (f := fun z ↦ w z * ‖f z‖ ^ 2),
    ← sum_fiberwise (s := univ) (g := Quotient.mk P) (f := fun z ↦ w z * ‖blockMean w P f z‖ ^ 2),
    ← sum_sub_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  congr 1
  have hrep : ∀ z ∈ univ.filter (fun z ↦ (Quotient.mk P z) = c), P z c.out := fun z hz ↦ by
    have : Quotient.mk P z = Quotient.mk P c.out := by
      rw [(mem_filter.mp hz).2, Quotient.out_eq]
    exact Quotient.exact this
  have hsum : blockSum w P f c.out = ∑ z with (Quotient.mk P z) = c, w z • f z := by
    unfold blockSum
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; rw [← Quotient.out_eq c]; exact (Quotient.sound h).symm
    · intro h; rw [← h]; exact Quotient.mk_out (s := P) y
  have hmass : blockMass w P c.out = ∑ z with (Quotient.mk P z) = c, w z := by
    unfold blockMass
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext y
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; rw [← Quotient.out_eq c]; exact (Quotient.sound h).symm
    · intro h; rw [← h]; exact Quotient.mk_out (s := P) y
  have hpos := blockMass_pos (P := P) hw c.out
  calc ∑ z with (Quotient.mk P z) = c, w z * ‖blockMean w P f z‖ ^ 2
      = ∑ z with (Quotient.mk P z) = c, w z * ‖blockMean w P f c.out‖ ^ 2 :=
        sum_congr rfl fun z hz ↦ by rw [blockMean_constant f (hrep z hz)]
    _ = blockMass w P c.out * ‖blockMean w P f c.out‖ ^ 2 := by rw [← sum_mul, hmass]
    _ = _ := by
        rw [blockMean, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hsum]
        field_simp

/-- The residual is nonnegative and vanishes exactly on block-constant
targets: it is positive precisely for a target varying inside a block. -/
theorem residual_pos_iff (hw : ∀ z, 0 < w z) (f : X → E) :
    0 ≤ residual w P f ∧ (0 < residual w P f ↔ ∃ z z', P z z' ∧ f z ≠ f z') := by
  have hnn : ∀ z, 0 ≤ w z * ‖f z - blockMean w P f z‖ ^ 2 := fun z ↦
    mul_nonneg (hw z).le (sq_nonneg _)
  have h0 : 0 ≤ residual w P f := sum_nonneg fun z _ ↦ hnn z
  refine ⟨h0, ⟨fun hpos ↦ ?_, fun ⟨z, z', hzz, hne⟩ ↦ ?_⟩⟩
  · by_contra hn
    push Not at hn
    have hc : BlockConstant P f := fun z z' h ↦ hn z z' h
    have := (residual_optimal hw f f hc).1
    simp [loss] at this
    linarith
  · rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz := (sum_eq_zero_iff_of_nonneg fun z _ ↦ hnn z).mp h.symm
      have hf : ∀ y, f y = blockMean w P f y := fun y ↦ by
        have := hz y (mem_univ y)
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (hw y).ne'
        · exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h))
      exact hne (by rw [hf z, hf z', blockMean_constant f hzz])

/-- A block-constant target's block mean is itself. -/
theorem blockMean_of_constant (hw : ∀ z, 0 < w z) {f : X → E} (hf : BlockConstant P f) :
    blockMean w P f = f := by
  have := (residual_optimal hw f f hf).2
  have h0 : loss w f f = 0 := by simp [loss]
  have hr : residual w P f = 0 := by
    have := (residual_pos_iff (P := P) hw f).1
    rcases this.lt_or_eq with h | h
    · obtain ⟨z, z', hzz, hne⟩ := (residual_pos_iff hw f).2.mp h
      exact absurd (hf hzz) hne
    · exact h.symm
  exact ((residual_optimal hw f f hf).2.mp (by rw [h0, hr])).symm

/-- The coarse residual of an indicator of a set inside one block `K`:
`μ(F)(1 - μ(F)/μ(K))`. -/
theorem residual_indicator (hw : ∀ z, 0 < w z) (z₀ : X) (F : Finset X)
    (hF : ∀ y ∈ F, P z₀ y) :
    residual w P (fun y ↦ if y ∈ F then (1 : ℝ) else 0) =
      (∑ y ∈ F, w y) * (1 - (∑ y ∈ F, w y) / blockMass w P z₀) := by
  set f : X → ℝ := fun y ↦ if y ∈ F then 1 else 0
  have h0 := loss_expansion (P := P) hw f 0 (fun _ _ _ ↦ rfl)
  simp only [loss, Pi.zero_apply, sub_zero] at h0
  have hK := blockMass_pos (P := P) hw z₀
  have hmean : ∀ z, blockMean w P f z =
      if P z₀ z then (∑ y ∈ F, w y) / blockMass w P z₀ else 0 := by
    intro z
    have hs : blockSum w P f z = if P z₀ z then ∑ y ∈ F, w y else 0 := by
      split_ifs with hz
      · calc blockSum w P f z = ∑ y, if y ∈ F then w y else 0 := by
              unfold blockSum
              refine sum_congr rfl fun y _ ↦ ?_
              by_cases hy : y ∈ F
              · have : P z y := P.trans (P.symm hz) (hF y hy)
                simp [f, this, hy]
              · simp [f, hy]
          _ = ∑ y ∈ F, w y := by rw [← sum_filter]; congr 1; ext y; simp
      · unfold blockSum
        refine sum_eq_zero fun y _ ↦ ?_
        split_ifs with hzy
        · have : y ∉ F := fun hy ↦ hz (P.trans (hF y hy) (P.symm hzy))
          simp [f, this]
        · rfl
    simp only [blockMean, hs, smul_eq_mul]
    split_ifs with hz
    · rw [blockMass_congr (P.symm hz)]; ring
    · simp
  have hr : residual w P f = ∑ z, w z * ‖f z‖ ^ 2 - ∑ z, w z * ‖blockMean w P f z‖ ^ 2 := by
    linarith
  rw [hr]
  have h1 : ∑ z, w z * ‖f z‖ ^ 2 = ∑ y ∈ F, w y := by
    rw [← sum_subset (subset_univ F) (fun y _ hy ↦ by simp [f, hy])]
    refine sum_congr rfl fun y hy ↦ ?_
    simp [f, hy]
  have h2 : ∑ z, w z * ‖blockMean w P f z‖ ^ 2 =
      blockMass w P z₀ * ((∑ y ∈ F, w y) / blockMass w P z₀) ^ 2 := by
    simp only [hmean, Real.norm_eq_abs]
    rw [blockMass, sum_mul]
    refine sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> simp [sq_abs]
  rw [h1, h2]
  field_simp

/-- MT1.1, strict refinement: when `P` strictly refines `Q`, a fine block
inside a larger coarse block has the exact positive coarse residual
`μ(F)(1 - μ(F)/μ(K))`. -/
theorem strict_refinement_residual (hw : ∀ z, 0 < w z) {Q : Setoid X} (hPQ : P ≤ Q)
    (hstrict : ¬ Q ≤ P) :
    ∃ z₀ : X, blockIndicator P z₀ ∈ blockSpace P ∧
      residual w Q (blockIndicator P z₀) =
        blockMass w P z₀ * (1 - blockMass w P z₀ / blockMass w Q z₀) ∧
      blockMass w P z₀ < blockMass w Q z₀ ∧ 0 < residual w Q (blockIndicator P z₀) := by
  obtain ⟨z₀, z₁, hq, hp⟩ : ∃ z₀ z₁, Q z₀ z₁ ∧ ¬ P z₀ z₁ := by
    by_contra hn; push Not at hn
    exact hstrict (Setoid.le_def.mpr fun {x y} h ↦ hn x y h)
  set F : Finset X := univ.filter (P z₀ ·)
  have hFm : ∑ y ∈ F, w y = blockMass w P z₀ := by
    simp only [F, blockMass, sum_filter]
  have hind : blockIndicator P z₀ = fun y ↦ if y ∈ F then (1 : ℝ) else 0 := by
    funext y; simp [blockIndicator, F]
  have hres := residual_indicator (P := Q) hw z₀ F (fun y hy ↦
    Setoid.le_def.mp hPQ (mem_filter.mp hy).2)
  rw [hFm] at hres
  have hlt : blockMass w P z₀ < blockMass w Q z₀ := by
    unfold blockMass
    apply sum_lt_sum
    · intro y _
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (Setoid.le_def.mp hPQ h1) h2
      · exact (hw y).le
      · exact le_rfl
    · exact ⟨z₁, mem_univ _, by simp [hp, hq, hw z₁]⟩
  have hP := blockMass_pos (P := P) hw z₀
  have hQ := blockMass_pos (P := Q) hw z₀
  refine ⟨z₀, blockIndicator_mem P z₀, by rw [hind, hres], hlt, ?_⟩
  rw [hind, hres]
  apply mul_pos hP
  rw [sub_pos, div_lt_one hQ]
  exact hlt

/-- MT1.1 at fixed target, distribution and representation space: every
approximation in the space, however its coefficients were estimated from any
further observations `θ`, loses at least the residual; averaging over the
observations' law keeps that floor, which the block mean attains. -/
theorem observations_floor (hw : ∀ z, 0 < w z) (f : X → E) {Θ : Type*} [MeasurableSpace Θ]
    (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
    (est : Θ → X → E) (hest : ∀ θ, BlockConstant P (est θ))
    (hint : MeasureTheory.Integrable (fun θ ↦ loss w f (est θ)) ν) :
    (∀ θ, residual w P f ≤ loss w f (est θ)) ∧
      residual w P f ≤ ∫ θ, loss w f (est θ) ∂ν ∧
      loss w f (blockMean w P f) = residual w P f := by
  have hp : ∀ θ, residual w P f ≤ loss w f (est θ) := fun θ ↦
    (residual_optimal hw f (est θ) (hest θ)).1
  refine ⟨hp, ?_, rfl⟩
  calc residual w P f = ∫ _θ, residual w P f ∂ν := by simp
    _ ≤ _ := MeasureTheory.integral_mono (MeasureTheory.integrable_const _) hint hp

/-- The finite weights are the actual history law's atom masses: an expected
function of the declared label is the weighted atom sum. -/
theorem atom_weights_integral {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] [MeasurableSpace X] [MeasurableSingletonClass X]
    (lab : Ω → X) (hlab : Measurable lab) (F : X → ℝ) :
    ∫ ω, F (lab ω) ∂μ = ∑ z, μ.real (lab ⁻¹' {z}) * F z := by
  rw [← MeasureTheory.integral_map hlab.aemeasurable
    (MeasureTheory.AEStronglyMeasurable.of_discrete), MeasureTheory.integral_fintype]
  · refine sum_congr rfl fun z _ ↦ ?_
    rw [smul_eq_mul, MeasureTheory.measureReal_def, MeasureTheory.Measure.map_apply hlab
      (measurableSet_singleton z)]
    rfl
  · exact MeasureTheory.Integrable.of_finite

end
end MindFormal.A705SharedDescriptions
