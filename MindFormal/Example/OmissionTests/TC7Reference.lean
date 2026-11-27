import MindFormal.Example.OmissionTests.CompensatedRows
import MindFormal.Example.OmissionTests.SmoothResidue
import MindFormal.Run.LearningReference

set_option linter.style.header false
set_option linter.style.whitespace false

/-! TC7's complete constant-activity, moving-relation reference. The
residue is shared; the full pool and every relation column are retained. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal

variable {C : Type*} [Fintype C]

/-- Values prescribed to the one shared residue at the distinct trace levels. -/
def tc7ResidueLevels (σ g ε β : ℝ) (x e : C → ℝ) (i : C) : ℝ :=
  (x i+g)*σ/(ε*(1-∑ j, (x j+g)))-e i-
    ∑ j, equilibriumRow β x (e i) (x i) j*x j

/-- The compensated full row gives exactly the raw input printed in TC7. -/
theorem tc7_raw_input (σ g ε m β : ℝ) (x e : C → ℝ) (δ : C → C → ℝ)
    (hδ : ∀ i, ∑ j, δ i j*x j = 0) (t : ℝ) (i : C) :
    rawInput e (tc7ResidueLevels σ g ε β x e)
      (fun i ↦ compensatedRow m β x (e i) (x i) (δ i) t) x i =
        (x i+g)*σ/(ε*(1-∑ j, (x j+g))) := by
  unfold rawInput tc7ResidueLevels
  rw [compensatedRow_prediction m β x (e i) (x i) (δ i) (hδ i),
    equilibriumRow_prediction]
  ring

/-- Transform scaling cancels in the required pool shares. -/
theorem tc7_transformed_input (σ g ε m β : ℝ) (x e : C → ℝ) (δ : C → C → ℝ)
    (hσ : 0 < σ) (hg : 0 ≤ g) (hε : 0 < ε) (hx : ∀ i, 0 ≤ x i)
    (hmass : ∑ i, (x i+g) < 1) (hδ : ∀ i, ∑ j, δ i j*x j = 0)
    (t : ℝ) (i : C) :
    (scaledPositivePart ε hε).ψ (rawInput e (tc7ResidueLevels σ g ε β x e)
      (fun i ↦ compensatedRow m β x (e i) (x i) (δ i) t) x i) =
        (x i+g)*σ/(1-∑ j, (x j+g)) := by
  rw [tc7_raw_input σ g ε m β x e δ hδ]
  have hn : 0 ≤ (x i+g)*σ/(ε*(1-∑ j, (x j+g))) :=
    div_nonneg (mul_nonneg (add_nonneg (hx i) hg) hσ.le)
      (mul_pos hε (sub_pos.mpr hmass)).le
  simp only [scaledPositivePart, max_eq_left hn]
  field_simp

/-- The complete pool is σ/(1-Σ(x+g)), independent of transform scaling. -/
theorem tc7_pool (σ g : ℝ) (x : C → ℝ) (hmass : ∑ i, (x i+g) < 1) :
    pool σ (fun i ↦ (x i+g)*σ/(1-∑ j, (x j+g))) = σ/(1-∑ j, (x j+g)) := by
  unfold pool
  rw [← Finset.sum_div, ← Finset.sum_mul]
  have hd : 1-∑ j, (x j+g) ≠ 0 := (sub_pos.mpr hmass).ne'
  apply (eq_div_iff hd).2
  rw [add_mul, div_mul_cancel₀ _ hd]
  ring

/-- I itself supplies each constant activity; no activity is clamped. -/
theorem tc7_target (σ g : ℝ) (x : C → ℝ) (hσ : 0 < σ)
    (hx : ∀ i, 0 ≤ x i) (hmass : ∑ i, (x i+g) < 1) (i : C) :
    normalizedTarget σ g (fun i ↦ (x i+g)*σ/(1-∑ j, (x j+g))) i = x i := by
  rw [normalizedTarget, tc7_pool σ g x hmass]
  have he : (x i+g)*σ/(1-∑ j, (x j+g))/(σ/(1-∑ j, (x j+g))) = x i+g := by
    field_simp [(sub_pos.mpr hmass).ne']
  rw [he, add_sub_cancel_right, max_eq_left (hx i)]

variable {N n : ℕ} {T : Type*}

/-- TC7 as a full state, with all values zero only on this reference. -/
def tc7State (m β : ℝ) (x e : Fin N → ℝ) (δ : Fin N → Fin N → ℝ) (t : ℝ) :
    MindState (Fin N) n T Unit :=
  Sum.elim (fun ij ↦ compensatedRow m β x (e ij.1) (x ij.1) (δ ij.1) t ij.2)
    (Sum.elim x (Sum.elim (fun _ ↦ 0) (fun il ↦ x il.1)))

/-- All state projections are the source's displayed arrays. -/
theorem tc7State_fields (m β : ℝ) (x e : Fin N → ℝ) (δ : Fin N → Fin N → ℝ) (t : ℝ) :
    mindActivity (tc7State (n := n) (T := T) m β x e δ t) = x ∧
      mindRelation (tc7State (n := n) (T := T) m β x e δ t) =
        (fun i ↦ compensatedRow m β x (e i) (x i) (δ i) t) ∧
      mindValue (tc7State (n := n) (T := T) m β x e δ t) = 0 ∧
      mindTrace (tc7State (n := n) (T := T) m β x e δ t) = (fun i _ ↦ x i) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Positivity of the declared levels gives the existing physical state. -/
theorem tc7State_physical (m β : ℝ) (x e : Fin N → ℝ) (δ : Fin N → Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (t : ℝ) :
    PhysicalMindState (tc7State (n := n) (T := T) m β x e δ t) :=
  ⟨hx,fun i _ ↦ hx i⟩

/-- The complete derivative: I, III and D4 are zero; every relation row
continues evolving at its own rate. -/
def tc7Velocity (m β : ℝ) (x : Fin N → ℝ) (δ : Fin N → Fin N → ℝ) (t : ℝ) :
    MindState (Fin N) n T Unit :=
  Sum.elim (fun ij ↦ -m*β*x ij.1*δ ij.1 ij.2*Real.exp (-m*β*x ij.1*t)) (fun _ ↦ 0)

theorem tc7State_derivative (m β : ℝ) (x e : Fin N → ℝ) (δ : Fin N → Fin N → ℝ)
    (t : ℝ) : HasDerivAt (tc7State (n := n) (T := T) m β x e δ)
      (tc7Velocity m β x δ t) t := by
  apply hasDerivAt_pi.mpr
  intro j
  rcases j with ij | (i | (iba | il))
  · exact compensatedRow_derivative m β x (e ij.1) (x ij.1) (δ ij.1) t ij.2
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

/-- TC7 solves all four assembled equations for any chosen positive activity
and trace rates. The same state and relation solution works after those rates
are increased, as required by the order of choices in the source. -/
theorem tc7_assembled_drift (d : MindDriftData (Fin N) n T Unit)
    (m ε : ℝ) (hε : 0 < ε) (x e q : Fin N → ℝ) (δ : Fin N → Fin N → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hmass : ∑ i, (x i+d.activity.g) < 1)
    (hδ : ∀ i, ∑ j, δ i j*x j = 0)
    (hden : ∀ i, (1-d.β)*squareMass x+d.β*x i ≠ 0)
    (htransform : d.transform = scaledPositivePart ε hε)
    (hpresence : ∀ r, d.presence r = r ())
    (hresidue : ∀ i, d.residue (fun _ ↦ x i) =
      tc7ResidueLevels d.activity.σ d.activity.g ε d.β x e i)
    (hdrive : ∀ i, d.drive 0 (q i) 0 = e i)
    (hgain : ∀ z, d.gain z = m) (hreward : d.reward 0 = 0)
    (hresponse : d.response 0 = 0) (t : ℝ) :
    assembledDrift d 0 q (tc7State m d.β x e δ t) = tc7Velocity m d.β x δ t := by
  obtain ⟨hax,hW,hv,hr⟩ := tc7State_fields (n := n) (T := T) m d.β x e δ t
  have hi : assembledInputs d 0 q (tc7State m d.β x e δ t) =
      fun i ↦ (x i+d.activity.g)*d.activity.σ/(1-∑ j, (x j+d.activity.g)) := by
    funext i
    simp only [assembledInputs,hax,hW,hv,hr,Pi.zero_apply,hdrive,hresidue,htransform]
    exact tc7_transformed_input _ _ _ _ _ x e δ d.activity.σ_pos d.activity.g_pos.le
      hε hx hmass hδ t i
  have hres : ∀ a b, assembledResidual d 0 (tc7State m d.β x e δ t) a b = 0 := by
    intro a b
    simp only [assembledResidual,hreward,hv,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  have hres0 (a : T) : assembledResidual d 0 (tc7State m d.β x e δ t) a = 0 :=
    funext (hres a)
  ext j
  rcases j with ij | (i | (iba | il))
  · simp only [assembledDrift,Sum.elim_inl,hax,hW,hv,hr,Pi.zero_apply,hdrive,hpresence,hgain]
    exact compensatedRow_full_writer m d.β x (e ij.1) (x ij.1) (δ ij.1)
      (hδ ij.1) (hden ij.1) t ij.2
  · simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hi,hax]
    rw [tc7_target _ _ x d.activity.σ_pos hx hmass, sub_self, mul_zero]
    rfl
  · simp only [assembledDrift,Sum.elim_inr,Sum.elim_inl,hres0,hresponse,Pi.zero_apply,mul_zero]
    rfl
  · simp only [assembledDrift,Sum.elim_inr,hax,hr,sub_self,mul_zero]
    rfl

/-- TC7 is a verified complete learning reference, not just a list of
coordinate solutions. The existing reference interface carries all equations,
reflection, measurability and physicality obligations. -/
def tc7Reference [Fintype T] (d : MindDriftData (Fin N) n T Unit)
    (H : ℝ≥0) (m ε : ℝ) (hε : 0 < ε) (x e q : Fin N → ℝ)
    (δ : Fin N → Fin N → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hmass : ∑ i, (x i+d.activity.g) < 1)
    (hδ : ∀ i, ∑ j, δ i j*x j = 0)
    (hden : ∀ i, (1-d.β)*squareMass x+d.β*x i ≠ 0)
    (htransform : d.transform = scaledPositivePart ε hε)
    (hpresence : ∀ r, d.presence r = r ())
    (hresidue : ∀ i, d.residue (fun _ ↦ x i) =
      tc7ResidueLevels d.activity.σ d.activity.g ε d.β x e i)
    (hdrive : ∀ i, d.drive 0 (q i) 0 = e i)
    (hgain : ∀ z, d.gain z = m) (hreward : d.reward 0 = 0)
    (hresponse : d.response 0 = 0) (hq : ∀ i, q i ∈ ({0,1} : Set ℝ)) :
    LearningReference d H := by
  let X := tc7State (n := n) (T := T) m d.β x e δ
  let V := tc7Velocity (n := n) (T := T) m d.β x δ
  have hd (t : ℝ) : HasDerivAt X (V t) t := tc7State_derivative m d.β x e δ t
  have hc : Continuous X := continuous_iff_continuousAt.mpr (fun t ↦ (hd t).continuousAt)
  have hv : Continuous V := by
    apply continuous_pi
    intro j
    rcases j with ij | j <;> dsimp [V,tc7Velocity] <;> fun_prop
  let path : C(HorizonTime (H:ℝ), MindState (Fin N) n T Unit) :=
    ⟨fun t ↦ X t,hc.comp continuous_subtype_val⟩
  let start : PhysicalState N n T Unit := ⟨X 0,tc7State_physical m d.β x e δ hx 0⟩
  have hf (t : ℝ) (ht : t ∈ Icc 0 (H:ℝ)) :
      learningForcing d H.coe_nonneg (fun _ ↦ 0) (fun _ ↦ q) path t = V t := by
    unfold learningForcing
    rw [ContinuousMap.coe_IccExtend,IccExtend_of_mem _ _ ht]
    exact tc7_assembled_drift d m ε hε x e q δ hx hmass hδ hden htransform hpresence
      hresidue hdrive hgain hreward hresponse t
  have hi : IntervalIntegrable
      (learningForcing d H.coe_nonneg (fun _ ↦ 0) (fun _ ↦ q) path) volume 0 H := by
    apply (hv.intervalIntegrable 0 (H:ℝ)).congr
    intro t ht
    rw [uIoc_of_le H.coe_nonneg] at ht
    exact (hf t ⟨ht.1.le,ht.2⟩).symm
  have hfree : forcingInput H.coe_nonneg
      (learningForcing d H.coe_nonneg (fun _ ↦ 0) (fun _ ↦ q) path) hi start.val 0 = path := by
    ext t j
    have he : (∫ z in (0:ℝ)..t,
        learningForcing d H.coe_nonneg (fun _ ↦ 0) (fun _ ↦ q) path z) =
        ∫ z in (0:ℝ)..t, V z := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le t.property.1] at hz
      exact hf z ⟨hz.1,hz.2.trans t.property.2⟩
    have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z (_ : z ∈ uIcc (0:ℝ) t) ↦ hd z) (hv.intervalIntegrable 0 t)
    change (X 0+(∫ z in (0:ℝ)..t,
      learningForcing d H.coe_nonneg (fun _ ↦ 0) (fun _ ↦ q) path z)+0) j = X t j
    rw [he,ht]
    simp
  have hreflect : productReflection mindFloor path = path := by
    ext t j
    rcases j with ij | (i | (iba | il))
    · rfl
    · have hz : floorRegulator (pathCoordinate path (.inr (.inl i))) t = 0 := by
        apply le_antisymm
        · apply floorRegulator_le _ _ le_rfl
          intro s _
          exact neg_nonpos.mpr (hx i)
        · exact (floorReflection_nonnegative _ _).1
      change x i+floorRegulator (pathCoordinate path (.inr (.inl i))) t = x i
      rw [hz,add_zero]
    · rfl
    · rfl
  exact {
    start := start
    input := fun _ ↦ 0
    mode := fun _ ↦ q
    input_measurable := measurable_const
    mode_measurable := measurable_const
    input_nonnegative := fun _ _ ↦ le_rfl
    mode_binary := fun _ _ ↦ hq
    path := path
    physical := fun t ↦ tc7State_physical m d.β x e δ hx t
    integrable := hi
    equation := by rw [reflectedForcing,hfree,hreflect] }

end
end MindFormal.OmissionTests
