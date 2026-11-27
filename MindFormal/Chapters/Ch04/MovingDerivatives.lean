import MindFormal.Chapters.Ch07.CoupledRecall
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {N n : ℕ} {T Λ : Type*} [Finite T] [Fintype Λ]

/-- The native activity coordinate section with every other coordinate held
only for the partial derivative. This is not a trajectory or a state hold. -/
def examinationActivitySection (s : MindState (Fin N) n T Λ) (i : Fin N) (x : ℝ) :
    MindState (Fin N) n T Λ := Function.update s (.inr (.inl i)) x

/-- D4's full activity-to-presence-rate derivative. -/
def examinationPresenceSlope (d : MindDriftData (Fin N) n T Λ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) : ℝ :=
  ∑ l,d.rate l*d.presenceDerivative (mindTrace s i) l

omit [Finite T] [Fintype Λ] in
theorem examinationActivitySection_fields (s : MindState (Fin N) n T Λ) (i : Fin N) (x : ℝ) :
    mindRelation (examinationActivitySection s i x) = mindRelation s ∧
    mindValue (examinationActivitySection s i x) = mindValue s ∧
    mindTrace (examinationActivitySection s i x) = mindTrace s ∧
    mindActivity (examinationActivitySection s i x) = Function.update (mindActivity s) i x := by
  refine ⟨?_,?_,?_,?_⟩
  · ext j k
    simp [examinationActivitySection,mindRelation]
  · ext j b a
    simp [examinationActivitySection,mindValue]
  · ext j l
    simp [examinationActivitySection,mindTrace]
  · ext j
    by_cases h : j = i
    · subst j
      simp [examinationActivitySection,mindActivity]
    · simp [examinationActivitySection,mindActivity,h]

omit [Finite T] [Fintype Λ] in
theorem examinationActivitySection_at (s : MindState (Fin N) n T Λ) (i : Fin N) :
    examinationActivitySection s i (mindActivity s i) = s := by
  exact Function.update_eq_self _ _

omit [Finite T] in
theorem examinationActivitySection_presence_rate
    (d : MindDriftData (Fin N) n T Λ) (s : MindState (Fin N) n T Λ)
    (i j : Fin N) (x : ℝ) :
    assembledPresenceRate d (examinationActivitySection s i x) j =
      assembledPresenceRate d s j+
        if j = i then (x-mindActivity s i)*examinationPresenceSlope d s i else 0 := by
  obtain ⟨_,_,hr,hx⟩ := examinationActivitySection_fields s i x
  simp only [assembledPresenceRate,hr,hx]
  by_cases h : j = i
  · subst j
    simp only [Function.update_self,ite_true,examinationPresenceSlope]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · simp only [Function.update_of_ne h,ite_eq_right h,add_zero]

omit [Finite T] in
/-- III's signed residual is affine in this one native activity coordinate;
all horizons, value elements and the full D4 derivative are retained. -/
theorem examinationActivitySection_residual
    (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (x : ℝ) (a : T) (b : Fin n) :
    assembledResidual d u (examinationActivitySection s i x) a b =
      assembledResidual d u s a b+
        (x-mindActivity s i)*examinationPresenceSlope d s i*mindValue s i b a := by
  obtain ⟨_,hv,hr,_⟩ := examinationActivitySection_fields s i x
  have hsum : (∑ j, (if j = i then
      (x-mindActivity s i)*examinationPresenceSlope d s i else 0)*mindValue s j b a) =
      (x-mindActivity s i)*examinationPresenceSlope d s i*mindValue s i b a := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  simp only [assembledResidual,hv,hr,examinationActivitySection_presence_rate]
  have hsplit : (∑ j, (assembledPresenceRate d s j+
      (if j = i then (x-mindActivity s i)*examinationPresenceSlope d s i else 0)-
      d.presence (mindTrace s j)/d.τ a)*mindValue s j b a) =
      (∑ j,(assembledPresenceRate d s j-d.presence (mindTrace s j)/d.τ a)*mindValue s j b a)+
        ∑ j,(if j = i then (x-mindActivity s i)*examinationPresenceSlope d s i else 0)*
          mindValue s j b a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit,hsum]
  ring

/-- EW3's signed gain derivative, before differentiating the native writer.
P: d,u,s,i and dM name the full coefficient data, state, coordinate and
Frechet derivative. E: hM and h_surprise are exactly the smooth branch and
nonzero signed-surprise conditions; no gain hold is imposed. -/
theorem examination_gain_activity_derivative
    (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i : Fin N)
    (dM : (T → Fin n → ℝ) →L[ℝ] ℝ)
    (hM : HasFDerivAt d.gain dM (fun a b ↦ |assembledResidual d u s a b|))
    (h_surprise : ∀ a b, assembledResidual d u s a b ≠ 0) :
    HasDerivAt (fun x ↦ d.gain (fun a b ↦
      |assembledResidual d u (examinationActivitySection s i x) a b|))
      (dM (fun a b ↦ (SignType.sign (assembledResidual d u s a b) : ℝ)*
        examinationPresenceSlope d s i*mindValue s i b a)) (mindActivity s i) := by
  let : Fintype T := Fintype.ofFinite T
  have ha : HasDerivAt (fun x a b ↦
      |assembledResidual d u (examinationActivitySection s i x) a b|)
      (fun a b ↦ (SignType.sign (assembledResidual d u s a b) : ℝ)*
        examinationPresenceSlope d s i*mindValue s i b a) (mindActivity s i) := by
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    simp_rw [examinationActivitySection_residual]
    have hd := (((hasDerivAt_id (mindActivity s i)).sub_const (mindActivity s i)).mul_const
      (examinationPresenceSlope d s i*mindValue s i b a)).const_add
        (assembledResidual d u s a b)
    have hn : assembledResidual d u s a b+
      (mindActivity s i-mindActivity s i)*(examinationPresenceSlope d s i*mindValue s i b a) ≠ 0 :=
      by simpa using h_surprise a b
    have hh := (hasDerivAt_abs hn).comp (mindActivity s i) hd
    simp only [id_eq,sub_self,zero_mul,add_zero,one_mul] at hh
    convert hh using 1
    · funext x
      dsimp only [Function.comp_apply]
      rw [mul_assoc]
    · ring
  have hm : HasFDerivAt d.gain dM ((fun x a b ↦
      |assembledResidual d u (examinationActivitySection s i x) a b|) (mindActivity s i)) := by
    simpa only [examinationActivitySection_at] using hM
  exact hm.comp_hasDerivAt (mindActivity s i) ha


omit [Finite T] [Fintype Λ] in
theorem examinationActivitySection_bracket
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) (x : ℝ) :
    structuralBracket d u q (examinationActivitySection s i x) i j =
      structuralBracket d u q s i j+(x-mindActivity s i)*
        (d.β*(d.presence (mindTrace s j)-mindRelation s i j)-
          (1-d.β)*d.presence (mindTrace s j)*mindRelation s i i) := by
  obtain ⟨hw,hv,hr,hx⟩ := examinationActivitySection_fields s i x
  have hsum : (∑ l,mindRelation s i l*Function.update (mindActivity s) i x l) =
      (∑ l,mindRelation s i l*mindActivity s l)+mindRelation s i i*(x-mindActivity s i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have he : (∑ l ∈ Finset.univ.erase i,mindRelation s i l*Function.update (mindActivity s) i x l) =
        ∑ l ∈ Finset.univ.erase i,mindRelation s i l*mindActivity s l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [he,Function.update_self]
    ring
  simp only [structuralBracket,hw,hv,hr,hx,Function.update_self,hsum]
  ring

/-- EW3, the full native relation writer differentiated in activity.
The signed gain derivative is multiplied by the complete two-writer bracket;
no trajectory coefficient is held by this coordinate calculation. -/
theorem examination_writer_activity_derivative
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    (dM : (T → Fin n → ℝ) →L[ℝ] ℝ)
    (hM : HasFDerivAt d.gain dM (fun a b ↦ |assembledResidual d u s a b|))
    (h_surprise : ∀ a b, assembledResidual d u s a b ≠ 0) :
    HasDerivAt (fun x ↦ assembledDrift d u q (examinationActivitySection s i x) (.inl (i,j)))
      (currentGain d u s*(d.β*(d.presence (mindTrace s j)-mindRelation s i j)-
        (1-d.β)*d.presence (mindTrace s j)*mindRelation s i i)+
        structuralBracket d u q s i j*dM (fun a b ↦
          (SignType.sign (assembledResidual d u s a b) : ℝ)*
            examinationPresenceSlope d s i*mindValue s i b a)) (mindActivity s i) := by
  let : Fintype T := Fintype.ofFinite T
  have hg := examination_gain_activity_derivative d u s i dM hM h_surprise
  have hh : HasDerivAt (fun x ↦ structuralBracket d u q (examinationActivitySection s i x) i j)
      (d.β*(d.presence (mindTrace s j)-mindRelation s i j)-
        (1-d.β)*d.presence (mindTrace s j)*mindRelation s i i) (mindActivity s i) := by
    simp_rw [examinationActivitySection_bracket]
    convert (((hasDerivAt_id (mindActivity s i)).sub_const (mindActivity s i)).mul_const
      (d.β*(d.presence (mindTrace s j)-mindRelation s i j)-
        (1-d.β)*d.presence (mindTrace s j)*mindRelation s i i)).const_add
          (structuralBracket d u q s i j) using 1 <;> simp
  simp_rw [relation_drift_eq]
  convert hg.mul hh using 1
  · rfl
  · simp only [examinationActivitySection_at,currentGain]
    ring

omit [Finite T] [Fintype Λ] in
/-- Native relation coordinate section, for EW3's second partial only. -/
def examinationRelationSection (s : MindState (Fin N) n T Λ) (i j : Fin N) (w : ℝ) :
    MindState (Fin N) n T Λ := Function.update s (.inl (i,j)) w

omit [Finite T] [Fintype Λ] in
theorem examinationRelationSection_fields (s : MindState (Fin N) n T Λ) (i j : Fin N) (w : ℝ) :
    mindActivity (examinationRelationSection s i j w) = mindActivity s ∧
    mindValue (examinationRelationSection s i j w) = mindValue s ∧
    mindTrace (examinationRelationSection s i j w) = mindTrace s ∧
    mindRelation (examinationRelationSection s i j w) i = Function.update (mindRelation s i) j w := by
  refine ⟨?_,?_,?_,?_⟩
  · ext k
    simp [examinationRelationSection,mindActivity]
  · ext k b a
    simp [examinationRelationSection,mindValue]
  · ext k l
    simp [examinationRelationSection,mindTrace]
  · ext k
    by_cases h : k = j
    · subst k
      simp [examinationRelationSection,mindRelation]
    · simp [examinationRelationSection,mindRelation,h]

omit [Finite T] in
theorem examinationRelationSection_gain
    (d : MindDriftData (Fin N) n T Λ) (u : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) (w : ℝ) :
    currentGain d u (examinationRelationSection s i j w) = currentGain d u s := by
  obtain ⟨hx,hv,hr,_⟩ := examinationRelationSection_fields s i j w
  simp only [currentGain,assembledResidual,assembledPresenceRate,hx,hv,hr]

omit [Finite T] [Fintype Λ] in
theorem examinationRelationSection_bracket
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) (w : ℝ) :
    structuralBracket d u q (examinationRelationSection s i j w) i j =
      structuralBracket d u q s i j-(w-mindRelation s i j)*
        ((1-d.β)*d.presence (mindTrace s j)*mindActivity s j+d.β*mindActivity s i) := by
  obtain ⟨hx,hv,hr,hw⟩ := examinationRelationSection_fields s i j w
  have hsum : (∑ l,Function.update (mindRelation s i) j w l*mindActivity s l) =
      (∑ l,mindRelation s i l*mindActivity s l)+(w-mindRelation s i j)*mindActivity s j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have he : (∑ l ∈ Finset.univ.erase j,Function.update (mindRelation s i) j w l*mindActivity s l) =
        ∑ l ∈ Finset.univ.erase j,mindRelation s i l*mindActivity s l := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [he,Function.update_self]
    ring
  simp only [structuralBracket,hx,hv,hr,hw,Function.update_self,hsum]
  ring

omit [Finite T] in
/-- EW3's zero direct gain partial and full link-coordinate derivative;
both native writers remain, with all other state coordinates fixed only
for this partial derivative. -/
theorem examination_writer_link_derivative
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N) :
    HasDerivAt (fun w ↦ currentGain d u (examinationRelationSection s i j w)) 0 (mindRelation s i j) ∧
    HasDerivAt (fun w ↦ assembledDrift d u q (examinationRelationSection s i j w) (.inl (i,j)))
      (-currentGain d u s*((1-d.β)*d.presence (mindTrace s j)*mindActivity s j+
        d.β*mindActivity s i)) (mindRelation s i j) := by
  constructor
  · simp_rw [examinationRelationSection_gain]
    exact hasDerivAt_const _ _
  · simp_rw [relation_drift_eq,examinationRelationSection_gain,examinationRelationSection_bracket]
    have hd := ((hasDerivAt_const (mindRelation s i j) (structuralBracket d u q s i j)).sub
      (((hasDerivAt_id (mindRelation s i j)).sub_const (mindRelation s i j)).mul_const
        ((1-d.β)*d.presence (mindTrace s j)*mindActivity s j+d.β*mindActivity s i))).const_mul
          (currentGain d u s)
    convert hd using 1
    all_goals first | rfl | ring

/-- EW3 in full. P: d,u,q,s,i,j and the complete Frechet gain derivative.
E: hM and h_surprise are precisely its smooth nonzero-surprise branch.
All four printed derivatives are derived together, including the signed
surprise term and both native writers, without a trajectory hold. -/
theorem movingExamination_complete_derivatives
    (d : MindDriftData (Fin N) n T Λ) (u q : Fin N → ℝ)
    (s : MindState (Fin N) n T Λ) (i j : Fin N)
    (dM : (T → Fin n → ℝ) →L[ℝ] ℝ)
    (hM : HasFDerivAt d.gain dM (fun a b ↦ |assembledResidual d u s a b|))
    (h_surprise : ∀ a b, assembledResidual d u s a b ≠ 0) :
    (HasDerivAt (fun x ↦ d.gain (fun a b ↦
      |assembledResidual d u (examinationActivitySection s i x) a b|))
      (dM (fun a b ↦ (SignType.sign (assembledResidual d u s a b) : ℝ)*
        examinationPresenceSlope d s i*mindValue s i b a)) (mindActivity s i)) ∧
    (HasDerivAt (fun x ↦ assembledDrift d u q (examinationActivitySection s i x) (.inl (i,j)))
      (currentGain d u s*(d.β*(d.presence (mindTrace s j)-mindRelation s i j)-
        (1-d.β)*d.presence (mindTrace s j)*mindRelation s i i)+
        structuralBracket d u q s i j*dM (fun a b ↦
          (SignType.sign (assembledResidual d u s a b) : ℝ)*
            examinationPresenceSlope d s i*mindValue s i b a)) (mindActivity s i)) ∧
    (HasDerivAt (fun w ↦ currentGain d u (examinationRelationSection s i j w)) 0 (mindRelation s i j) ∧
    HasDerivAt (fun w ↦ assembledDrift d u q (examinationRelationSection s i j w) (.inl (i,j)))
      (-currentGain d u s*((1-d.β)*d.presence (mindTrace s j)*mindActivity s j+
        d.β*mindActivity s i)) (mindRelation s i j)) := by
  exact ⟨examination_gain_activity_derivative d u s i dM hM h_surprise,
    examination_writer_activity_derivative d u q s i j dM hM h_surprise,
    examination_writer_link_derivative d u q s i j⟩

end
end MindFormal
