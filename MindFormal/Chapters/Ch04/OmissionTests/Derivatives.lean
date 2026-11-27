import MindFormal.Example.OmissionTests.TC7Reference
import MindFormal.Chapters.Ch04.MovingDerivatives

set_option linter.style.header false
set_option linter.style.whitespace false

/-! TC7's partial derivatives, with every other state coordinate held only
for differentiation. They are not a trajectory with a frozen writer. -/
namespace MindFormal.OmissionTests
noncomputable section
open Set Filter
open scoped BigOperators Topology

variable {C : Type*} [Fintype C]

/-- The complete positive pool along an affine raw-input section. -/
theorem scaled_target_derivative (σ g ε t0 : ℝ) (I v : C → ℝ) (i : C)
    (hε : 0 < ε) (hI : ∀ j, 0 < I j)
    (hpool : pool σ (fun j ↦ ε*I j) ≠ 0)
    (hbranch : g < ε*I i / pool σ (fun j ↦ ε*I j)) :
    HasDerivAt (fun t ↦ normalizedTarget σ g
      (fun j ↦ (scaledPositivePart ε hε).ψ (I j+(t-t0)*v j)) i)
      (ε*(v i*pool σ (fun j ↦ ε*I j)-ε*I i*(∑ j, v j))/
        (pool σ (fun j ↦ ε*I j))^2) t0 := by
  have hraw (j : C) : HasDerivAt (fun t ↦ I j+(t-t0)*v j) (v j) t0 := by
    convert (((hasDerivAt_id t0).sub_const t0).mul_const (v j)).const_add (I j) using 1 <;> simp
  have hpos (j : C) : ∀ᶠ t in 𝓝 t0, 0 < I j+(t-t0)*v j :=
    (hraw j).continuousAt.eventually (lt_mem_nhds (by simpa using hI j))
  have ha (j : C) : HasDerivAt
      (fun t ↦ (scaledPositivePart ε hε).ψ (I j+(t-t0)*v j)) (ε*v j) t0 := by
    apply ((hraw j).const_mul ε).congr_of_eventuallyEq
    filter_upwards [hpos j] with t ht
    exact congrArg (ε*·) (max_eq_left ht.le)
  have hp : HasDerivAt (fun t ↦ pool σ
      (fun j ↦ (scaledPositivePart ε hε).ψ (I j+(t-t0)*v j))) (ε*∑ j, v j) t0 := by
    simpa only [pool,Finset.mul_sum,Finset.sum_apply] using
      (HasDerivAt.sum (u := Finset.univ) fun j _ ↦ ha j).const_add σ
  have hi0 : (fun j ↦ (scaledPositivePart ε hε).ψ (I j+(t0-t0)*v j)) =
      (fun j ↦ ε*I j) := by
    funext j
    simp only [sub_self,zero_mul,add_zero,scaledPositivePart,max_eq_left (hI j).le]
  have hratio := (ha i).div hp (by rw [hi0]; exact hpool)
  have hsub := hratio.sub_const g
  have hpositive : ∀ᶠ t in 𝓝 t0, 0 <
      (scaledPositivePart ε hε).ψ (I i+(t-t0)*v i)/
        pool σ (fun j ↦ (scaledPositivePart ε hε).ψ (I j+(t-t0)*v j))-g :=
    hsub.continuousAt.eventually (lt_mem_nhds (by
      simpa only [Pi.div_apply,sub_self,zero_mul,add_zero,scaledPositivePart,
        max_eq_left (hI _).le] using sub_pos.mpr hbranch))
  have hh : HasDerivAt (fun t ↦ normalizedTarget σ g
      (fun j ↦ (scaledPositivePart ε hε).ψ (I j+(t-t0)*v j)) i) _ t0 :=
    hsub.congr_of_eventuallyEq (Filter.Eventually.mono hpositive
      (fun _ ht ↦ max_eq_left ht.le))
  have hmax (j : C) : max (I j) 0 = I j := max_eq_left (hI j).le
  convert hh using 1
  simp only [sub_self,zero_mul,add_zero,scaledPositivePart,hmax]
  ring

variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

omit [Fintype T] [Fintype Λ] in
/-- The raw-input activity section includes the entire outgoing column. -/
theorem tc7_activity_raw_section (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (w : Fin N) (z : ℝ) (i : Fin N) :
    rawInput (fun k ↦ d.drive (u k) (q k)
        (mindValue (examinationActivitySection s w z) k))
      (fun k ↦ d.residue (mindTrace (examinationActivitySection s w z) k))
      (mindRelation (examinationActivitySection s w z))
      (mindActivity (examinationActivitySection s w z)) i =
    rawInput (fun k ↦ d.drive (u k) (q k) (mindValue s k))
      (fun k ↦ d.residue (mindTrace s k)) (mindRelation s) (mindActivity s) i+
        (z-mindActivity s w)*mindRelation s i w := by
  obtain ⟨hW,hv,hr,hx⟩ := examinationActivitySection_fields s w z
  simp only [hW,hv,hr,hx,rawInput]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
  have he : (∑ j ∈ Finset.univ.erase w,
      mindRelation s i j*Function.update (mindActivity s) w z j) =
      ∑ j ∈ Finset.univ.erase w,mindRelation s i j*mindActivity s j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he,Function.update_self]
  ring

omit [Fintype T] in
/-- With TC7's constant gain, the full writer's activity derivative exists
also when the reference's value surprise is exactly zero. -/
theorem tc7_writer_activity_derivative (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (w c : Fin N)
    (m : ℝ) (hgain : ∀ z, d.gain z = m) :
    HasDerivAt (fun x ↦ assembledDrift d u q
      (examinationActivitySection s w x) (.inl (w,c)))
      (m*(d.β*(d.presence (mindTrace s c)-mindRelation s w c)-
        (1-d.β)*d.presence (mindTrace s c)*mindRelation s w w)) (mindActivity s w) := by
  simp_rw [relation_drift_eq,currentGain,hgain,examinationActivitySection_bracket]
  convert ((((hasDerivAt_id (mindActivity s w)).sub_const (mindActivity s w)).mul_const
    (d.β*(d.presence (mindTrace s c)-mindRelation s w c)-
      (1-d.β)*d.presence (mindTrace s c)*mindRelation s w w)).const_add
        (structuralBracket d u q s w c)).const_mul m using 1
  · rfl
  · simp

omit [Fintype T] in
/-- The actual I derivative in its activity coordinate. No derivative of
any outgoing column or common-pool term is dropped. -/
theorem tc7_activity_self_derivative (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (w : Fin N)
    (ε : ℝ) (hε : 0 < ε) (htransform : d.transform = scaledPositivePart ε hε)
    (I : Fin N → ℝ)
    (hraw : ∀ i, rawInput (fun k ↦ d.drive (u k) (q k) (mindValue s k))
      (fun k ↦ d.residue (mindTrace s k)) (mindRelation s) (mindActivity s) i = I i)
    (hI : ∀ i, 0 < I i) (hpool : pool d.activity.σ (fun j ↦ ε*I j) ≠ 0)
    (hbranch : d.activity.g < ε*I w / pool d.activity.σ (fun j ↦ ε*I j)) :
    HasDerivAt (fun x ↦ assembledDrift d u q
      (examinationActivitySection s w x) (.inr (.inl w)))
      (d.activity.ν*(ε*(mindRelation s w w*pool d.activity.σ (fun j ↦ ε*I j)-
        ε*I w*(∑ j,mindRelation s j w))/(pool d.activity.σ (fun j ↦ ε*I j))^2-1))
      (mindActivity s w) := by
  have ht := scaled_target_derivative d.activity.σ d.activity.g ε (mindActivity s w)
    I (fun i ↦ mindRelation s i w) w hε hI hpool hbranch
  have he : (fun x ↦ assembledDrift d u q
      (examinationActivitySection s w x) (.inr (.inl w))) =
      fun x ↦ d.activity.ν*(normalizedTarget d.activity.σ d.activity.g
        (fun i ↦ (scaledPositivePart ε hε).ψ
          (I i+(x-mindActivity s w)*mindRelation s i w)) w-x) := by
    funext x
    change d.activity.ν*(normalizedTarget _ _ _ w-
      mindActivity (examinationActivitySection s w x) w) = _
    rw [(examinationActivitySection_fields s w x).2.2.2,Function.update_self]
    congr 2
    congr 1
    funext i
    simp only [assembledInputs,htransform,tc7_activity_raw_section,hraw]
  rw [he]
  exact (ht.sub (hasDerivAt_id _)).const_mul _

omit [Fintype T] [Fintype Λ] in
/-- A cue-link section changes only its receiver's raw input; the
normalization derivative below nevertheless includes that change in the pool. -/
theorem tc7_relation_raw_section (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (w c : Fin N)
    (z : ℝ) (i : Fin N) :
    rawInput (fun k ↦ d.drive (u k) (q k)
        (mindValue (examinationRelationSection s w c z) k))
      (fun k ↦ d.residue (mindTrace (examinationRelationSection s w c z) k))
      (mindRelation (examinationRelationSection s w c z))
      (mindActivity (examinationRelationSection s w c z)) i =
    rawInput (fun k ↦ d.drive (u k) (q k) (mindValue s k))
      (fun k ↦ d.residue (mindTrace s k)) (mindRelation s) (mindActivity s) i+
        (z-mindRelation s w c)*(if i = w then mindActivity s c else 0) := by
  classical
  obtain ⟨hx,hv,hr,hw⟩ := examinationRelationSection_fields s w c z
  simp only [hx,hv,hr,rawInput]
  by_cases hi : i = w
  · subst i
    simp only [ite_true,hw]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have he : (∑ j ∈ Finset.univ.erase c,
        Function.update (mindRelation s w) c z j*mindActivity s j) =
        ∑ j ∈ Finset.univ.erase c,mindRelation s w j*mindActivity s j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [he,Function.update_self]
    ring
  · have he : mindRelation (examinationRelationSection s w c z) i = mindRelation s i := by
      funext j
      simp [mindRelation,examinationRelationSection,hi]
    rw [he,ite_eq_right hi,mul_zero,add_zero]

omit [Fintype T] in
/-- The exact positive cue-to-activity derivative, including the
receiver's contribution to the common denominator. -/
theorem tc7_activity_link_derivative (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (w c : Fin N)
    (ε : ℝ) (hε : 0 < ε) (htransform : d.transform = scaledPositivePart ε hε)
    (I : Fin N → ℝ)
    (hraw : ∀ i, rawInput (fun k ↦ d.drive (u k) (q k) (mindValue s k))
      (fun k ↦ d.residue (mindTrace s k)) (mindRelation s) (mindActivity s) i = I i)
    (hI : ∀ i, 0 < I i) (hpool : pool d.activity.σ (fun j ↦ ε*I j) ≠ 0)
    (hbranch : d.activity.g < ε*I w / pool d.activity.σ (fun j ↦ ε*I j)) :
    HasDerivAt (fun z ↦ assembledDrift d u q
      (examinationRelationSection s w c z) (.inr (.inl w)))
      (d.activity.ν*(ε*mindActivity s c*(pool d.activity.σ (fun j ↦ ε*I j)-ε*I w)/
        (pool d.activity.σ (fun j ↦ ε*I j))^2)) (mindRelation s w c) := by
  classical
  have ht := scaled_target_derivative d.activity.σ d.activity.g ε (mindRelation s w c)
    I (fun i ↦ if i = w then mindActivity s c else 0) w hε hI hpool hbranch
  have he : (fun z ↦ assembledDrift d u q
      (examinationRelationSection s w c z) (.inr (.inl w))) =
      fun z ↦ d.activity.ν*(normalizedTarget d.activity.σ d.activity.g
        (fun i ↦ (scaledPositivePart ε hε).ψ (I i+(z-mindRelation s w c)*
          (if i = w then mindActivity s c else 0))) w-mindActivity s w) := by
    funext z
    change d.activity.ν*(normalizedTarget _ _ _ w-
      mindActivity (examinationRelationSection s w c z) w) = _
    rw [(examinationRelationSection_fields s w c z).1]
    congr 2
    congr 1
    funext i
    simp only [assembledInputs,htransform,tc7_relation_raw_section,hraw]
  rw [he]
  convert (ht.sub_const (mindActivity s w)).const_mul d.activity.ν using 1
  simp only [ite_true,Finset.sum_ite_eq',Finset.mem_univ]
  ring

/-- The source's small-transform argument is uniform in the later choice
of positive activity rate. It excludes every admissible choice of TC1 bounds,
not only one chosen comparison matrix. A and B are the computed pool
sensitivities, C and D the complete writer's cross derivative and loss. -/
theorem tc7_small_transform_obstruction (A B C D : ℝ) (hB : 0 ≤ B) (hD : 0 < D) :
    ∃ ε0 > 0, ∀ ε ∈ Ioc (0:ℝ) ε0, ∀ ν > 0,
      ∀ μ1 μ2 γ1 γ2 : ℝ,
        0 < γ1 → 0 < γ2 →
        -μ1 ≤ ν*(ε*A-1) → γ1 ≤ ν*ε*B →
        γ2 ≤ C → -μ2 ≤ -D → ¬ μ1*μ2 < γ1*γ2 := by
  let K := |A| *D+B*|C|+D
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨D/(2*K),div_pos hD (by positivity),?_⟩
  intro ε hε ν hν μ1 μ2 γ1 γ2 hγ1 hγ2 hμ1 hγb hγc hμ2
  have hεK : ε*K ≤ D/2 := by
    have := (le_div_iff₀ (show 0 < 2*K by positivity)).mp hε.2
    nlinarith
  have hA : ε*A*D ≤ ε*(|A| *D) := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self A) hD.le) hε.1.le
  have hC : ε*B*C ≤ ε*(B*|C|) := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self C) hB) hε.1.le
  have hpositive : 0 ≤ 1-ε*A := by
    have hterm : 0 ≤ ε*(B*|C|+D) :=
      mul_nonneg hε.1.le (add_nonneg (mul_nonneg hB (abs_nonneg C)) hD.le)
    dsimp [K] at hεK
    nlinarith
  have hprod : (ν*ε*B)*C ≤ (ν*(1-ε*A))*D := by
    have hbase : ε*B*C ≤ (1-ε*A)*D := by
      dsimp [K] at hεK
      nlinarith [mul_pos hε.1 hD]
    nlinarith [mul_le_mul_of_nonneg_left hbase hν.le]
  apply no_supercritical_lower_comparison (mul_nonneg hν.le hpositive) hD.le
    hγ1 hγ2 (by linarith) (by linarith) hγb hγc hprod

end
end MindFormal.OmissionTests
