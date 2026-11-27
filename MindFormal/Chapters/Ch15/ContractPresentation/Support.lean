import MindFormal.Chapters.Ch15.Directions
import MindFormal.Example.ContractPresentation.Outcomes
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.ContractSupport
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- Exact subtraction with the entire pool; no particular link is substituted
for either numerator or the load. -/
theorem contrast_change {P P' A A' D D' : ℝ} (hP : 0 < P) (hP' : 0 < P') :
    (A'/P'-D'/P')-(A/P-D/P) =
      (P*((A'-A)-(D'-D))-(A-D)*(P'-P))/(P*P') ∧
    ((A/P-D/P) < (A'/P'-D'/P') ↔
      0 < P*((A'-A)-(D'-D))-(A-D)*(P'-P)) := by
  have he : (A'/P'-D'/P')-(A/P-D/P) =
      (P*((A'-A)-(D'-D))-(A-D)*(P'-P))/(P*P') := by
    field_simp
    ring
  refine ⟨he,?_⟩
  rw [← sub_pos,he]
  rw [lt_div_iff₀ (mul_pos hP hP'),zero_mul]

/-- An exactly matched support-family comparison. A numerical activity alone
cannot fix either its signed column contribution or its marginal pool price. -/
theorem activity_not_column (z : ℝ) (hz : 0 < z) :
    ∃ wplus wminus load₁ load₂ : ℝ,
      wminus*z < 0 ∧ 0 < wplus*z ∧ 0 < load₁*z ∧ load₁*z < load₂*z := by
  refine ⟨1,-1,1,2,?_,?_,?_,?_⟩ <;> nlinarith

/-- The positive branch test (1.2) uses both the signed learned coefficient and
the full marginal load, including below-awareness carriers. -/
theorem associate_entry {J₀ P₀ w load α g z : ℝ}
    (hmiss : J₀ < (g+α)*P₀) (hz : 0 ≤ z) :
    (g+α)*(P₀+load*z) ≤ J₀+w*z ↔
      (g+α)*load < w ∧ ((g+α)*P₀-J₀)/(w-(g+α)*load) ≤ z := by
  constructor
  · intro he
    have hd : 0 < w-(g+α)*load := by
      by_contra hn
      have hn' : w-(g+α)*load ≤ 0 := le_of_not_gt hn
      have hh := mul_nonpos_of_nonpos_of_nonneg hn' hz
      nlinarith
    refine ⟨by linarith,(div_le_iff₀ hd).mpr ?_⟩
    nlinarith
  · rintro ⟨hw,hz'⟩
    have hh := (div_le_iff₀ (sub_pos.mpr hw)).mp hz'
    nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- 17.15(1.1) and its exact signed support/full-pool consequence on the
original continuously learning experiment. Values, gain, attention and acts
are unrestricted; the only comparison hold is the named positive branch. -/
theorem learned_associates (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (a d : Fin N)
    (branches : ∀ u ∈ ({t,s}:Set ℝ), ∀ i ∈ ({a,d}:Set (Fin N)),
      E.mind.activity.g ≤ (E.supportHistory ω).J u i/E.supportPool ω u) :
    let R := E.supportHistory ω
    (∀ i j, R.W s i j-R.W t i j =
      (∫ u in t..s, currentGain R.data (R.input u) (R.state u)*
        ((1-R.data.β)*R.p u j*(R.e u i-∑ l, R.W u i l*R.x u l)+
          R.data.β*R.x u i*(R.p u j-R.W u i j)))+
      (R.driver s.toNNReal (.inl (i,j))-R.driver t.toNNReal (.inl (i,j)))) ∧
    ((R.e s a+R.residue s a+∑ j, R.W s a j*R.x s j)-
      (R.e s d+R.residue s d+∑ j, R.W s d j*R.x s j) =
      (R.e s a-R.e s d)+(R.residue s a-R.residue s d)+
        ∑ j, (R.W s a j-R.W s d j)*R.x s j) ∧
    (E.supportPool ω s-E.supportPool ω t = ∑ j, (R.J s j-R.J t j)) ∧
    ((R.target a s-R.target d s)-(R.target a t-R.target d t) =
      (E.supportPool ω t*((R.J s a-R.J t a)-(R.J s d-R.J t d))-
        (R.J t a-R.J t d)*(E.supportPool ω s-E.supportPool ω t))/
          (E.supportPool ω t*E.supportPool ω s)) ∧
    ((R.target a t-R.target d t < R.target a s-R.target d s) ↔
      0 < E.supportPool ω t*((R.J s a-R.J t a)-(R.J s d-R.J t d))-
        (R.J t a-R.J t d)*(E.supportPool ω s-E.supportPool ω t)) ∧
    (∀ z : ℝ, 0 < z → ∃ wplus wminus load₁ load₂ : ℝ,
      wminus*z < 0 ∧ 0 < wplus*z ∧ 0 < load₁*z ∧ load₁*z < load₂*z) ∧
    (∀ J₀ P₀ w load α g z : ℝ, J₀ < (g+α)*P₀ → 0 ≤ z →
      ((g+α)*(P₀+load*z) ≤ J₀+w*z ↔
        (g+α)*load < w ∧ ((g+α)*P₀-J₀)/(w-(g+α)*load) ≤ z)) := by
  let R := E.supportHistory ω
  have target (u : ℝ) (hu : u ∈ ({t,s}:Set ℝ)) (i : Fin N) (hi : i ∈ ({a,d}:Set (Fin N))) :
      R.target i u = R.J u i/E.supportPool ω u-E.mind.activity.g := by
    change max (_-_) 0 = _
    exact max_eq_left (sub_nonneg.mpr (branches u hu i hi))
  have he := contrast_change (A := R.J t a) (D := R.J t d) (A' := R.J s a) (D' := R.J s d)
    (E.support_pool_pos ω t) (E.support_pool_pos ω s)
  refine ⟨?_,?_,?_,?_,?_,activity_not_column,fun _ _ _ _ _ _ _ ↦ associate_entry⟩
  · intro i j
    have hh := physicalGlobal_increment R (.inl (i,j)) rfl ht hts
    simpa only [relation_drift_eq,structuralBracket,PhysicalGlobalData.W,
      PhysicalGlobalData.x,PhysicalGlobalData.p,PhysicalGlobalData.e,
      PhysicalGlobalData.r,PhysicalGlobalData.v,mindRelation] using hh
  · simp only [sub_mul,Finset.sum_sub_distrib]
    ring
  · simp only [StateExperiment.supportPool,pool,Finset.sum_sub_distrib]
    ring
  · rw [target s (by simp) a (by simp),target s (by simp) d (by simp),
      target t (by simp) a (by simp),target t (by simp) d (by simp)]
    convert he.1 using 1; ring
  · rw [target s (by simp) a (by simp),target s (by simp) d (by simp),
      target t (by simp) a (by simp),target t (by simp) d (by simp)]
    convert he.2 using 1; ring_nf

end
end MindFormal.ContractSupport
