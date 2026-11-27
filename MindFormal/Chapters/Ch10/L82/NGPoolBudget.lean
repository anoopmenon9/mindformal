import MindFormal.Chapters.Ch10.L82.NGActiveCue

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The complete NG1.4--5 instantaneous pool budgets. These identities
retain every transformed input. Their native specialization evaluates
both sides on full physical histories; a matched-field comparison is not
silently substituted for a comparison of two different trajectories. -/
namespace MindFormal.Logic.L82.NG1
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

def fullMargin (σ g α : ℝ) (J : Content → ℝ) (i : Content) : ℝ :=
  J i-(g+α)*pool σ J

theorem all_other_changes (J₀ J₁ : Content → ℝ) (i : Content) :
    (∑ j,J₁ j)-(∑ j,J₀ j)=
      (J₁ i-J₀ i)+∑ j ∈ Finset.univ.erase i,(J₁ j-J₀ j) := by
  classical
  rw [← Finset.sum_sub_distrib,Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  ring

theorem full_margin_change (σ g α : ℝ) (J₀ J₁ : Content → ℝ) (i : Content) :
    fullMargin σ g α J₁ i-fullMargin σ g α J₀ i=
      (1-(g+α))*(J₁ i-J₀ i)-
        (g+α)*(∑ j ∈ Finset.univ.erase i,(J₁ j-J₀ j)) := by
  have hs := all_other_changes J₀ J₁ i
  unfold fullMargin pool
  linear_combination -(g+α)*hs

/-- The denominator is the product of both full pools. No presumed
ordering of either pool or either path is needed for this identity. -/
theorem full_share_change (σ : ℝ) (hσ : 0<σ) (J₀ J₁ : Content → ℝ)
    (h₀ : ∀ j,0≤J₀ j) (h₁ : ∀ j,0≤J₁ j) (i : Content) :
    J₁ i/pool σ J₁-J₀ i/pool σ J₀=
      ((pool σ J₀-J₀ i)*(J₁ i-J₀ i)-
        J₀ i*(∑ j ∈ Finset.univ.erase i,(J₁ j-J₀ j)))/(pool σ J₀*pool σ J₁) := by
  have hp₀ := (pool_pos σ J₀ hσ h₀).ne'
  have hp₁ := (pool_pos σ J₁ hσ h₁).ne'
  have hs : pool σ J₁-pool σ J₀=
      (J₁ i-J₀ i)+∑ j ∈ Finset.univ.erase i,(J₁ j-J₀ j) := by
    simpa only [pool,add_sub_add_left_eq_sub] using all_other_changes J₀ J₁ i
  field_simp
  nlinarith [congrArg (fun r : ℝ ↦ J₀ i*r) hs]

/-- The positive awareness threshold is essential at the clipping floor.
The equality-on D7 complement is exactly this strict negative margin. -/
theorem target_below_iff (σ g α : ℝ) (hσ : 0<σ) (hα : 0<α)
    (J : Content → ℝ) (hJ : ∀ j,0≤J j) (i : Content) :
    normalizedTarget σ g J i<α ↔ fullMargin σ g α J i<0 := by
  have hp := pool_pos σ J hσ hJ
  rw [normalizedTarget,max_lt_iff]
  constructor
  · rintro ⟨hr,_⟩
    have : J i/pool σ J<g+α := by linarith
    have := (div_lt_iff₀ hp).mp this
    unfold fullMargin
    nlinarith
  · intro hm
    have : J i<(g+α)*pool σ J := by
      unfold fullMargin at hm
      linarith
    have := (div_lt_iff₀ hp).mpr this
    exact ⟨by linarith,hα⟩

theorem changed_target_below_iff (σ g α : ℝ) (hσ : 0<σ) (hα : 0<α)
    (J₀ J₁ : Content → ℝ) (hJ₁ : ∀ j,0≤J₁ j) (i : Content) :
    normalizedTarget σ g J₁ i<α ↔
      fullMargin σ g α J₀ i+
        ((1-(g+α))*(J₁ i-J₀ i)-
          (g+α)*(∑ j ∈ Finset.univ.erase i,(J₁ j-J₀ j)))<0 := by
  rw [target_below_iff σ g α hσ hα J₁ hJ₁ i,
    ← full_margin_change σ g α J₀ J₁ i]
  ring_nf

/-- Suppression may fail to help an unchanged rival when the cue adds
more pool load than was released. The floor is paid on both sides. -/
theorem rival_share_change (z P d b : ℝ) (hP : P≠0) (hnew : P-d+b≠0) :
    z/(P-d+b)-z/P=z*(d-b)/(P*(P-d+b)) := by
  field_simp
  ring

theorem rival_gains_iff (z P d b : ℝ) (hz : 0<z)
    (hP : 0<P) (hnew : 0<P-d+b) :
    z/P<z/(P-d+b) ↔ b<d := by
  rw [← sub_pos,rival_share_change z P d b hP.ne' hnew.ne']
  constructor
  · intro h
    have hn := (div_pos_iff.mp h).resolve_right (by
      intro hbad
      exact (not_lt_of_gt (mul_pos hP hnew)) hbad.2)
    have := (mul_pos_iff.mp hn.1).resolve_right (by
      intro hbad
      exact (not_lt_of_gt hz) hbad.1)
    linarith [this.2]
  · intro h
    exact div_pos (mul_pos hz (sub_pos.mpr h)) (mul_pos hP hnew)

theorem unsupported_rival_no_gain (P d b : ℝ) :
    (0:ℝ)/(P-d+b)-(0:ℝ)/P=0 := by simp

theorem clipping_can_remove_gain (z P₀ P₁ g : ℝ)
    (h₀ : z/P₀≤g) (h₁ : z/P₁≤g) :
    max (z/P₀-g) 0=max (z/P₁-g) 0 := by
  rw [max_eq_right (sub_nonpos.mpr h₀),max_eq_right (sub_nonpos.mpr h₁)]

def nativeMargin (P : PhysicalGlobalData 6 2 Unit Unit) (t α : ℝ)
    (i : Content) : ℝ :=
  fullMargin P.data.activity.σ P.data.activity.g α (P.J t) i

/-- Both complete targets are evaluated on their own full values, focus,
returns, traces and relation rows. Only the fixed activity constants match. -/
theorem native_margin_change (P₀ P₁ : PhysicalGlobalData 6 2 Unit Unit)
    (hactivity : P₁.data.activity=P₀.data.activity) (t α : ℝ) (i : Content) :
    nativeMargin P₁ t α i-nativeMargin P₀ t α i=
      (1-(P₀.data.activity.g+α))*(P₁.J t i-P₀.J t i)-
        (P₀.data.activity.g+α)*
          (∑ j ∈ Finset.univ.erase i,(P₁.J t j-P₀.J t j)) := by
  unfold nativeMargin
  rw [hactivity]
  exact full_margin_change _ _ _ _ _ _

theorem native_target_below_iff (P : PhysicalGlobalData 6 2 Unit Unit)
    (t α : ℝ) (hα : 0<α) (i : Content) :
    P.target i t<α ↔ nativeMargin P t α i<0 := by
  exact target_below_iff _ _ _ P.data.activity.σ_pos hα _
    (fun _ ↦ P.data.transform.nonneg _) i

/-- At alpha=0 every physical activity is aware, regardless of inhibition.
This boundary therefore supplies no candidate-nonawareness conclusion. -/
theorem zero_bar_all_aware (P : PhysicalGlobalData 6 2 Unit Unit) (t : ℝ) (i : Content) :
    (0:ℝ)≤P.x t i := (P.realPath t).property.1 i

end
end MindFormal.Logic.L82.NG1
