import MindFormal.Tools.A641Awareness.RestrictedReports

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace

private theorem disk_projection_exists (v : Plane) : ∃ p : Plane,‖p‖ ≤ 2 ∧
    ∀ z : Plane,‖z‖ ≤ 2 → ⟪v-p,z-p⟫ ≤ 0 := by
  let K := Metric.closedBall (0 : Plane) 2
  have hn : K.Nonempty := ⟨0,by simp [K]⟩
  obtain ⟨p,hp,hh⟩ := exists_norm_eq_iInf_of_complete_convex hn
    (Metric.isClosed_closedBall : IsClosed K).isComplete (convex_closedBall (0 : Plane) 2) v
  refine ⟨p,by simpa [K,Metric.mem_closedBall,dist_zero_right] using hp,?_⟩
  intro z hz
  exact (norm_eq_iInf_iff_real_inner_le_zero (convex_closedBall (0 : Plane) 2) hp).mp hh z
    (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hz)

def diskProjection (v : Plane) : Plane := (disk_projection_exists v).choose

theorem diskProjection_mem (v : Plane) : ‖diskProjection v‖ ≤ 2 :=
  (disk_projection_exists v).choose_spec.1

theorem diskProjection_error (v z : Plane) (hz : ‖z‖ ≤ 2) :
    ‖diskProjection v-z‖ ≤ ‖v-z‖ := by
  have hi : ⟪v-diskProjection v,z-diskProjection v⟫ ≤ 0 :=
    (disk_projection_exists v).choose_spec.2 z hz
  have hn := norm_sub_sq_real (v-diskProjection v) (z-diskProjection v)
  have he : (v-diskProjection v)-(z-diskProjection v)=v-z := by abel
  rw [he,norm_sub_rev z (diskProjection v)] at hn
  nlinarith only [hi,hn,sq_nonneg (‖v-diskProjection v‖),
    norm_nonneg (diskProjection v-z),norm_nonneg (v-z)]

def twoReportsLin (p q : Plane) : Plane →ₗ[ℝ] Plane where
  toFun := twoReports p q
  map_add' v w := by ext i;fin_cases i <;> simp [twoReports,inner_add_right]
  map_smul' a v := by ext i;fin_cases i <;> simp [twoReports,inner_smul_right]

theorem twoReports_bijective (p q : Plane) (hp : ‖p‖=1) (hq : ‖q‖=1)
    (hsep : |⟪p,q⟫| < 1) : Function.Bijective (twoReportsLin p q) := by
  have hinj : Function.Injective (twoReportsLin p q) := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro v hv
    change v=0
    have hh := report_conditioning p q v hp hq hsep
    change twoReports p q v=0 at hv
    rw [hv,norm_zero,zero_div] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

def reportsEquiv (p q : Plane) (hp : ‖p‖=1) (hq : ‖q‖=1)
    (hsep : |⟪p,q⟫| < 1) : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofBijective (twoReportsLin p q) (twoReports_bijective p q hp hq hsep)

theorem decoded_report_error (p q z report out : Plane) (hp : ‖p‖=1) (hq : ‖q‖=1)
    (hsep : |⟪p,q⟫| < 1) (hz : ‖z‖ ≤ 2) {εrep εdec : ℝ}
    (hrep : ‖report-twoReports p q z‖ ≤ εrep)
    (hdec : ‖out-diskProjection ((reportsEquiv p q hp hq hsep).symm report)‖ ≤ εdec) :
    ‖out-z‖ ≤ εrep/Real.sqrt (1-|⟪p,q⟫|)+εdec := by
  let J := reportsEquiv p q hp hq hsep
  have he : twoReports p q (J.symm report-z)=report-twoReports p q z := by
    change twoReportsLin p q (J.symm report-z)=_
    rw [map_sub]
    exact congrArg (fun w ↦ w-twoReports p q z) (J.apply_symm_apply report)
  have hbound := report_conditioning p q (J.symm report-z) hp hq hsep
  rw [he] at hbound
  have herror := hbound.trans (div_le_div_of_nonneg_right hrep (Real.sqrt_nonneg _))
  have hproj := diskProjection_error (J.symm report) z hz
  have htri := norm_sub_le_norm_sub_add_norm_sub out (diskProjection (J.symm report)) z
  linarith

end
end MindFormal.A641Awareness
