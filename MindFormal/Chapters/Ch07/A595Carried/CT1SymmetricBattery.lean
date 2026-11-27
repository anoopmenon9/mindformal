import MindFormal.Chapters.Ch07.A595Carried.CT1FrozenProbe

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A595Carried.CT1
noncomputable section
open Set Filter
open scoped BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable

theorem between_quadratic_roots {A B C y : ℝ} (hA : 0 < A)
    (hy : A*y^2+B*y+C < 0) :
    (-B-Real.sqrt (B^2-4*A*C))/(2*A) < y ∧
      y < (-B+Real.sqrt (B^2-4*A*C))/(2*A) := by
  have hsq : (2*A*y+B)^2 < B^2-4*A*C := by
    nlinarith [mul_neg_of_pos_of_neg hA hy]
  have hD : 0 ≤ B^2-4*A*C := (sq_nonneg _).trans hsq.le
  have hab := abs_lt_of_sq_lt_sq' (hsq.trans_eq (Real.sq_sqrt hD).symm)
    (Real.sqrt_nonneg _)
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    linarith [hab.1]
  · rw [lt_div_iff₀ (by positivity)]
    linarith [hab.2]

/-- The finite climb and one full unit of joint retention follow from
the mean phase line and the members' decaying differences. No native
hit, state enclosure or target margin is supplied as a premise. -/
theorem symmetric_recruitment {M : ℕ} {w : ℝ} (hM : 0 < M) (hw : 0 < w)
    (hD₁ : symD1 M 0 w (17/1000) (1/10) < 0)
    (hdisc : 4*((M : ℝ)^2*w)*symD0 M 0 (17/1000) (1/10) <
      symD1 M 0 w (17/1000) (1/10)^2)
    (z : Fin M → ℝ) (hz : ∀ i,z i ∈ Icc 0 1)
    (hstart : (M : ℝ)^2*w*((∑ j,z j)/M)^2+
      symD1 M 0 w (17/1000) (1/10)*((∑ j,z j)/M)+
      symD0 M 0 (17/1000) (1/10) < 0)
    (hneed : (M : ℝ)^2*w*(1/50)^2+
      symD1 M 0 w (17/1000) (1/10)*(1/50)+
      symD0 M 0 (17/1000) (1/10) < 0) :
    ∃ x : Fin M → ℝ → ℝ,SymSystemSolution 1 0 w (17/1000) (1/10) x ∧
      (∀ i,x i 0=z i) ∧
      ∃ δ : ℝ,0 < δ ∧ ∃ T : ℝ,1 ≤ T ∧
        ∀ t : ℝ,T ≤ t → ∀ i,1/50+δ < x i t := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hA : 0 < (M : ℝ)^2*w := mul_pos (sq_pos_of_pos hMr) hw
  have hl := (between_quadratic_roots hA hstart).1
  have hh := (between_quadratic_roots hA hneed).2
  change symRootLow M 0 w (17/1000) (1/10) < (∑ j,z j)/M at hl
  change (1/50 : ℝ) < symRootHigh M 0 w (17/1000) (1/10) at hh
  obtain ⟨x,hx,hx₀⟩ := sym_system_exists (ν := 1) (I := 0) (Hx := 17/1000)
    (g := 1/10) (by norm_num) hM (by norm_num) hw.le (by norm_num) z (fun i ↦ (hz i).1)
  have hmean := sym_system_mean (by norm_num : (0 : ℝ) ≤ 1) hM hx
    (fun i ↦ (hx₀ i).symm ▸ (hz i).1)
  have hlim := (sym_phase_line (ν := 1) (by norm_num) (by exact_mod_cast hM)
    (by norm_num : (0 : ℝ) ≤ 0) hw (by norm_num : (0 : ℝ) < 17/1000)
    (by norm_num [symD0] : 0 < symD0 M 0 (17/1000) (1/10)) hD₁ hdisc hmean
    (by
      rw [show (∑ j,x j 0)/M=(∑ j,z j)/M by simp only [hx₀]]
      exact div_nonneg (Finset.sum_nonneg fun j _ ↦ (hz j).1) hMr.le)).2.2
    (by simpa only [hx₀] using hl)
  let δ := (symRootHigh M 0 w (17/1000) (1/10)-1/50)/2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hevent : ∀ᶠ t : ℝ in atTop,∀ i,1/50+δ < x i t := by
    apply eventually_all.mpr
    intro i
    exact (sym_members_limit (by norm_num : (0 : ℝ) < 1) hM hx hlim i).eventually
      (lt_mem_nhds (by dsimp only [δ]; linarith))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hevent
  refine ⟨x,hx,hx₀,δ,hδ,max T 1,le_max_right _ _,?_⟩
  intro t ht i
  exact hT t ((le_max_left _ _).trans ht) i

end
end MindFormal.A595Carried.CT1
