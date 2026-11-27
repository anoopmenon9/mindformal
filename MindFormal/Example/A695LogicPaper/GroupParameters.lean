import MindFormal.Example.A695LogicPaper.GroupRead
import MindFormal.Example.A617Judgment.EpisodeFamily

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.Grouped
noncomputable section
open A617Judgment.EpisodeFamily
open scoped Topology
variable {G J : ℕ} [NeZero G] [NeZero J]

def baseParameters (σ g : ℝ) (hσ : 0 < σ) (hg : 0 < g) (hg1 : g < 1) : Parameters where
  activity := ⟨1,σ,g,by norm_num,hσ,hg,hg1⟩
  β := 1/2
  m := 1
  rate := 1
  η := 1
  τ := 1
  sx := 1
  sW := 1
  sv := 1
  β_pos := by norm_num
  β_lt_one := by norm_num
  m_pos := by norm_num
  rate_pos := by norm_num
  η_pos := by norm_num
  τ_pos := by norm_num
  sx_pos := by norm_num
  sW_pos := by norm_num
  sv_pos := by norm_num

/-- These are primitive strict budgets. In particular no acquired bank,
awareness bit, native event, or successful experiment is a field. -/
structure PrimitiveBudget (m : ℕ) (σ g γ : ℝ) : Prop where
  sigma : 8*((G*J:ℕ)+1:ℝ) < σ
  cutoff : g < 1/4
  bank : γ ≤ (3/8)/(32*(J:ℝ))
  pool : 2*(G*J:ℕ) ≤ σ*(1+m:ℝ)/16
  offset : g ≤ 1/(64*(1+m:ℝ))
  small : (G*J:ℕ)*γ+4/σ ≤ bar (J := J) (3/8) σ m*σ/8
  offset_bar : g ≤ bar (J := J) (3/8) σ m/32
  bar_small : bar (J := J) 1 σ m*(1+m:ℝ) ≤ 1/4

omit [NeZero G] in
/-- Every finite partition and word bound admits finite positive primitive
budgets. Sending one auxiliary number to zero only chooses parameters;
the resulting mind always has finite positive coefficients. -/
theorem finite_primitive_budget (m : ℕ) :
    ∃ σ g γ : ℝ,0 < σ ∧ 0 < g ∧ 0 < γ ∧ PrimitiveBudget (G := G) (J := J) m σ g γ := by
  let s : ℝ := 1+m
  let c : ℝ := 1/(2*(J:ℝ)*s^2)
  let a0 : ℝ := (3/8)*c
  have hs : 0 < s := by dsimp [s]; positivity
  have hJ : 0 < (J:ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hc : 0 < c := by dsimp [c]; positivity
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  let V : Set ℝ := {t |
    8*((G*J:ℕ)+1:ℝ)*t < 1 ∧
    32*(G*J:ℕ)*t < s ∧
    t^2 < 1/(64*s) ∧
    (G*J:ℕ)*t^2+4*t < a0/8 ∧
    t < a0/32 ∧
    c*t*s < 1/4 ∧
    t^2 < (3/8)/(32*(J:ℝ)) ∧
    t^2 < 1/4}
  have hopen : IsOpen V := by
    have h1 : IsOpen {t : ℝ | 8*((G*J:ℕ)+1:ℝ)*t < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {t : ℝ | 32*(G*J:ℕ)*t < s} :=
      isOpen_lt (by fun_prop) continuous_const
    have h3 : IsOpen {t : ℝ | t^2 < 1/(64*s)} :=
      isOpen_lt (by fun_prop) continuous_const
    have h4 : IsOpen {t : ℝ | (G*J:ℕ)*t^2+4*t < a0/8} :=
      isOpen_lt (by fun_prop) continuous_const
    have h5 : IsOpen {t : ℝ | t < a0/32} :=
      isOpen_lt continuous_id continuous_const
    have h6 : IsOpen {t : ℝ | c*t*s < 1/4} :=
      isOpen_lt (by fun_prop) continuous_const
    have h7 : IsOpen {t : ℝ | t^2 < (3/8)/(32*(J:ℝ))} :=
      isOpen_lt (by fun_prop) continuous_const
    have h8 : IsOpen {t : ℝ | t^2 < 1/4} :=
      isOpen_lt (by fun_prop) continuous_const
    exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))
  have hzero : (0:ℝ) ∈ V := by
    dsimp only [V,Set.mem_ofPred_eq]
    refine ⟨by norm_num,?_,?_,?_,?_,by norm_num,?_,by norm_num⟩
    all_goals
      norm_num
      first | positivity | exact NeZero.pos J
  have hv : ∀ᶠ t in 𝓝 (0:ℝ),t ∈ V := hopen.mem_nhds hzero
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ),t ∈ V := hv.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ),0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h1,h2,h3,h4,h5,h6,h7,h8⟩ := (hpos.and hnear).exists
  let σ : ℝ := 1/t
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hbar (A : ℝ) : bar (J := J) A σ m=A*c*t := by
    dsimp [bar,σ,c,s]
    field_simp
  refine ⟨σ,t^2,t^2,hσ,sq_pos_of_pos ht,sq_pos_of_pos ht,?_⟩
  refine ⟨?_,h8,h7.le,?_,h3.le,?_,?_,?_⟩
  · apply (lt_div_iff₀ ht).mpr
    exact h1
  · change 2*(G*J:ℕ) ≤ (1/t)*s/16
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mpr
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ ht).mpr
    linarith
  · rw [hbar]
    have hid : ((3/8)*c*t)*σ/8=a0/8 := by
      dsimp [σ,a0]
      field_simp
    rw [hid]
    have hi : 4/σ=4*t := by dsimp [σ]; field_simp
    rw [hi]
    exact h4.le
  · rw [hbar]
    have hh := mul_le_mul_of_nonneg_right h5.le ht.le
    dsimp [a0] at hh
    nlinarith
  · rw [hbar]
    simpa only [one_mul] using h6.le

omit [NeZero G] [NeZero J] in
theorem bar_mono {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    Monotone (fun A ↦ bar (J := J) A σ m) := by
  intro A B h
  exact div_le_div_of_nonneg_right h (by positivity)

end
end MindFormal.A695LogicPaper.Grouped
