import MindFormal.Example.PageReductions.NormalReturnPrice
import MindFormal.Tools.BrownianMaximal
set_option linter.style.header false

/-! The R3 finite readiness bill, before specializing its scalar drift
premises to the complete flat-gain writer. The sign is never conditioned away. -/
namespace MindFormal.PageReductions.Preparation
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [Countable J]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ}

theorem zero_return_bill (hB : BrownianFiltration μ F B)
    (complete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[F 0] s)
    (j : J) (Z : ℝ≥0 → Ω → ℝ) (hZ : StronglyAdapted F Z)
    (hc : ∀ ω, Continuous (fun t ↦ Z t ω)) (a h : ℝ≥0) (ha : 0 < a) (hh : 0 < h)
    {s v b e : ℝ} (hs : 0 < s) (hv : 0 ≤ v) (hb : 0 < b)
    (A : Set Ω) (hA : MeasurableSet A) (hp : 1 - e ≤ μ.real A)
    (hmove : ∀ᵐ ω ∂μ, ω ∈ A →
      |Z a ω - s * B j a ω| ≤ v * a ∧
      ∀ t ≤ h, |Z (a + t) ω - Z a ω - s * (B j (a + t) ω - B j a ω)| ≤ v * t) :
    μ.real (A ∩ {ω | ∃ t ≤ a+h, a ≤ t ∧ Z t ω = 0})ᶜ ≤
      min 1 (e+2*Real.exp (-(b^2/(2*s^2*a)))+
        2*normalCDF ((b+v*a+v*h)/(s*Real.sqrt h))-1) := by
  let c := (b+v*a+v*h)/s
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  let S := {ω | 0 ≤ Z a ω}
  have hS : MeasurableSet[F a] S :=
    measurableSet_le measurable_const (hZ a).measurable
  let O := {ω | (ω ∈ S ∧ ∃ t ≤ h, B j (a+t) ω-B j a ω ≤ -c) ∨
    (ω ∉ S ∧ ∃ t ≤ h, c ≤ B j (a+t) ω-B j a ω)}
  have hO := opposite_hit_probability hB complete j a h hh.ne' hc0 S hS
  change μ.real O = _ at hO
  let bad := {ω | b < |s*B j a ω|}
  have hbmass : μ.real bad ≤ 2*Real.exp (-(b^2/(2*s^2*a))) := by
    have hp := brownian_continuous_absolute (hB.brownian j) a ha (b/s) (div_pos hb hs)
    have hsub : bad ⊆ {ω | ∃ t ≤ a, b/s ≤ |B j t ω|} := by
      intro ω hω
      refine ⟨a,le_rfl,?_⟩
      change b < |s*B j a ω| at hω
      rw [abs_mul,abs_of_pos hs] at hω
      exact (div_le_iff₀ hs).mpr (by nlinarith)
    have he : -((b/s)^2)/(2*(a:ℝ)) = -(b^2/(2*s^2*a)) := by field_simp
    exact (measureReal_mono hsub).trans (hp.trans_eq (by rw [he]))
  let hit := {ω | ∃ t ≤ a+h, a ≤ t ∧ Z t ω = 0}
  have hhit : MeasurableSet hit := by
    have he : hit = {ω | firstZero Z a ω ≤ a+h} := by
      ext ω
      exact (firstZero_le_iff (hc ω) a (a+h)).symm
    rw [he]
    exact F.le (a+h) _ (firstZero_stopping hZ hc a (a+h))
  have hsub : O ≤ᵐ[μ] (A ∩ hit) ∪ Aᶜ ∪ bad := by
    filter_upwards [hmove] with ω hm hω
    by_cases hwa : ω ∈ A
    swap
    · exact Or.inl (Or.inr hwa)
    by_cases hwb : ω ∈ bad
    · exact Or.inr hwb
    have hz : |Z a ω| ≤ b+v*a := by
      have hh := abs_sub_le (Z a ω) (s*B j a ω) 0
      simp only [sub_zero] at hh
      have hb' : |s*B j a ω| ≤ b := le_of_not_gt hwb
      linarith [(hm hwa).1]
    have hzero : ∃ t ≤ a+h, a ≤ t ∧ Z t ω = 0 := by
      rcases hω with ⟨hza,t,ht,hbar⟩ | ⟨hza,t,ht,hbar⟩
      · have hb' : s*(B j (a+t) ω-B j a ω) ≤ -(b+v*a+v*h) := by
          have he := (le_div_iff₀ hs).mp (show B j (a+t) ω-B j a ω ≤ -(b+v*a+v*h)/s by
            simpa only [c,neg_div] using hbar)
          nlinarith
        have hzt : Z (a+t) ω ≤ 0 := by
          have he := (abs_le.mp ((hm hwa).2 t ht)).2
          have ht' : (t:ℝ) ≤ h := ht
          nlinarith [(abs_le.mp hz).2]
        obtain ⟨r,hr,he⟩ := intermediate_value_Icc' (show a ≤ a+t from le_self_add)
          (hc ω).continuousOn ⟨hzt,hza⟩
        exact ⟨r,hr.2.trans (add_le_add le_rfl ht),hr.1,he⟩
      · have hb' : b+v*a+v*h ≤ s*(B j (a+t) ω-B j a ω) := by
          have he := (div_le_iff₀ hs).mp hbar
          nlinarith
        have hzt : 0 ≤ Z (a+t) ω := by
          have he := (abs_le.mp ((hm hwa).2 t ht)).1
          have ht' : (t:ℝ) ≤ h := ht
          nlinarith [(abs_le.mp hz).1]
        have hza' : Z a ω ≤ 0 := (lt_of_not_ge hza).le
        obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show a ≤ a+t from le_self_add)
          (hc ω).continuousOn ⟨hza',hzt⟩
        exact ⟨r,hr.2.trans (add_le_add le_rfl ht),hr.1,he⟩
    exact Or.inl (Or.inl ⟨hwa,hzero⟩)
  have hmass : μ.real O ≤ μ.real (A ∩ hit)+μ.real Aᶜ+μ.real bad :=
    (show μ.real O ≤ μ.real ((A ∩ hit) ∪ Aᶜ ∪ bad) from
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  have hcomp := probReal_add_probReal_compl (μ := μ) hA
  have hhcomp := probReal_add_probReal_compl (μ := μ) (hA.inter hhit)
  have hprice := gaussian_return_price h hh c
  have he : c/Real.sqrt h = (b+v*a+v*h)/(s*Real.sqrt h) := by dsimp [c]; ring
  rw [he] at hprice
  change μ.real (A ∩ hit)ᶜ ≤ _
  apply le_min measureReal_le_one
  linarith

end
end MindFormal.PageReductions.Preparation
