import MindFormal.Run.A641Practice.Stationary

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld ItoFiltration
open CountableScopeRepair.CompleteProjection A617Market
open scoped NNReal

variable {Ω A J : Type*} [mΩ : MeasurableSpace Ω] [Fintype A]
  {N n : A → ℕ} {V Λ : A → Type*} [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)

def occupationCovariance (τ : Ω → ℝ≥0) (f g : ℝ≥0 → Ω → ℝ) : ℝ :=
  occupation (μ:=μ) τ (fun t ω ↦ f t ω*g t ω)-
    occupation (μ:=μ) τ f*occupation (μ:=μ) τ g

theorem coordinate_innovation_mean (a : A)
    (c : CoordinateIndex (Fin (N a)) (n a) (V a) (Λ a))
    (hM : Martingale (coordinateInnovation E a c) ℱ μ) (H : ℝ≥0) :
    (∫ ω, coordinateInnovation E a c H ω ∂μ)=0 := by
  have hz : (fun ω ↦ coordinateInnovation E a c 0 ω)=ᵐ[μ] fun _ ↦ 0 := by
    filter_upwards [E.normal.zero,E.normal.net] with ω h0 hn
    simp only [coordinateInnovation,sub_self,Ioc_self,setIntegral_empty,zero_sub]
    rw [hn a 0,(h0 a).1,(h0 a).2]
    simp
  have hh := hM.setIntegral_eq (i:=0) (j:=H) bot_le MeasurableSet.univ
  simp only [setIntegral_univ] at hh
  rw [integral_congr_ae hz,integral_zero] at hh
  exact hh.symm

/-- The stationary full writer has a covariance correction. The
literal original innovation expectation is retained at random duration. -/
theorem relation_covariance (τ : Ω → ℝ≥0) (a : A) (i j : Fin (N a))
    (hphysical : PhysicalRange E) (h : StationaryCoordinate E τ a (.inl (i,j)))
    (hgain : 0 < occupation (μ:=μ) τ (completeGain E a)) :
    occupation (μ:=μ) τ (completeBracket E a i j)=
      -(occupationCovariance (μ:=μ) τ (completeGain E a) (completeBracket E a i j)+
        innovationRate E τ a (.inl (i,j)))/occupation (μ:=μ) τ (completeGain E a) := by
  have hb := relation_occupation E τ a i j hphysical h
  apply (eq_div_iff hgain.ne').mpr
  dsimp only [occupationCovariance]
  nlinarith only [hb]

theorem relation_covariance_centered (H : ℝ≥0) (a : A) (i j : Fin (N a))
    (hphysical : PhysicalRange E) (h : StationaryCoordinate E (fun _ ↦ H) a (.inl (i,j)))
    (hgain : 0 < occupation (μ:=μ) (fun _ ↦ H) (completeGain E a))
    (hM : Martingale (coordinateInnovation E a (.inl (i,j))) ℱ μ) :
    occupation (μ:=μ) (fun _ ↦ H) (completeBracket E a i j)=
      -occupationCovariance (μ:=μ) (fun _ ↦ H) (completeGain E a) (completeBracket E a i j)/
        occupation (μ:=μ) (fun _ ↦ H) (completeGain E a) := by
  have hb := relation_covariance E (fun _ ↦ H) a i j hphysical h hgain
  have hn : innovationRate E (fun _ ↦ H) a (.inl (i,j))=0 := by
    rw [innovationRate,coordinate_innovation_mean E a (.inl (i,j)) hM H,zero_div]
  simpa only [hn,add_zero] using hb

end
end MindFormal.A641Practice
