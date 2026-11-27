import MindFormal.Tools.A699Shared.GeometricPassage
import MindFormal.Tools.A699Shared.ScalarChange
set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A699Shared
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open DeterministicBrownianShift.Joint
open scoped NNReal ENNReal
variable {Ω I : Type*} [MeasurableSpace Ω] [Finite I]
  {μ : Measure Ω} {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
  {B : I → ℝ≥0 → Ω → ℝ}

/-- A finite-window geometric no-arrival estimate on the original source
basis. Only this window's actual reflected equation is needed. The target
may depend on every native coordinate and the full past; no independence
of native states and no restart or horizon consistency premise is used. -/
theorem compact_wait_geometric (hB : BrownianFiltration μ ℱ B) (i : I)
    (ν : ℝ≥0) {χ : ℝ} (hχ : 0 < χ) (α : ℝ) (n : ℕ)
    (x : Ω → C(HorizonTime (n : ℝ), ℝ)) (target : ℝ → Ω → ℝ)
    (hx : ∀ᵐ ω ∂μ, ScalarDynamics (Nat.cast_nonneg n) (x ω)
      (loadedCompactPath χ n (sourcePaths hB n ω i))
      (fun t ↦ ν * (target t ω - (x ω).IccExtend (Nat.cast_nonneg n) t)))
    (hT : ∀ᵐ ω ∂μ, ∀ t : HorizonTime (n : ℝ), 0 ≤ target t ω) :
    μ {ω | ∀ t : HorizonTime (n : ℝ), x ω t < α} ≤
      ((gaussianReal 0 1) (Iic (α * (1 + ν) / χ))) ^ n := by
  rw [← unit_failure_mass (hB.brownian i)]
  apply measure_mono_ae
  filter_upwards [hx,hT,common_source_version hB] with ω he ht hs
  intro hnone k hk
  by_contra! hforce
  have hkn : k+1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  let a : HorizonTime (n : ℝ) :=
    ⟨k,Nat.cast_nonneg _,by exact_mod_cast (Nat.le_succ k).trans hkn⟩
  let b : HorizonTime (n : ℝ) :=
    ⟨(k : ℝ)+1,by positivity,by exact_mod_cast hkn⟩
  have hw (t : HorizonTime (n : ℝ)) :
      loadedCompactPath χ n (sourcePaths hB n ω i) t =
        χ * (B i ⟨t,t.property.1⟩ ω - B i 0 ω) := by
    change χ * (continuousSource hB i ⟨t,t.property.1⟩ ω - continuousSource hB i 0 ω) = _
    rw [hs i _,hs i _]
  have ha : (⟨a,a.property.1⟩ : ℝ≥0) = k := by ext; rfl
  have hb : (⟨b,b.property.1⟩ : ℝ≥0) = ((k : ℝ≥0) + 1 : ℝ≥0) := by ext; simp [b]
  have hinc : α * (1 + ν * ((b : ℝ)-a)) <
      loadedCompactPath χ n (sourcePaths hB n ω i) b -
        loadedCompactPath χ n (sourcePaths hB n ω i) a := by
    rw [hw,hw,ha,hb]
    have hf := (div_lt_iff₀ hχ).mp hforce
    dsimp only [unitIncrement] at hf
    dsimp only [a,b]
    nlinarith
  obtain ⟨t,_,hh⟩ := upcross_between (Nat.cast_nonneg n) ν α _ _
    (fun t ↦ target t ω) he a b (by change (k : ℝ) ≤ (k : ℝ)+1; linarith)
    (fun t _ ↦ ht t) hinc
  exact (hnone t).not_ge hh.le

end
end MindFormal.A699Shared
