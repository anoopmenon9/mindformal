import MindFormal.Example.RouteChainCertificate
set_option linter.style.header false

/-! A source obstruction at 03.20.54. EQUATIONS permits a decreasing
response element. The rational constructor admits exactly such a full mind,
with every required noise row nonzero. No clause is tagged as proved here. -/
namespace MindFormal.A630TwoRaces
noncomputable section

def decreasingResponseData : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) :=
  {routeChainRational with response := fun _ _ ↦ -1}

theorem decreasingResponseData_admissible : decreasingResponseData.Admissible := by
  decide +kernel

/-- For every positive noise size this is a fully admitted instance, yet
raising the delivered coordinate from zero to one at a fixed forecast
strictly lowers the corresponding response. This refutes the printed
unqualified nondecreasing response direction, not the admitted monotonicity
in one of its two allowed directions. -/
theorem decreasing_response_refutes_03_20_54 {e : ℝ} (he : 0 < e) :
    let I := decreasingResponseData.toInstance decreasingResponseData_admissible e
    InstanceAdmission I ∧ I.response (fun _ ↦ (1 : ℝ)) 0 < I.response 0 0 := by
  refine ⟨decreasingResponseData.admission decreasingResponseData_admissible he, ?_⟩
  norm_num [RationalMind.toInstance, decreasingResponseData, Fin.sum_univ_one]

end
end MindFormal.A630TwoRaces
