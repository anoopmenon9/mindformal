import MindFormal.Equations.Overlap
set_option linter.style.header false

namespace MindFormal
noncomputable section

/-- 05.18 (18.4): eliminating the full-pool rational equilibrium gives the
printed cubic for any item count, including all inactive-private feedforward
load. This checks the polynomial coefficients; root existence, branch choice
and the Cardano expressions are not asserted here. -/
theorem overlap_pool_cubic (P base V N r w b k g : ℝ) (hP : P ≠ 0) (hPb : P - b ≠ 0)
    (heq : P = base + V + r * w * (V / P - N * g) +
      b * k * ((w * (V / P - N * g) - g * P) / (P - b))) :
    let c := base + V - N * r * w * g
    P ^ 3 + (-b - c + b * k * g) * P ^ 2 +
      (b * c - r * w * V + N * b * k * w * g) * P + b * w * V * (r - k) = 0 := by
  dsimp only
  field_simp at heq
  nlinarith

end
end MindFormal
