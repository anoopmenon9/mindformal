import MindFormal.Chapters.Ch15.GaussianMargins
set_option linter.style.header false
namespace MindFormal.Transactions
noncomputable section

/-- TX1.11's mark bill, retaining the exact comparison boundary strip. -/
def gaussianMarkBill (mean spread error failure : ℝ) : ℝ :=
  min 1 (failure + normalCDF ((error-mean)/spread) - normalCDF ((-error-mean)/spread))

end
end MindFormal.Transactions
