import MindFormal.Tools.A641Practice.Fibers
import MindTag

set_option linter.style.header false

namespace MindFormal.A641Practice
noncomputable section
open Set

/-- RD2.1's full fiber criterion. M ranges over completed minds, compatible
is the declared compatible-preparation set, and performance may be the law
of the entire observed battery. This is identifiability, with no assertion
of an estimation algorithm or a pair passing all four exact standards. -/
@[clause "24.6" 1]
theorem result_24_6_1_L646 {M Y R : Type*} [Nonempty R]
    (compatible : Set M) (performance : M → Y) (readiness : M → R) :
    Identifies compatible performance readiness ↔
      ∀ m ∈ compatible, ∀ m' ∈ compatible,
        performance m = performance m' → readiness m = readiness m' :=
  identification_iff_constant_on_fibers _ _ _

end
end MindFormal.A641Practice
