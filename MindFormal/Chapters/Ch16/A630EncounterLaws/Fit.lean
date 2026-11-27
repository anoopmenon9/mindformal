import MindTag
import MindFormal.Tools.A630EncounterLaws.Offset
import MindFormal.Tools.A630EncounterLaws.Separation

set_option linter.style.header false

namespace MindFormal.A630EncounterLaws
noncomputable section

/-- OM2.3: the independently calibrated acquired payoff vector has
best common-offset error exactly half the range of its differences
from actual opponents' payoff means. The midpoint attains the minimum,
and every offset has at least that error; singleton menus are included. -/
@[clause "19.15" 8]
theorem result_19_15_8_L631 {C : Type*} [Fintype C] [Nonempty C]
    (learned actual : C → ℝ) :
    offsetError (learned-actual) ((upper (learned-actual)+lower (learned-actual))/2) =
      fit learned actual ∧ ∀ b, fit learned actual ≤ offsetError (learned-actual) b :=
  half_range (learned-actual)

/-- OM2.4: compact finite simplexes and continuous game regret give a
strictly positive game-dependent separation modulus. The modulus is the
infimum over the exact away set, with infinity on an empty away set.
No native process is required to compute this compactness certificate. -/
@[clause "19.15" 10]
theorem result_19_15_10_L631 {A : Type*} [Fintype A] [Nonempty A]
    {C : A → Type*} [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (u : A → ((i : A) → C i) → ℝ) {h : ℝ} (hh : 0 < h) :
    0 < A640Standards.MenuGames.Law.regretModulus u h ∧
    ((∃ S : A640Standards.MenuGames.Law A C, ¬ S.nearNash u h) →
      ∃ S : A640Standards.MenuGames.Law A C, ¬ S.nearNash u h ∧
        A640Standards.MenuGames.Law.regretModulus u h=ENNReal.ofReal (S.maxRegret u) ∧
        ∀ Q : A640Standards.MenuGames.Law A C, ¬ Q.nearNash u h →
          S.maxRegret u ≤ Q.maxRegret u) ∧
    ((¬ ∃ S : A640Standards.MenuGames.Law A C, ¬ S.nearNash u h) →
      A640Standards.MenuGames.Law.regretModulus u h=⊤) :=
  separation_minimum u hh

end
end MindFormal.A630EncounterLaws
