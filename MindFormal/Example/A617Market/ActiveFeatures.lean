import MindFormal.Example.A617Market.ActiveCertificate

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
namespace MindFormal.A617Market.ActiveTrade
noncomputable section
open ReceiptTiming

def originalCoordinate : Source → Coord
  | .inl ij => .inl ij
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr iba) => .inr (.inr (.inl iba))

def Features (ε : ℝ) : Prop :=
  (mind ε).drift.η 0=1 ∧ (mind ε).drift.η 1=2 ∧
    (mind ε).drift.β=1/2 ∧
    (∀ c : Source,0<(constantNoise ε).matrix (originalCoordinate c) c) ∧
    (∀ z,0<gain ε z)

theorem features {ε : ℝ} (hε : 0<ε) : Features ε := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  · norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  · norm_num [mind,EquationInstance.drift,RationalMind.toInstance,data]
  · intro c
    rcases c with ij | (i | iba) <;>
      simpa only [constantNoise,originalCoordinate,loading,ite_true,Rat.cast_one,mul_one] using hε
  · intro z
    exact hε.trans_le (gain_bounds hε z).1

end
end MindFormal.A617Market.ActiveTrade
