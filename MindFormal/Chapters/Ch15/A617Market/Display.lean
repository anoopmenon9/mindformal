import MindTag
import MindFormal.Run.A617Market.Display

set_option linter.style.header false
set_option linter.style.longLine false
namespace MindFormal.A617Market
noncomputable section

/-- 18.11.28, L618. P: matched complete plain/display experiments, private
cue support z = 1, baseline pool P = 2, gap g = 1 / 10 and added display load 2.
Their short references have targets 2 / 5 and 3 / 20, initial activity 2 / 5.
H: nu H = log 10, and the complete actual activity allowance for both runs
is e < 1 / 40. It includes every pool/input contributor, link/value/gain write,
focus pulse, release and returned packet; an instantaneous share change
alone does not establish it. C: at the actual endpoint D7 includes the cue
in the plain experiment and excludes it in the displayed experiment.
The reference endpoint 7 / 40 and both strict awareness margins are proved,
not supplied as the desired native awareness conclusion. -/
@[clause "18.11" 28]
theorem result_18_11_28_L618 {Ω J T Λ : Type*} [MeasurableSpace Ω]
    [Fintype J] [Fintype T] [Fintype Λ] {N n : ℕ}
    (plain shown : StateExperiment Ω N n T Λ J) (ω : Ω) (i : Fin N)
    (ν H e : ℝ) (hH : ν * H = Real.log 10) (he : e < 1 / 40)
    (hp : |mindActivity ((plain.supportHistory ω).state H) i -
      displayReference (2 / 5) ν H| ≤ e)
    (hs : |mindActivity ((shown.supportHistory ω).state H) i -
      displayReference (3 / 20) ν H| ≤ e) :
    i ∈ plain.aware ω H (1 / 5) ∧ i ∉ shown.aware ω H (1 / 5) :=
  display_awareness plain shown ω i ν H e hH he hp hs

end
end MindFormal.A617Market
