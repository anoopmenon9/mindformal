import MindFormal.Example.A617Judgment.SupportNativeWriters
import MindFormal.Example.PageReductions.QueryWindow
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d)

omit [NeZero d]

def blankRate (K : ℝ) : ℝ := (d+3)*K/P.activity.σ
def blankFloor (K b : ℝ) : ℝ := 4*b/(1-P.blankRate K)
def blankError (X K b t : ℝ) : ℝ :=
  X*Real.exp (-P.activity.ν*(1-P.blankRate K)*t)+P.blankFloor K b

/-- The S18 blank contraction uses its single row numerator. Full
normalization contributes no extra dimension factor. -/
theorem blank_target (z : MindState (Port d) 2 Unit Unit) {K : ℝ} (hK : 0 ≤ K)
    (hW : ∀ i j, |mindRelation z i j| ≤ K) (i : Port d) :
    normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData P.mind.drift) 0 0 z) i ≤
        P.blankRate K*‖mindActivity z‖ := by
  have hσ := P.activity.σ_pos
  let J := assembledInputs (canonicalPresenceData P.mind.drift) 0 0 z
  have hJ (j : Port d) : 0 ≤ J j := le_max_right _ _
  have hn (j : Port d) : J j ≤ (d+3)*K*‖mindActivity z‖ := by
    have hp := PageFamily.prediction_bound z (fun k ↦ by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (mindActivity z) k) j (hW j)
    simp only [Nat.cast_add,Nat.cast_ofNat] at hp
    change max (drive P.ε P.Ls 0 0 (mindValue z j)+0+∑ k,mindRelation z j k*mindActivity z k) 0 ≤ _
    simp only [drive,zero_mul,zero_div,add_zero,zero_add]
    exact max_le ((le_abs_self _).trans hp) (by positivity)
  have hp : P.activity.σ ≤ pool P.activity.σ J :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hJ j)
  have hh := div_le_div₀ (by positivity : 0 ≤ (d+3)*K*‖mindActivity z‖)
    (hn i) P.activity.σ_pos hp
  have hu : normalizedTarget P.activity.σ P.activity.g J i ≤
      ((d+3)*K*‖mindActivity z‖)/P.activity.σ :=
    max_le (by change J i/pool P.activity.σ J-P.activity.g ≤ _; linarith [P.activity.g_pos])
      (by positivity)
  exact hu.trans_eq (by unfold blankRate; ring)

theorem blank_enclosure (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData P.mind.drift)
    {a h X K b : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (hL : P.blankRate K < 1)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ X)
    (hW : ∀ t ∈ Ioc a (a + h), ∀ i j, |mindRelation (G.state t) i j| ≤ K)
    (hu : ∀ t ∈ Ioc a (a + h), G.input t = 0)
    (hq : ∀ t ∈ Ioc a (a + h), G.pulse t = 0)
    (hnoise : ∀ t ∈ Icc a (a + h), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc 0 h,∀ i,mindActivity (G.state (a+t)) i ≤ P.blankError X K b t := by
  have hσ := P.activity.σ_pos
  have hL0 : 0 ≤ P.blankRate K := by unfold blankRate; positivity
  have he := PageReductions.Query.query_enclosure G ha hh (le_rfl : (0 : ℝ) ≤ 0)
    hL0 hL hb hX 0 (by
      intro i
      have hx0 : 0 ≤ mindActivity (G.state a) i := (G.realPath a).property.1 i
      rw [Pi.zero_apply,sub_zero,abs_of_nonneg hx0]
      exact hstart i) hnoise (by
      intro t ht i
      simp only [Pi.zero_apply,sub_zero,zero_add,abs_of_nonneg (G.target_bounds i t).1]
      change normalizedTarget G.data.activity.σ G.data.activity.g
        (assembledInputs G.data (G.input t) (G.pulse t) (G.state t)) i ≤ _
      rw [hdata,hu t ht,hq t ht]
      exact P.blank_target (G.state t) hK (hW t ht) i)
  intro t ht i
  have hx := he t ht i
  rw [hdata] at hx
  simp only [Pi.zero_apply,sub_zero,zero_add] at hx
  exact (le_abs_self _).trans hx

end
end MindFormal.A617Judgment.SupportLearning.Parameters
