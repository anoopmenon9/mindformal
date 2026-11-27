import MindFormal.Example.PageReductions.QueryWindow
import MindFormal.Example.PageReductions.FlatQuiet
set_option linter.style.header false

/-! The old ready blank dissipates actual activity without resetting it. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set MeasureTheory
variable {N : ℕ}

def blankRate (P : Flat.Parameters N) (K : ℝ) : ℝ := (N+1)*N*K/P.activity.σ
def blankError (P : Flat.Parameters N) (X K b t : ℝ) : ℝ :=
  X*Real.exp (-P.activity.ν*(1-blankRate P K)*t)+4*b/(1-blankRate P K)

theorem blank_target (P : Flat.Parameters N) (hres : P.residue = 0)
    (z : MindState (Fin N) 1 Unit Unit) {K : ℝ}
    (hz : PhysicalMindState z) (hW : ∀ i j, |mindRelation z i j| ≤ K) (i : Fin N) :
    normalizedTarget P.activity.σ P.activity.g
      (assembledInputs (canonicalPresenceData (Flat.mind P).drift) 0 0 z) i ≤
        blankRate P K*‖mindActivity z‖ := by
  have he := Flat.quiet_target_bound P hres z 0 hz (fun j ↦ by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hz.1 j)] using norm_le_pi_norm (mindActivity z) j)
    hW (fun _ ↦ le_rfl) i
  have hz0 : normalizedTarget P.activity.σ P.activity.g (0 : Fin N → ℝ) i = 0 := by
    simp [normalizedTarget,P.activity.g_pos.le]
  rw [hz0,sub_zero] at he
  exact (le_abs_self _).trans (he.trans_eq (by unfold blankRate; ring))

theorem blank_enclosure (P : Flat.Parameters N) (hres : P.residue = 0)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    {a h X K b : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hX : 0 ≤ X)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (hL : blankRate P K < 1)
    (hstart : ∀ i, mindActivity (R.state a) i ≤ X)
    (hW : ∀ r ∈ Ioc a (a + h), ∀ i j, |mindRelation (R.state r) i j| ≤ K)
    (hu : ∀ r ∈ Ioc a (a + h), R.input r = 0)
    (hq : ∀ r ∈ Ioc a (a + h), R.pulse r = 0)
    (hnoise : ∀ r ∈ Icc a (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a.toNNReal (.inr (.inl i))| ≤ b) :
    ∀ t ∈ Icc 0 h, ∀ i, mindActivity (R.state (a+t)) i ≤ blankError P X K b t := by
  have hσ := P.activity.σ_pos
  have hL0 : 0 ≤ blankRate P K := by unfold blankRate; positivity
  have he := query_enclosure R ha hh (le_refl 0) hL0 hL hb hX 0 (by
      intro i
      change |mindActivity (R.state a) i-0| ≤ X
      rw [sub_zero,abs_of_nonneg (show 0 ≤ mindActivity (R.state a) i from (R.realPath
        a).property.1 i)]
      exact hstart i)
    hnoise (by
      intro r hr i
      have ht : R.target i r = normalizedTarget P.activity.σ P.activity.g
          (assembledInputs (canonicalPresenceData (Flat.mind P).drift) 0 0 (R.state r)) i := by
        change normalizedTarget R.data.activity.σ R.data.activity.g
          (assembledInputs R.data (R.input r) (R.pulse r) (R.state r)) i = _
        rw [hd,hu r hr,hq r hr]
        rfl
      simp only [Pi.zero_apply,sub_zero,zero_add,abs_of_nonneg (R.target_bounds i r).1]
      rw [ht]
      exact blank_target P hres (R.state r) (R.realPath r).property (hW r hr) i)
  intro t ht i
  have hh' := he t ht i
  rw [hd] at hh'
  simp only [Pi.zero_apply,sub_zero,zero_add] at hh'
  change |mindActivity (R.state (a+t)) i| ≤ blankError P X K b t at hh'
  have hz : mindActivity (R.state (a+t)) i ≤ |mindActivity (R.state (a+t)) i| := le_abs_self _
  exact hz.trans hh'

end
end MindFormal.PageReductions.Query
