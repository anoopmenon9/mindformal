import MindFormal.Run.A641Practice.Residue
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {C T Λ : Type*} {n : ℕ} [Fintype C]

/-- The positive inverse in AS4.1, used below only with an explicit
attained-range witness. Its arbitrary default gives no support claim. -/
def requiredInput (ψ : InputTransform) (g z Q : ℝ) : ℝ :=
  if h : ∃ r : ℝ, 0 < r ∧ ψ.ψ r=(g+z)/(1-g-z)*Q then h.choose else 0

theorem requiredInput_eq {ψ : InputTransform} {g z Q : ℝ}
    (r : RequiredRaw ψ g z Q) : requiredInput ψ g z Q=r.raw := by
  unfold requiredInput
  split_ifs with h
  · exact ψ.increasing.injOn h.choose_spec.1 r.positive
      (h.choose_spec.2.trans r.attained.symm)
  · exact False.elim (h ⟨r.raw,r.positive,r.attained⟩)

/-- Complete-background own debt, including the attained inverse and the
strictly positive target branch. It does not assert a later crossing. -/
def OwnDebtLaw (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (z : ℝ) : Prop :=
  ∀ r : RequiredRaw d.transform d.activity.g z (rivalPool d u q s i),
    (∀ ρ, z ≤ residueTarget d u q s i ρ ↔ residueDebt d u q s i r ρ ≤ 0) ∧
    (∀ ρ ρ', residueDebt d u q s i r ρ'-residueDebt d u q s i r ρ = ρ-ρ') ∧
    (∀ R, 0 ≤ R →
      residueDebt d u q s i r (-R)-residueDebt d u q s i r R = 2*R ∧
      0 ≤ max (residueDebt d u q s i r (-R)) 0-max (residueDebt d u q s i r R) 0 ∧
      max (residueDebt d u q s i r (-R)) 0-max (residueDebt d u q s i r R) 0 ≤ 2*R)

theorem own_debt_law (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) {z : ℝ} (hz : 0 < z)
    (hz1 : z < 1-d.activity.g) : OwnDebtLaw d u q s i z := by
  intro r
  refine ⟨residue_target_requirement d u q s i hz hz1 r, ?_, ?_⟩
  · intro ρ ρ'; dsimp only [residueDebt]; ring
  · intro R hR
    dsimp only [residueDebt]
    rw [sub_neg_eq_add]
    exact ⟨unclamped_residue_gap _ _ _, clamped_residue_gap hR⟩

/-- AS4.1--AS4.4, negative own residue. The law also retains arbitrary
signed differences of the admitted residue read at matched backgrounds. -/
@[clause "23.8" 1]
theorem result_23_8_1_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) {z : ℝ} (hz : 0 < z)
    (hz1 : z < 1-d.activity.g) : OwnDebtLaw d u q s i z :=
  own_debt_law d u q s i hz hz1

/-- The positive own-residue direction uses the same complete background
and the same attained inverse, with the sign reversed. -/
@[clause "23.8" 3]
theorem result_23_8_3_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) {z : ℝ} (hz : 0 < z)
    (hz1 : z < 1-d.activity.g) : OwnDebtLaw d u q s i z :=
  own_debt_law d u q s i hz hz1

/-- Complete fresh-carrier inverse requirement. Only the specified old
rival changes; freshPool retains every remaining actual pool contributor. -/
def FreshDebtLaw (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (fresh old : C) (z : ℝ) : Prop :=
  ∀ ρ ρ', ρ ≤ ρ' →
    ∀ (r : RequiredRaw d.transform d.activity.g z (freshPool d u q s fresh old ρ))
      (r' : RequiredRaw d.transform d.activity.g z (freshPool d u q s fresh old ρ')),
      r.raw ≤ r'.raw ∧
      (freshPool d u q s fresh old ρ < freshPool d u q s fresh old ρ' → r.raw < r'.raw)

theorem fresh_debt_law (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (fresh old : C) {z : ℝ} (hz : 0 < z)
    (hz1 : z < 1-d.activity.g) : FreshDebtLaw d u q s fresh old z := by
  intro ρ ρ' hρ r r'
  refine ⟨fresh_requirement_mono d u q s fresh old hz hz1 hρ r r', ?_⟩
  intro hQ
  exact required_raw_strict r r'
    (div_pos (add_pos d.activity.g_pos hz) (by linarith)) hQ

/-- Negative residue on the used rival releases its transformed load.
Both inverse ranges are explicit, so saturation is not bypassed. -/
@[clause "23.8" 2]
theorem result_23_8_2_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (roles : {p : C × C // p.1 ≠ p.2})
    {z : ℝ} (hz : 0 < z) (hz1 : z < 1-d.activity.g) :
    FreshDebtLaw d u q s roles.val.1 roles.val.2 z :=
  fresh_debt_law d u q s _ _ hz hz1

/-- Positive residue on the old rival reverses the fresh-carrier direction. -/
@[clause "23.8" 4]
theorem result_23_8_4_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (roles : {p : C × C // p.1 ≠ p.2})
    {z : ℝ} (hz : 0 < z) (hz1 : z < 1-d.activity.g) :
    FreshDebtLaw d u q s roles.val.1 roles.val.2 z :=
  fresh_debt_law d u q s _ _ hz hz1

/-- Both gap sizes, including clipping of the nonnegative extra-drive
debt, the entire transformed old-rival pool change, and the fresh carrier's
exact difference of attained positive inverse inputs. -/
@[clause "23.8" 5]
theorem result_23_8_5_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (roles : {p : C × C // p.1 ≠ p.2})
    {z : ℝ} (hz : 0 < z) (hz1 : z < 1-d.activity.g) :
    OwnDebtLaw d u q s roles.val.2 z ∧
    FreshDebtLaw d u q s roles.val.1 roles.val.2 z ∧
    (∀ R, freshPool d u q s roles.val.1 roles.val.2 R-
      freshPool d u q s roles.val.1 roles.val.2 (-R) =
      d.transform.ψ (restInput d u q s roles.val.2+R)-
        d.transform.ψ (restInput d u q s roles.val.2-R)) ∧
    ∀ R
      (rlo : RequiredRaw d.transform d.activity.g z
        (freshPool d u q s roles.val.1 roles.val.2 (-R)))
      (rhi : RequiredRaw d.transform d.activity.g z
        (freshPool d u q s roles.val.1 roles.val.2 R)),
      rhi.raw-rlo.raw =
        requiredInput d.transform d.activity.g z
          (freshPool d u q s roles.val.1 roles.val.2 (-R)+
            (d.transform.ψ (restInput d u q s roles.val.2+R)-
              d.transform.ψ (restInput d u q s roles.val.2-R)))-
        requiredInput d.transform d.activity.g z
          (freshPool d u q s roles.val.1 roles.val.2 (-R)) ∧
      d.transform.ψ rhi.raw-d.transform.ψ rlo.raw =
        (d.activity.g+z)/(1-d.activity.g-z)*
          (d.transform.ψ (restInput d u q s roles.val.2+R)-
            d.transform.ψ (restInput d u q s roles.val.2-R)) := by
  refine ⟨own_debt_law d u q s _ hz hz1, fresh_debt_law d u q s _ _ hz hz1,
    fresh_pool_gap d u q s _ _, ?_⟩
  intro R rlo rhi
  have hp := fresh_pool_gap d u q s roles.val.1 roles.val.2 R
  constructor
  · have he : freshPool d u q s roles.val.1 roles.val.2 R=
        freshPool d u q s roles.val.1 roles.val.2 (-R)+
          (d.transform.ψ (restInput d u q s roles.val.2+R)-
            d.transform.ψ (restInput d u q s roles.val.2-R)) := by linarith
    rw [← he,requiredInput_eq rhi,requiredInput_eq rlo]
  · rw [rhi.attained,rlo.attained,← hp]
    ring

/-- At a matched full state and an attained positive inverse requirement,
changing only the negative own residue weight from a to a+da changes
unclamped return debt by exactly da times the current trace. The identity
holds for signed a, da and the remaining residue; a strict increase further
requires positive da and trace. No later native path ordering is inferred. -/
@[clause "23.8" 17]
theorem result_23_8_17_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (l : Λ) {z : ℝ}
    (r : RequiredRaw d.transform d.activity.g z (rivalPool d u q s i))
    (a da Rrest : ℝ) :
    residueDebt d u q s i r (-((a+da)*mindTrace s i l+Rrest))-
      residueDebt d u q s i r (-(a*mindTrace s i l+Rrest)) = da*mindTrace s i l := by
  dsimp only [residueDebt]
  ring

/-- With the same full background, positive own residue gives the opposite
exact debt change, -da times the current trace. The required inverse remains
explicitly attained; a, da and the other residue summands may be signed.
This is a current input-debt identity, not a future crossing assertion. -/
@[clause "23.8" 22]
theorem result_23_8_22_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (l : Λ) {z : ℝ}
    (r : RequiredRaw d.transform d.activity.g z (rivalPool d u q s i))
    (a da Rrest : ℝ) :
    residueDebt d u q s i r ((a+da)*mindTrace s i l+Rrest)-
      residueDebt d u q s i r (a*mindTrace s i l+Rrest) = -(da*mindTrace s i l) := by
  dsimp only [residueDebt]
  ring

/-- For distinct fresh/old carriers, 0<z<1-g, nonnegative weight increment
and old trace, increasing only the old carrier's negative residue weight
weakly lowers the fresh carrier's required raw input. Both complete fresh
pool inverse values must be attained. Every other contributor is retained;
this matched-state statement supplies no later native entrance event. -/
@[clause "23.8" 21]
theorem result_23_8_21_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (roles : {p : C × C // p.1 ≠ p.2}) (l : Λ)
    {z : ℝ} (hz : 0 < z) (hz1 : z < 1-d.activity.g)
    (a da Rrest : ℝ) (hda : 0 ≤ da) (hr : 0 ≤ mindTrace s roles.val.2 l)
    (rnew : RequiredRaw d.transform d.activity.g z
      (freshPool d u q s roles.val.1 roles.val.2 (-((a+da)*mindTrace s roles.val.2 l+Rrest))))
    (rold : RequiredRaw d.transform d.activity.g z
      (freshPool d u q s roles.val.1 roles.val.2 (-(a*mindTrace s roles.val.2 l+Rrest)))) :
    rnew.raw ≤ rold.raw := by
  apply fresh_requirement_mono d u q s _ _ hz hz1 _ rnew rold
  nlinarith [mul_nonneg hda hr]

/-- At the same distinct-carrier complete background, 0<z<1-g and
nonnegative increment/trace, increasing the old carrier's positive residue
weight weakly raises the fresh carrier's required raw input. Both positive
inverse values are explicitly attained. No future trajectory is held fixed
or ordered by this instantaneous comparison. -/
@[clause "23.8" 23]
theorem result_23_8_23_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (roles : {p : C × C // p.1 ≠ p.2}) (l : Λ)
    {z : ℝ} (hz : 0 < z) (hz1 : z < 1-d.activity.g)
    (a da Rrest : ℝ) (hda : 0 ≤ da) (hr : 0 ≤ mindTrace s roles.val.2 l)
    (rold : RequiredRaw d.transform d.activity.g z
      (freshPool d u q s roles.val.1 roles.val.2 (a*mindTrace s roles.val.2 l+Rrest)))
    (rnew : RequiredRaw d.transform d.activity.g z
      (freshPool d u q s roles.val.1 roles.val.2 ((a+da)*mindTrace s roles.val.2 l+Rrest))) :
    rold.raw ≤ rnew.raw := by
  apply fresh_requirement_mono d u q s _ _ hz hz1 _ rold rnew
  nlinarith [mul_nonneg hda hr]

variable [Fintype Λ]

/-- D4 at fixed current state. All other rate coordinates may be retained
unchanged; neither a later activity ordering nor a duration benefit follows. -/
@[clause "23.8" 24]
theorem result_23_8_24_L646 (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i : C) (l : Λ) (rate' : Λ → ℝ) :
    assembledDrift {d with rate := rate'} u q s (.inr (.inr (.inr (i,l))))-
      assembledDrift d u q s (.inr (.inr (.inr (i,l)))) =
        (rate' l-d.rate l)*(mindActivity s i-mindTrace s i l) := by
  simp only [assembledDrift, Sum.elim_inr]
  ring

end
end MindFormal.A641Practice
