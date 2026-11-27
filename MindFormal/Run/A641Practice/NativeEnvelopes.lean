import MindFormal.Run.A641Practice.Departure
import MindFormal.Run.A641Practice.Pool

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

namespace ActivityWindow
variable {G : PhysicalGlobalData N n T Λ} {i : Fin N} {a H lo hi noise : ℝ}
    (Q : ActivityWindow G i a H lo hi noise)
include Q

theorem residence {bar : ℝ} (hstart : bar+2*noise ≤ G.x a i)
    (hlo : bar+2*noise ≤ lo) : ∀ t ∈ Icc a H, bar ≤ G.x t i := by
  intro t ht
  have he : Real.exp (-G.data.activity.ν*(t-a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos,ht.1])
  have h₁ := mul_le_mul_of_nonneg_right hstart (Real.exp_pos (-G.data.activity.ν*(t-a))).le
  have h₂ := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr he)
  have hbound := (Q.bounds ht).1
  dsimp only [referenceActivity] at hbound
  nlinarith only [h₁,h₂,hbound]

theorem depart_by {bar : ℝ}
    (hupper : referenceActivity G.data.activity.ν hi (G.x a i) (H-a)+2*noise < bar) :
    G.x H i < bar := (Q.bounds ⟨Q.duration,le_rfl⟩).2.trans_lt hupper

end ActivityWindow

/-- The sufficient onward condition uses every other predictor and the
compound's actual activity throughout its residence. The original factor
activities may be zero; none is removed from the other-input sum. -/
def otherRaw (G : PhysicalGlobalData N n T Λ) (i h : Fin N) (s : ℝ) : ℝ :=
  G.data.drive (G.input s i) (G.pulse s i) (mindValue (G.state s) i)+
    G.data.residue (mindTrace (G.state s) i)+
    ∑ j ∈ Finset.univ.erase h, mindRelation (G.state s) i j*G.x s j

theorem raw_onward (G : PhysicalGlobalData N n T Λ) (i h : Fin N) (s : ℝ) :
    restInput G.data (G.input s) (G.pulse s) (G.state s) i+
      G.data.residue (mindTrace (G.state s) i)=
    otherRaw G i h s+mindRelation (G.state s) i h*G.x s h := by
  have he := Finset.sum_erase_add (s:=Finset.univ)
    (fun j ↦ mindRelation (G.state s) i j*G.x s j) (Finset.mem_univ h)
  dsimp only [restInput,otherRaw,PhysicalGlobalData.x] at he ⊢
  rw [← he]
  ring

/-- A full raw-input and rival-pool certificate gives an actual target
window. Its upper bound follows from EQUATIONS, rather than an omitted
competitor or an imposed cap on the physical activity. -/
theorem onwardWindow {G : PhysicalGlobalData N n T Λ} {i h : Fin N}
    {a H lo Qmax noise : ℝ} (ha : 0 ≤ a) (hH : a ≤ H)
    (hlo : 0 < lo) (hrange : lo < 1-G.data.activity.g) (hb : 0 ≤ noise)
    (r : RequiredRaw G.data.transform G.data.activity.g lo Qmax)
    (hQ : ∀ s ∈ Ioc a H, rivalPool G.data (G.input s) (G.pulse s) (G.state s) i ≤ Qmax)
    (hraw : ∀ s ∈ Ioc a H, r.raw ≤ otherRaw G i h s+mindRelation (G.state s) i h*G.x s h)
    (hξ : ∀ s ∈ Icc a H,
      |G.driver s.toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i))| ≤ noise) :
    ActivityWindow G i a H lo (1-G.data.activity.g) noise := {
  start := ha
  duration := hH
  low_nonnegative := hlo.le
  high_nonnegative := hlo.le.trans hrange.le
  ordered := hrange.le
  noise_nonnegative := hb
  target s hs := ⟨target_lower_from_raw G.data (G.input s) (G.pulse s) (G.state s) i
    hlo hrange r (hQ s hs) (by rw [raw_onward G i h s]; exact hraw s hs),
    (G.target_bounds i s).2.le⟩
  innovation := hξ
  }

end
end MindFormal.A641Practice
