import MindFormal.Run.A641Practice.NativeEnvelopes
import MindFormal.Run.A641Practice.BankComparison
import MindTag

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false

namespace MindFormal.A641Practice
noncomputable section
open Set
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

/-- The printed full finite entrance/miss conditions, applied on one
actual continuation. Familiar factor membership and consequence
membership are separate native activity tests. -/
@[clause "23.9" 1]
theorem result_23_9_1_L646 {G : PhysicalGlobalData N n T Λ}
    {factors : Finset (Fin N)} {i : Fin N} {a H bar : ℝ}
    {lo hi noise : Fin N → ℝ} (hH : a < H)
    (Q : ∀ j ∈ factors, ActivityWindow G j a H (lo j) (hi j) (noise j))
    (Qi : ActivityWindow G i a H (lo i) (hi i) (noise i))
    (hfactor : ∀ j ∈ factors,
      deadlineTarget G.data.activity.ν (H-a) (G.x a j) (bar+2*noise j) ≤ lo j)
    (hstart : G.x a i+2*noise i < bar)
    (hend : referenceActivity G.data.activity.ν (hi i) (G.x a i) (H-a)+2*noise i < bar) :
    (∀ j ∈ factors, bar ≤ G.x H j) ∧ ∀ t ∈ Icc a H, G.x t i < bar :=
  ⟨fun j hj ↦ (Q j hj).return_by hH (hfactor j hj),Qi.no_hit hstart hend⟩

/-- Competing factors can lower the consequence's full target even when
they also add consequence input. The native miss is certified separately
by the complete upper window, with every factor still paid for. -/
@[clause "23.9" 3]
theorem result_23_9_3_L646 {G : PhysicalGlobalData N n T Λ} {i : Fin N}
    {a H lo hi noise bar : ℝ} (Q : ActivityWindow G i a H lo hi noise)
    (u' q' : Fin N → ℝ) (s' : MindState (Fin N) n T Λ)
    (hpool : pool G.data.activity.σ (assembledInputs G.data u' q' s')*
      (assembledInputs G.data (G.input a) (G.pulse a) (G.state a) i-assembledInputs G.data u' q' s' i) <
      assembledInputs G.data u' q' s' i*
        (pool G.data.activity.σ (assembledInputs G.data (G.input a) (G.pulse a) (G.state a))-
          pool G.data.activity.σ (assembledInputs G.data u' q' s')))
    (hbranch : G.data.activity.g < assembledInputs G.data u' q' s' i/
      pool G.data.activity.σ (assembledInputs G.data u' q' s'))
    (hstart : G.x a i+2*noise < bar)
    (hend : referenceActivity G.data.activity.ν hi (G.x a i) (H-a)+2*noise < bar) :
    G.target i a < normalizedTarget G.data.activity.σ G.data.activity.g
      (assembledInputs G.data u' q' s') i ∧
    ∀ t ∈ Icc a H, G.x t i < bar := by
  have hP := pool_pos _ (assembledInputs G.data (G.input a) (G.pulse a) (G.state a))
    G.data.activity.σ_pos (fun _ ↦ G.data.transform.nonneg _)
  have hP' := pool_pos _ (assembledInputs G.data u' q' s')
    G.data.activity.σ_pos (fun _ ↦ G.data.transform.nonneg _)
  exact ⟨(strict_target_change hP hP').mpr ⟨by nlinarith only [hpool],hbranch⟩,Q.no_hit hstart hend⟩

/-- Once acquired and discriminated on its declared battery, an existing
compound is one actual parent. Its full onward and residence certificate
is needed in addition to that semantic preparation. -/
@[clause "23.9" 12]
theorem result_23_9_12_L646 {G : PhysicalGlobalData N n T Λ} {i h : Fin N}
    (hdistinct : h ≠ i) {a H lo Qmax noise bar : ℝ} (ha : 0 ≤ a) (hH : a < H)
    (hlo : 0 < lo) (hrange : lo < 1-G.data.activity.g) (hb : 0 ≤ noise)
    (r : RequiredRaw G.data.transform G.data.activity.g lo Qmax)
    (hQ : ∀ s ∈ Ioc a H, rivalPool G.data (G.input s) (G.pulse s) (G.state s) i ≤ Qmax)
    (hraw : ∀ s ∈ Ioc a H, r.raw ≤ otherRaw G i h s+mindRelation (G.state s) i h*G.x s h)
    (hξ : ∀ s ∈ Icc a H,
      |G.driver s.toNNReal (.inr (.inl i))-G.driver a.toNNReal (.inr (.inl i))| ≤ noise)
    (hdeadline : deadlineTarget G.data.activity.ν (H-a) (G.x a i) (bar+2*noise) ≤ lo) :
    h ≠ i ∧ (∀ s ∈ Ioc a H, lo ≤ G.target i s) ∧ bar ≤ G.x H i := by
  let Q := onwardWindow ha hH.le hlo hrange hb r hQ hraw hξ
  exact ⟨hdistinct,fun s hs ↦ (Q.target s hs).1,Q.return_by hH hdeadline⟩

/-- AS6 section 4 compares complete supplied-description and production
continuations. Its premise is a full finite enclosure, including their
respective live routes, pulses, competition, acts and returns. -/
@[clause "23.9" 14]
theorem result_23_9_14_L646 {Gt Gp : PhysicalGlobalData N n T Λ} {i : Fin N}
    {a H lot hit lop hip bt bp bar : ℝ} (hH : a < H)
    (Qt : ActivityWindow Gt i a H lot hit bt) (Qp : ActivityWindow Gp i a H lop hip bp)
    (htold : deadlineTarget Gt.data.activity.ν (H-a) (Gt.x a i) (bar+2*bt) ≤ lot)
    (hstart : Gp.x a i+2*bp < bar)
    (hproduced : referenceActivity Gp.data.activity.ν hip (Gp.x a i) (H-a)+2*bp < bar) :
    bar ≤ Gt.x H i ∧ ∀ t ∈ Icc a H, Gp.x t i < bar :=
  ⟨Qt.return_by hH htold,Qp.no_hit hstart hproduced⟩

/-- Value-responsive old/rival drive is charged through the whole actual
pool. An upper native envelope then gives a finite delay of the new
meaning, rather than an instantaneous target sign being called entry. -/
@[clause "23.8" 30]
theorem result_23_8_30_L646 {G : PhysicalGlobalData N n T Λ} {i : Fin N}
    {a H lo hi noise bar : ℝ} (Q : ActivityWindow G i a H lo hi noise)
    (s : MindState (Fin N) n T Λ) (old : Fin N) (v : Fin n → T → ℝ)
    (hne : i ≠ old) (hstate : G.state a=replaceBank s old v)
    (hdrive : G.data.drive (G.input a old) (G.pulse a old) (mindValue s old) <
      G.data.drive (G.input a old) (G.pulse a old) v)
    (hraw : 0 < valueRoute G.data s old+
      G.data.drive (G.input a old) (G.pulse a old) (mindValue s old))
    (hbranch : G.data.activity.g < assembledInputs G.data (G.input a) (G.pulse a) s i/
      pool G.data.activity.σ (assembledInputs G.data (G.input a) (G.pulse a) s))
    (hstart : G.x a i+2*noise < bar)
    (hupper : referenceActivity G.data.activity.ν hi (G.x a i) (H-a)+2*noise < bar) :
    G.target i a < normalizedTarget G.data.activity.σ G.data.activity.g
      (assembledInputs G.data (G.input a) (G.pulse a) s) i ∧
    ∀ t ∈ Icc a H, G.x t i < bar := by
  have h := bank_rival_target G.data (G.input a) (G.pulse a) s old i v hne hdrive hraw hbranch
  rw [← hstate] at h
  exact ⟨h,Q.no_hit hstart hupper⟩

end
end MindFormal.A641Practice
