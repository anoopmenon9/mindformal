import MindFormal.Chapters.Ch11.PageConsequences.CoholdRelaxation
import MindFormal.Chapters.Ch11.PageConsequences.CoholdCaps
import MindFormal.Chapters.Ch11.PageConsequences.ActiveCap
import MindFormal.Example.PageReductions.QueryCertificate
set_option linter.style.header false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false
namespace MindFormal.PageConsequences
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators

/-- P1's complete acquisition transfer after an arbitrary entering time.
The recurrent target error, entering relaxation and entire row discrepancy
are derived from numerical cap closure and both original II writers. -/
theorem cohold_transfer {N : ℕ} (P : PageReductions.Flat.Parameters N)
    (hsat : P.saturated=false) (hres : P.residue=0)
    (G : PhysicalGlobalData N 1 Unit Unit)
    (hd : G.data=canonicalPresenceData (PageReductions.Flat.mind P).drift)
    (hreads : G.reads=(PageReductions.Flat.mind P).reads)
    (q H : ℝ≥0) (u : Fin N → ℝ) (w0 : Fin N → Fin N → ℝ)
    {U X K0 K Kbar δ0 δx δr bx bw : ℝ}
    (hU : 0 ≤ U) (hu : ∀ i,0 ≤ u i ∧ u i ≤ U)
    (hK : 0 ≤ K) (hKb : 0 ≤ Kbar) (hδ0 : 0 ≤ δ0)
    (hδx : 0 ≤ δx) (hδr : 0 ≤ δr) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hX : 1-P.activity.g+2*bx ≤ X) (hbar : X < P.attention)
    (xstart : ∀ i,mindActivity (G.state q) i+2*bx ≤ X)
    (rstart : ∀ i,mindTrace (G.state q) i () ≤ X)
    (Wstart : ∀ i j,|mindRelation (G.state q) i j| ≤ K0)
    (noenter : G.pulse q=0)
    (input : ∀ t ∈ Icc (0:ℝ) H,G.input (q+t)=u)
    (nx : ∀ t ∈ Icc (q:ℝ) (q+H), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i))-G.driver q (.inr (.inl i))| ≤ bx)
    (nw : ∀ t ∈ Icc (q:ℝ) (q+H), ∀ i j,
      |G.driver t.toNNReal (.inl (i,j))-G.driver q (.inl (i,j))| ≤ bw)
    (close : K0+P.gain*H*PageReductions.Query.force P U X K+bw < K) :
    let a := normalizedTarget P.activity.σ P.activity.g u
    let dT := (N+1)*N*K*X/P.activity.σ
    let D := 2*δx/P.activity.ν+δr/P.rate+2*H*(dT+4*bx)
    let Δ := Real.exp (P.gain*PageReductions.Flat.loss P X*H)*
      (δ0+bw+P.gain*((1-P.β)*U+2*P.β*X+(2*(1-P.β)*N*X+P.β)*Kbar)*D)
    0 < ∑ i,a i^2 →
    (∀ i,|mindActivity (G.state q) i-a i| ≤ δx) →
    (∀ i,|mindTrace (G.state q) i ()-a i| ≤ δr) →
    (∀ i,‖mindRelation (G.state q) i-w0 i‖ ≤ δ0) →
    (∀ t ∈ Icc (0:ℝ) H, ∀ i j,|coholdRow P.gain P.β (u i) (a i) a (w0 i) t j| ≤ Kbar) →
    (∀ t ∈ Icc (q:ℝ) (q+H),G.pulse t=0 ∧
      (∀ i,mindActivity (G.state t) i ≤ X ∧ mindTrace (G.state t) i () ≤ X) ∧
      (∀ i j,|mindRelation (G.state t) i j| < K)) ∧
    ∀ t ∈ Icc (0:ℝ) H, ∀ i,
      ‖mindRelation (G.state (q+t)) i-coholdRow P.gain P.β (u i) (a i) a (w0 i) t‖ ≤ Δ := by
  intro a dT D Δ hA ex er ew comp
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hσ := P.activity.σ_pos
  have cap := cohold_caps P hsat G hd hreads q H hU hbx hbw hK hbar hX xstart rstart Wstart
    noenter
    (by
      intro t ht i
      have hh := input (t-q) ⟨sub_nonneg.mpr ht.1.le,by linarith [ht.2]⟩
      simp only [add_sub_cancel] at hh
      rw [hh]
      exact (hu i).2)
    nx nw close
  have shifted (t) (ht : t ∈ Icc (0:ℝ) H) : q+t ∈ Icc (q:ℝ) (q+H) := by
    constructor <;> linarith [ht.1,ht.2]
  have hT : 0 ≤ dT := by dsimp [dT]; positivity
  have target (t) (ht : t ∈ Ioc (0:ℝ) H) (i) : |G.target i (q+t)-a i| ≤ dT := by
    have ct := cap (q+t) (shifted t ⟨ht.1.le,ht.2⟩)
    have he := active_target_error P hres (G.state (q+t)) (G.input (q+t)) (G.pulse (q+t))
      (G.realPath (q+t)).property (G.input_nonneg (q+t))
      (fun j ↦ (G.pulse_mem (q+t) j).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one))
      (fun j ↦ (ct.2.1 j).1) (fun j k ↦ (ct.2.2 j k).le) i
    have heq : G.target i (q+t)=normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (PageReductions.Flat.mind P).drift)
          (G.input (q+t)) (G.pulse (q+t)) (G.state (q+t))) i := by
      unfold PhysicalGlobalData.target; rw [hd]; rfl
    rw [heq]
    simpa only [ct.1,input t ⟨ht.1.le,ht.2⟩,Pi.zero_apply,mul_zero,add_zero] using he
  have relax := cohold_relaxation G () (by rw [hd]; exact P.rate_pos) q H a hδx hδr hT hbx ex er
    target
    (fun t ht i ↦ nx (q+t) (shifted t ht) i)
  rw [hd] at relax
  refine ⟨cap,?_⟩
  intro t ht i
  have ai : 0 ≤ a i := le_max_right _ _
  have aiX : |a i| ≤ X := by
    rw [abs_of_nonneg ai]
    exact (normalizedTarget_bounds P.activity.σ P.activity.g u i P.activity.σ_pos P.activity.g_pos
      P.activity.g_lt_one (fun i ↦ (hu i).1)).2.le.trans (by linarith)
  have eps : 0 ≤ 1-P.β := by linarith [P.β_lt_one]
  have hc : 0 ≤ P.gain*((1-P.β)*(u i)+2*P.β*X+(2*(1-P.β)*N*X+P.β)*Kbar) := by
    have hb := P.β_pos.le
    have hg := P.gain_pos.le
    have hui := (hu i).1
    positivity
  have hh := cohold_row_error P G hd hsat q H i a (w0 i) (hu i).1 hX0 hKb hδ0 hbw hA
    (fun j ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact (normalizedTarget_bounds P.activity.σ P.activity.g u j P.activity.σ_pos
        P.activity.g_pos
        P.activity.g_lt_one (fun i ↦ (hu i).1)).2.le.trans (by linarith))
    (fun s hs ↦ ⟨by rw [input s hs],congrFun (cap (q+s) (shifted s hs)).1 i⟩)
    (fun s hs j ↦ (cap (q+s) (shifted s hs)).2.1 j) (fun s hs j ↦ comp s hs i j)
    (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (by linarith [P.β_lt_one]) hA)
      (mul_nonneg P.β_pos.le ai))) (ew i)
    (fun s hs j ↦ nw (q+s) (shifted s hs) i j) t ht
  apply hh.trans
  dsimp only [Δ]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hcoef := mul_le_mul_of_nonneg_left (hu i).2 eps
  have hD : 0 ≤ D := by
    have hn := P.activity.ν_pos
    have hr := P.rate_pos
    dsimp [D]
    positivity
  have hcle : P.gain*((1-P.β)*(u i)+2*P.β*X+(2*(1-P.β)*N*X+P.β)*Kbar) ≤
      P.gain*((1-P.β)*U+2*P.β*X+(2*(1-P.β)*N*X+P.β)*Kbar) := by
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcoef le_rfl) le_rfl) P.gain_pos.le
  exact add_le_add (le_refl (δ0+bw)) (mul_le_mul hcle relax
    (intervalIntegral.integral_nonneg H.coe_nonneg (fun _ _ ↦ by positivity)) (hc.trans hcle))

end
end MindFormal.PageConsequences
