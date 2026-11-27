import MindFormal.Example.PageReductions.FrozenComparison
import MindFormal.Example.PageReductions.QueryCoefficient
set_option linter.style.header false

/-! Both parts of R2's stopped cue comparison. All coefficients are taken
from the same physical path and its computed acquisition matrix. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N : ℕ}

theorem role_query_comparison (P : Flat.Parameters N) (hres : P.residue = 0)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    (a h : ℝ≥0) (G : Fin N → Fin N → ℝ) (p : Fin N) {X D M b δ : ℝ}
    (hX : 1 - P.activity.g ≤ X) (hD : 0 ≤ D) (hM : 0 ≤ M) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N P.activity.σ M < 1)
    (hstart : ∀ i, mindActivity (R.state a) i ≤ δ)
    (hx : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hmat : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i j, |mindRelation (R.state r) i j - G i j| ≤ D)
    (hu : ∀ r ∈ Ioc (a : ℝ) (a + h), R.input r = fun i ↦ if i = p then P.activity.σ else 0)
    (hq : ∀ r ∈ Ioc (a : ℝ) (a + h), R.pulse r = 0)
    (hn : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a (.inr (.inl i))| ≤ b) :
    let L := rate N P.activity.σ M
    let d := (N+1)*N*X*D/P.activity.σ
    let η := L^2/(1-L)+M*P.activity.g/P.activity.σ+N*M^2/P.activity.σ^2
    (∀ t ∈ Icc (0:ℝ) h, ∀ q, q ≠ p →
      mindActivity (R.state (a+t)) q ≤
        max (G q p/(4*P.activity.σ)-P.activity.g) 0+M*L/(2*P.activity.σ)+
          δ+(d+4*b)/(1-L)) ∧
    ∀ q, q ≠ p →
      G q p/(4*P.activity.σ)-P.activity.g-η-
        (X*Real.exp (-P.activity.ν*(1-L)*h)+(d+4*b)/(1-L)) ≤
          mindActivity (R.state (a+h)) q := by
  dsimp only
  let L := rate N P.activity.σ M
  let d := (N+1)*N*X*D/P.activity.σ
  have hσ := P.activity.σ_pos
  have hν : R.data.activity.ν = P.activity.ν := by rw [hd]; rfl
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hL0 : 0 ≤ L := by dsimp [L,rate]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hF := (contract hσ hM P.activity.g G p hrow hL).2.continuous
  have htarget : ∀ r ∈ Ioc (a:ℝ) (a+h), ∀ y : Fin N → ℝ, ∀ i,
      |R.target i r-field P.activity.σ P.activity.g G p y i| ≤
        d+L*‖fun j ↦ mindActivity (R.state r) j-y j‖ := by
    intro r hrs y i
    have hc := coefficient_error P hres (R.state r) G p (R.realPath r).property
      (hx r ⟨hrs.1.le,hrs.2⟩) (hmat r ⟨hrs.1.le,hrs.2⟩) i
    have hl := (norm_le_pi_norm
      (field P.activity.σ P.activity.g G p (mindActivity (R.state r))-
        field P.activity.σ P.activity.g G p y) i).trans
      (field_lipschitz hσ hM P.activity.g G p hrow (mindActivity (R.state r)) y)
    have he : R.target i r = normalizedTarget P.activity.σ P.activity.g
        (assembledInputs (canonicalPresenceData (Flat.mind P).drift)
          (fun j ↦ if j = p then P.activity.σ else 0) 0 (R.state r)) i := by
      change normalizedTarget R.data.activity.σ R.data.activity.g
        (assembledInputs R.data (R.input r) (R.pulse r) (R.state r)) i = _
      rw [hd,hu r hrs,hq r hrs]
      rfl
    rw [he]
    have hl' : |field P.activity.σ P.activity.g G p (mindActivity (R.state r)) i-
        field P.activity.σ P.activity.g G p y i| ≤ L*‖fun j ↦ mindActivity (R.state r) j-y j‖ := by
      simpa only [Pi.sub_apply,Pi.sub_def,Real.norm_eq_abs] using hl
    exact (abs_sub_le _ (field P.activity.σ P.activity.g G p (mindActivity (R.state r)) i)
      _).trans (by dsimp only [d] at *; linarith)
  constructor
  · obtain ⟨x,he,hxb,_⟩ := frozen_trajectory P.activity.ν_pos hσ P.activity.g_pos
      P.activity.g_lt_one hM h G p hrow hL
    have hpath := frozen_enclosure R a.coe_nonneg h.coe_nonneg hd0 hL0 hL hb hδ
      (field P.activity.σ P.activity.g G p) hF x (by simpa only [hν] using he) (by
        intro i
        rw [abs_of_nonneg (show 0 ≤ mindActivity (R.state a) i from (R.realPath a).property.1 i)]
        exact hstart i) (by simpa only [Real.toNNReal_coe] using hn)
      (fun r hr i ↦ htarget r hr (x (r-a)) i)
    intro t ht q hqp
    have hrival := rival_trajectory_bound P.activity.ν_pos hσ P.activity.g_pos
      P.activity.g_lt_one hM h G p q hqp hG hrow hL x he hxb t ht
    have hp := (abs_le.mp (hpath t ht q)).2
    dsimp only [L,d] at hp hrival
    linarith
  · obtain ⟨y,hy,hyb,_,hm⟩ := fixed_point_margin hσ P.activity.g_pos P.activity.g_lt_one
      hM G p hG hrow hL
    have hlate := query_enclosure R a.coe_nonneg h.coe_nonneg hd0 hL0 hL hb hX0 y (by
        intro i
        apply abs_le.mpr
        have hxa := hx a ⟨le_rfl,le_add_of_nonneg_right h.coe_nonneg⟩ i
        have hxn : 0 ≤ mindActivity (R.state a) i := (R.realPath a).property.1 i
        constructor <;> linarith [(hyb i).1,(hyb i).2])
      (by simpa only [Real.toNNReal_coe] using hn) (by
        intro r hr i
        simpa only [hy] using htarget r hr y i)
    intro q hqp
    have he := (abs_le.mp (hlate h ⟨h.coe_nonneg,le_rfl⟩ q)).1
    rw [hν] at he
    have hm' := (abs_le.mp (hm q hqp)).1
    dsimp only [L,d] at he
    linarith [le_max_left (G q p/(4*P.activity.σ)-P.activity.g) 0]

end
end MindFormal.PageReductions.Query
