import MindFormal.Example.PageReductions.QueryRelation
set_option linter.style.header false

/-! The complete old query comparison, with its relation cap proved. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N : ℕ}

def relationError (P : Flat.Parameters N) (X K Δ bw h : ℝ) : ℝ :=
  Δ+P.gain*h*force P P.activity.σ X K+bw

def targetError (P : Flat.Parameters N) (X K Δ bw h : ℝ) : ℝ :=
  (N+1)*N*X*relationError P X K Δ bw h/P.activity.σ

def queryError (P : Flat.Parameters N) (X K Δ M bx bw h : ℝ) : ℝ :=
  X*Real.exp (-P.activity.ν*(1-rate N P.activity.σ M)*h)+
    (targetError P X K Δ bw h+4*bx)/(1-rate N P.activity.σ M)

/-- A local query theorem over the original physical run. The preceding
acquisition supplies only its already proved entering matrix approximation.
Every continuing query write, full-pool error and fixed-point margin follows
from the original coefficients and the two innovation bounds. -/
theorem query_closed (P : Flat.Parameters N) (hsat : P.saturated = false)
    (hres : P.residue = 0) (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    (a h : ℝ≥0) (G : Fin N → Fin N → ℝ) (p : Fin N)
    {X K0 K1 Δ M bx bw : ℝ} (hX : 1 - P.activity.g ≤ X)
    (hK1 : 0 ≤ K1) (hΔ : 0 ≤ Δ) (hM : 0 ≤ M) (hbx : 0 ≤ bx) (hbw : 0 ≤ bw)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N P.activity.σ M < 1)
    (hstart : ∀ i j, |mindRelation (R.state a) i j| ≤ K0)
    (happrox : ∀ i j, |mindRelation (R.state a) i j - G i j| ≤ Δ)
    (hx : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hr : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindTrace (R.state r) i () ≤ X)
    (hu : ∀ r ∈ Ioc (a : ℝ) (a + h), R.input r =
      fun i ↦ if i = p then P.activity.σ else 0)
    (hq : ∀ r ∈ Ioc (a : ℝ) (a + h), R.pulse r = 0)
    (hnoise : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a (.inr (.inl i))| ≤ bx)
    (hw : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i j,
      |R.driver r.toNNReal (.inl (i, j)) - R.driver a (.inl (i, j))| ≤ bw)
    (hclose : K0 + P.gain * h * force P P.activity.σ X K1 + bw < K1) :
    (∀ r ∈ Icc (a:ℝ) (a+h), ∀ i j, |mindRelation (R.state r) i j| < K1) ∧
    ∃ y : Fin N → ℝ, field P.activity.σ P.activity.g G p y = y ∧
      (∀ i, 0 ≤ y i ∧ y i ≤ 1-P.activity.g) ∧
      (∀ q, q ≠ p → |y q-max (G q p/(4*P.activity.σ)-P.activity.g) 0| ≤
        (rate N P.activity.σ M)^2/(1-rate N P.activity.σ M)+
          M*P.activity.g/P.activity.σ+N*M^2/P.activity.σ^2) ∧
      ∀ t ∈ Icc (0:ℝ) h, ∀ i,
        |mindActivity (R.state (a+t)) i-y i| ≤
          X*Real.exp (-P.activity.ν*(1-rate N P.activity.σ M)*t)+
            (targetError P X K1 Δ bw h+4*bx)/(1-rate N P.activity.σ M) := by
  have hX0 : 0 ≤ X := by linarith [P.activity.g_lt_one]
  have hσ := P.activity.σ_pos
  have hU : ∀ r ∈ Ioc (a:ℝ) (a+h), ∀ i, R.input r i ≤ P.activity.σ := by
    intro r hr i
    rw [hu r hr]
    dsimp only
    split_ifs <;> linarith
  have hc := relation_closed P hsat R hd a h hσ.le hX0 hK1 hbw hstart hx hr hU hq hw hclose
  have hm : ∀ r ∈ Icc (a:ℝ) (a+h), ∀ i j,
      |mindRelation (R.state r) i j-G i j| ≤ relationError P X K1 Δ bw h := by
    intro r hrs i j
    have he := relation_move P hsat R hd a.coe_nonneg hrs.1
      (fun s hs ↦ hx s ⟨hs.1,hs.2.trans hrs.2⟩)
      (fun s hs ↦ hr s ⟨hs.1,hs.2.trans hrs.2⟩)
      (fun s hs i j ↦ (hc s ⟨hs.1,hs.2.trans hrs.2⟩ i j).le)
      (fun s hs ↦ hU s ⟨hs.1,hs.2.trans hrs.2⟩)
      (fun s hs ↦ hq s ⟨hs.1,hs.2.trans hrs.2⟩) (by simpa using hw r hrs) i j
    have hF := force_nonneg P hσ.le hX0 hK1
    have htime := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show r-a ≤ h by linarith [hrs.2]) P.gain_pos.le) hF
    exact (abs_sub_le _ (mindRelation (R.state a) i j) _).trans (by
      unfold relationError
      linarith [happrox i j])
  obtain ⟨y,hy,hyb,_,hmargin⟩ := fixed_point_margin hσ P.activity.g_pos
    P.activity.g_lt_one hM G p hG hrow hL
  refine ⟨hc,y,hy,hyb,hmargin,?_⟩
  have hD : 0 ≤ relationError P X K1 Δ bw h := by
    unfold relationError
    exact add_nonneg (add_nonneg hΔ (mul_nonneg
      (mul_nonneg P.gain_pos.le h.coe_nonneg) (force_nonneg P hσ.le hX0 hK1))) hbw
  have hdQ : 0 ≤ targetError P X K1 Δ bw h := by unfold targetError; positivity
  have hL0 : 0 ≤ rate N P.activity.σ M := by unfold rate; positivity
  have he := query_enclosure R a.coe_nonneg h.coe_nonneg hdQ hL0 hL hbx hX0 y (by
      intro i
      apply abs_le.mpr
      have hxa := hx a ⟨le_rfl,le_add_of_nonneg_right h.coe_nonneg⟩ i
      have hx0 : 0 ≤ mindActivity (R.state a) i := (R.realPath a).property.1 i
      constructor <;> linarith [(hyb i).1,(hyb i).2]) (by simpa using hnoise) (by
      intro r hrs i
      have hce := coefficient_error P hres (R.state r) G p (R.realPath r).property
        (hx r ⟨hrs.1.le,hrs.2⟩) (hm r ⟨hrs.1.le,hrs.2⟩) i
      have hl := field_lipschitz hσ hM P.activity.g G p hrow (mindActivity (R.state r)) y
      have hli := norm_le_pi_norm
        (field P.activity.σ P.activity.g G p (mindActivity (R.state r))-
          field P.activity.σ P.activity.g G p y) i
      rw [hy] at hli hl
      have hli' : |field P.activity.σ P.activity.g G p (mindActivity (R.state r)) i-y i| ≤
          rate N P.activity.σ M*‖fun j ↦ mindActivity (R.state r) j-y j‖ := by
        simpa only [hy,Pi.sub_apply,Pi.sub_def,Real.norm_eq_abs] using hli.trans hl
      have htarget : R.target i r = normalizedTarget P.activity.σ P.activity.g
          (assembledInputs (canonicalPresenceData (Flat.mind P).drift)
            (fun j ↦ if j = p then P.activity.σ else 0) 0 (R.state r)) i := by
        change normalizedTarget R.data.activity.σ R.data.activity.g
          (assembledInputs R.data (R.input r) (R.pulse r) (R.state r)) i = _
        rw [hd,hu r hrs,hq r hrs]
        rfl
      rw [htarget]
      exact (abs_sub_le _ (field P.activity.σ P.activity.g G p (mindActivity (R.state r)) i)
        _).trans (by unfold targetError; linarith))
  rw [hd] at he
  exact he

end
end MindFormal.PageReductions.Query
