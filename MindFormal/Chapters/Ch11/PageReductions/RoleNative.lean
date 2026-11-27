import MindFormal.Example.PageReductions.RoleQueryComparison
import MindFormal.Example.PageReductions.QueryMovingCap
import MindFormal.Example.PageReductions.BlankComparison
import MindFormal.Chapters.Ch11.RoleClock
set_option linter.style.header false

/-! Original R2: the uniform wrong-role bound and the correct deadline
bound identify the first eligible native act. The cue is required only up to
that act, so the addressed literal can replace it immediately afterwards. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set
open scoped NNReal BigOperators
variable {N : ℕ}

def pathPrice (P : Flat.Parameters N) (X D M b δ : ℝ) : ℝ :=
  δ+((N+1)*N*X*D/P.activity.σ+4*b)/(1-rate N P.activity.σ M)

def latePrice (P : Flat.Parameters N) (X D M b h : ℝ) : ℝ :=
  X*Real.exp (-P.activity.ν*(1-rate N P.activity.σ M)*h)+
    ((N+1)*N*X*D/P.activity.σ+4*b)/(1-rate N P.activity.σ M)

def fixedPrice (P : Flat.Parameters N) (M : ℝ) : ℝ :=
  (rate N P.activity.σ M)^2/(1-rate N P.activity.σ M)+
    M*P.activity.g/P.activity.σ+N*M^2/P.activity.σ^2

/-- The output here is the original native schedule's first post-blank act,
including its slot and time. Its hypotheses are local analytic inputs;
acquisition and noise certificates discharge them in the experiment theorem. -/
theorem role_first_act (P : Flat.Parameters N) (hres : P.residue = 0)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    (hreads : R.reads = (Flat.mind P).reads) (hpause : R.pause = P.pause)
    (H a h : ℝ≥0) (hH : a + h ≤ H)
    (G : Fin N → Fin N → ℝ) (cue right : Fin N) (hrcue : right ≠ cue)
    {X D M b δ : ℝ} (hX : 1 - P.activity.g ≤ X) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N P.activity.σ M < 1) (hright : P.outputs right = true)
    (hwrong : ∀ i, P.outputs i = true → i ≠ right → i ≠ cue)
    (hstart : ∀ i, mindActivity (R.state a) i ≤ δ)
    (hx : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hmat : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i j, |mindRelation (R.state r) i j - G i j| ≤ D)
    (hblank : ∀ t ∈ Icc ((a : ℝ) - P.pause false) a, ∀ i,
      mindActivity (R.state t) i < P.action)
    (hq : ∀ r ∈ Ioc (a : ℝ) (a + h), R.pulse r = 0)
    (hn : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a (.inr (.inl i))| ≤ b)
    (hu : ∀ t ∈ Icc (a : ℝ) (a + h),
      (∀ n s i, ((R.native H false).search n).event = some (s, i) → (a : ℝ) ≤ s → t ≤ s) →
      ∀ r ∈ Ioc (a : ℝ) t, R.input r = fun i ↦ if i = cue then P.activity.σ else 0)
    (hleft : ∀ i, P.outputs i = true → i ≠ right →
      max (G i cue / (4 * P.activity.σ) - P.activity.g) 0 + M * rate N P.activity.σ M / (2 *
        P.activity.σ) + pathPrice P X D M b δ < P.action)
    (hr : P.action < G right cue / (4 * P.activity.σ) - P.activity.g - fixedPrice P M - latePrice
      P X D M b h) :
    ∃ n t, t ∈ Icc (a:ℝ) (a+h) ∧ ((R.native H false).search n).event = some (t,right) ∧
      ∀ m s i, ((R.native H false).search m).event = some (s,i) → (a:ℝ) ≤ s → t ≤ s := by
  have hclock : ∀ t ∈ Icc ((a:ℝ)-R.pause false) a, ∀ i,
      R.reads.guards false (R.realPath t) i < 0 := by
    intro t ht i
    rw [hreads]
    change (if P.outputs i then mindActivity (R.state t) i-P.action else -1) < 0
    split_ifs
    · have hh := hblank t (by simpa only [hpause] using ht) i
      linarith
    · norm_num
  apply native_first_after_blank (R.native H false) a.coe_nonneg
    (le_add_of_nonneg_right h.coe_nonneg) (by exact_mod_cast hH) hclock right
  intro t ht hbefore
  let h' : ℝ≥0 := ⟨t-a,by linarith [ht.1]⟩
  have he : (a:ℝ)+h' = t := by change (a:ℝ)+(t-a)=t; ring
  have hsub {r : ℝ} (hrs : r ∈ Icc (a:ℝ) (a+h')) : r ∈ Icc (a:ℝ) (a+h) :=
    ⟨hrs.1,hrs.2.trans (by rw [he]; exact ht.2)⟩
  have hsub' {r : ℝ} (hrs : r ∈ Ioc (a:ℝ) (a+h')) : r ∈ Ioc (a:ℝ) (a+h) :=
    ⟨hrs.1,hrs.2.trans (by rw [he]; exact ht.2)⟩
  have hc := role_query_comparison P hres R hd a h' G cue hX hD hM hb hδ hG hrow hL
    hstart (fun r hrs ↦ hx r (hsub hrs)) (fun r hrs ↦ hmat r (hsub hrs))
    (by intro r hrs; exact hu t ht hbefore r (by simpa only [he] using hrs))
    (fun r hrs ↦ hq r (hsub' hrs)) (fun r hrs ↦ hn r (hsub hrs))
  constructor
  · intro i hir
    rw [hreads]
    change (if P.outputs i then mindActivity (R.state t) i-P.action else -1) < 0
    split_ifs with hout
    · have hh := hc.1 h' ⟨h'.coe_nonneg,le_rfl⟩ i (hwrong i hout hir)
      rw [he] at hh
      have hbnd := hleft i hout hir
      unfold pathPrice at hbnd
      linarith
    · norm_num
  · intro htd
    have hh := hc.2 right hrcue
    have hh' : h' = h := by apply NNReal.coe_injective; dsimp [h']; linarith
    rw [hh',htd] at he
    rw [hh'] at hh
    rw [hreads]
    change 0 ≤ (if P.outputs right then mindActivity (R.state t) right-P.action else -1)
    rw [ite_eq_left hright,htd]
    unfold fixedPrice latePrice at hr
    linarith

end
end MindFormal.PageReductions.Query
