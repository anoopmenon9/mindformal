import MindFormal.Chapters.Ch11.PageReductions.RoleNative
set_option linter.style.header false

/-! TR3's no-demonstration control: the same stopped-cue comparison excludes
all native commands when every role row has the upper certificate. -/
namespace MindFormal.PageReductions.Query
noncomputable section
open Set
open scoped NNReal BigOperators
variable {N : ℕ}

theorem role_no_act (P : Flat.Parameters N) (hres : P.residue = 0)
    (R : PhysicalGlobalData N 1 Unit Unit)
    (hd : R.data = canonicalPresenceData (Flat.mind P).drift)
    (hreads : R.reads = (Flat.mind P).reads)
    (H a h : ℝ≥0)
    (G : Fin N → Fin N → ℝ) (cue : Fin N)
    {X D M b δ : ℝ} (hX : 1 - P.activity.g ≤ X) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hG : ∀ i j, 0 ≤ G i j) (hrow : ∀ i, ∑ j, |G i j| ≤ M)
    (hL : rate N P.activity.σ M < 1)
    (hwrong : ∀ i, P.outputs i = true → i ≠ cue)
    (hstart : ∀ i, mindActivity (R.state a) i ≤ δ)
    (hx : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i, mindActivity (R.state r) i ≤ X)
    (hmat : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i j, |mindRelation (R.state r) i j - G i j| ≤ D)
    (hq : ∀ r ∈ Ioc (a : ℝ) (a + h), R.pulse r = 0)
    (hn : ∀ r ∈ Icc (a : ℝ) (a + h), ∀ i,
      |R.driver r.toNNReal (.inr (.inl i)) - R.driver a (.inr (.inl i))| ≤ b)
    (hu : ∀ t ∈ Icc (a : ℝ) (a + h),
      (∀ n s i, ((R.native H false).search n).event = some (s, i) → (a : ℝ) ≤ s → t ≤ s) →
      ∀ r ∈ Ioc (a : ℝ) t, R.input r = fun i ↦ if i = cue then P.activity.σ else 0)
    (hleft : ∀ i, P.outputs i = true →
      max (G i cue / (4 * P.activity.σ) - P.activity.g) 0 + M * rate N P.activity.σ M / (2 *
        P.activity.σ) + pathPrice P X D M b δ < P.action)
 :
    ∀ n t i, t ∈ Icc (a:ℝ) (a+h) → ((R.native H false).search n).event ≠ some (t,i) := by
  apply native_no_event_prefix (R.native H false)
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
  intro i
  rw [hreads]
  change (if P.outputs i then mindActivity (R.state t) i-P.action else -1) < 0
  split_ifs with hout
  · have hh := hc.1 h' ⟨h'.coe_nonneg,le_rfl⟩ i (hwrong i hout)
    rw [he] at hh
    have hbnd := hleft i hout
    unfold pathPrice at hbnd
    linarith
  · norm_num

end
end MindFormal.PageReductions.Query
