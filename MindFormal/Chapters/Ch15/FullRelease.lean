import MindFormal.Chapters.Ch15.NativeTransfer
import MindFormal.Chapters.Ch15.GaussianMargins
set_option linter.style.header false

namespace MindFormal.Transactions
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal
open ItoFiltration
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

/-- The held Gaussian comparison uses the original Brownian ground. -/
def deterministicReference (E : StateExperiment Ω N n T Λ J) (R : ℝ≥0) (mean : ℝ)
    (f : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) R))) (z : Ω) : ℝ :=
  haveI := E.ground.probability
  mean + itoVec (show BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian
    from E.bridge.brownian) R (fun j ↦ deterministicLp R (f j)) z

/-- The actual native query mark has the comparison probability up to the
full TX1.10 bill plus the exact Gaussian boundary strip. Every previous native
release is derived recursively; qualification and the mark are conclusions.
The declared read identity identifies a verified Gaussian comparison, not
an assumed law, native certificate or probability. -/
theorem full_native_gaussian_read (E : StateExperiment Ω N n T Λ J)
    {H : ℝ≥0} (hH : H ≤ E.horizon)
    (y : Ω → C(ℝ≥0, MindState (Fin N) n T Λ))
    (hadapt : StronglyAdapted E.ground.filtration (fun t z ↦ y z t))
    (g : Ω → ℝ → MindState (Fin N) n T Λ)
    (hg : ∀ z, IntervalIntegrable (g z) volume 0 H)
    (v defect : Ω → C(HorizonTime H, MindState (Fin N) n T Λ))
    (f : CoordinateIndex (Fin N) n T Λ → J →
      Lp ℝ 2 (predMeasure E.ground.filtration E.ground.μ E.horizon))
    (clearance : ℝ≥0) (b Q : CoordinateIndex (Fin N) n T Λ → ℝ)
    {L entering mode comparison epsilon : ℝ}
    (hL : 0 ≤ L) (he : 0 ≤ entering) (hm : 0 ≤ mode) (hc : 0 ≤ comparison)
    (hQ : ∀ c, 0 ≤ Q c) (hb : ∀ c, 0 ≤ b c)
    (hpos : ∀ c, Q c ≠ 0 → 0 < b c)
    (cap : Set Ω) (hcapm : MeasurableSet cap)
    (hcap : 1 - epsilon ≤ E.ground.μ.real cap)
    (budget : ∀ z ∈ cap, ∀ c, comparisonBracket E (coordinateRead c) (f c)
      (comparisonExit E y clearance) H z ≤ ENNReal.ofReal (Q c))
    (href : ∀ z ∈ cap, reflectedForcing H.coe_nonneg mindFloor (g z) (hg z)
      (y z 0) (v z) = referenceRestriction H (y z))
    (hrefdriver : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ c,
      v z t c = (haveI := E.ground.probability;
        itoVecCont E.ground.brownian E.horizon (f c) ⟨t, t.property.1⟩ z) + defect z t c)
    (hdefect : ∀ z ∈ cap, ∀ t, ‖defect z t‖ ≤ comparison)
    (hstart : ∀ z ∈ cap, ‖(E.supportHistory z).start.val - y z 0‖ ≤ entering)
    (hmodes : ∀ z ∈ cap, IntervalIntegrable (fun s ↦
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) volume 0 H)
    (hmode : ∀ z ∈ cap, ∀ t : HorizonTime H, (∫ s in (0 : ℝ)..(t : ℝ),
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput s)
        (((E.supportHistory z).toFinite H).coupledMode s)
        ((referenceRestriction H (y z)).IccExtend H.coe_nonneg s) - g z s‖) ≤ mode)
    (hlip : ∀ z ∈ cap, ∀ t : HorizonTime H, ∀ x : MindState (Fin N) n T Λ,
      PhysicalMindState x → ‖x - referenceRestriction H (y z) t‖ ≤ clearance →
      ‖assembledDrift (E.supportHistory z).data
        (((E.supportHistory z).toFinite H).coupledInput t)
        (((E.supportHistory z).toFinite H).coupledMode t) x -
        assembledDrift (E.supportHistory z).data
          (((E.supportHistory z).toFinite H).coupledInput t)
          (((E.supportHistory z).toFinite H).coupledMode t)
          (referenceRestriction H (y z) t)‖ ≤ L * ‖x - referenceRestriction H (y z) t‖)
    (hclose : transactionError H L entering ‖b‖ mode comparison < clearance)
    (hyphys : ∀ z t, PhysicalMindState (y z t)) (c : Bool) (query : ℕ)
    (guardMod scoreMod : Fin N → ℝ)
    (hgm : ∀ j, 0 ≤ guardMod j) (hsm : ∀ j, 0 ≤ scoreMod j)
    (guardLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.guards c x j -
        (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, hyphys z _⟩ j| ≤
          guardMod j * ‖x.val - y z t.toNNReal‖)
    (scoreLip : ∀ z ∈ cap, ∀ t ∈ Icc (0 : ℝ) H, ∀ x : PhysicalState N n T Λ,
      ‖x.val - y z t.toNNReal‖ ≤ clearance → ∀ j,
      |(E.supportHistory z).reads.scores c x j -
        (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j| ≤
          scoreMod j * ‖x.val - y z t.toNNReal‖)
    (lo hi : Ω → ℕ → ℝ) (winner : Ω → ℕ → Fin N)
    (htimes : ∀ z ∈ cap, ∀ k < query, 0 ≤ lo z k ∧ lo z k ≤ hi z k ∧ hi z k ≤ H)
    (hreleases : ∀ z ∈ cap, ∀ k < query,
      windowRelease (hi z) ((E.supportHistory z).pause c) k ≤ hi z k)
    (before : ∀ z ∈ cap, ∀ k < query,
      ∀ t ∈ Ico (windowRelease (lo z) ((E.supportHistory z).pause c) k) (lo z k), ∀ j,
      (E.supportHistory z).reads.guards c ⟨y z t.toNNReal, hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (qualifies : ∀ z ∈ cap, ∀ k < query,
      guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z (hi z k).toNNReal, hyphys z _⟩ (winner z k))
    (dominates : ∀ z ∈ cap, ∀ k < query, ∀ t ∈ Icc (lo z k) (hi z k),
      ∀ j, j ≠ winner z k →
        guardMod (winner z k) * transactionError H L entering ‖b‖ mode comparison ≤
          (E.supportHistory z).reads.guards c
            ⟨y z t.toNNReal, hyphys z _⟩ (winner z k) ∧
        (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ j +
          scoreMod j * transactionError H L entering ‖b‖ mode comparison <
        (E.supportHistory z).reads.scores c ⟨y z t.toNNReal, hyphys z _⟩ (winner z k) -
          scoreMod (winner z k) * transactionError H L entering ‖b‖ mode comparison)
    (release : HorizonTime H) (good money : Fin N) (hne : good ≠ money)
    (initial : query = 0 → (release : ℝ) = 0)
    (after : ∀ z ∈ cap, query ≠ 0 →
      lo z (query-1) = hi z (query-1) ∧
      hi z (query-1) + (E.supportHistory z).pause c = release)
    (qGuard : ∀ z ∈ cap,
      guardMod good * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z ⟨release,release.property.1⟩, hyphys z _⟩ good ∧
      guardMod money * transactionError H L entering ‖b‖ mode comparison ≤
        (E.supportHistory z).reads.guards c
          ⟨y z ⟨release,release.property.1⟩, hyphys z _⟩ money)
    (qOthers : ∀ z ∈ cap, ∀ j, j ≠ good → j ≠ money →
      (E.supportHistory z).reads.guards c
        ⟨y z ⟨release,release.property.1⟩, hyphys z _⟩ j +
        guardMod j * transactionError H L entering ‖b‖ mode comparison < 0)
    (fdet : J → Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) release)))
    (mean : ℝ) (hvariance : 0 < ∑ j, ‖fdet j‖ ^ 2)
    (read_at_release : ∀ z ∈ cap,
      (E.supportHistory z).reads.scores c
        ⟨y z ⟨release,release.property.1⟩, hyphys z _⟩ good -
      (E.supportHistory z).reads.scores c
        ⟨y z ⟨release,release.property.1⟩, hyphys z _⟩ money =
        deterministicReference E ⟨release,release.property.1⟩ mean fdet z) :
    (max 0 (normalCDF ((mean - (scoreMod good + scoreMod money) *
        transactionError H L entering ‖b‖ mode comparison) /
          Real.sqrt (∑ j, ‖fdet j‖ ^ 2)) -
            min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j))) ≤
      E.ground.μ.real {z | (E.supportRecord H c query z).2 = Sum.inl good} ∧
      E.ground.μ.real {z | (E.supportRecord H c query z).2 = Sum.inl good} ≤
        min 1 (normalCDF ((mean + (scoreMod good + scoreMod money) *
          transactionError H L entering ‖b‖ mode comparison) /
            Real.sqrt (∑ j, ‖fdet j‖ ^ 2)) +
              min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)))) ∧
    |E.ground.μ.real {z | (E.supportRecord H c query z).2 = Sum.inl good} -
      normalCDF (mean / Real.sqrt (∑ j, ‖fdet j‖ ^ 2))| ≤
      min 1 (min 1 (epsilon + ∑ j, bracketPrice (b j) (Q j)) +
        normalCDF (((scoreMod good + scoreMod money) *
          transactionError H L entering ‖b‖ mode comparison - mean) /
            Real.sqrt (∑ j, ‖fdet j‖ ^ 2)) -
        normalCDF ((-(scoreMod good + scoreMod money) *
          transactionError H L entering ‖b‖ mode comparison - mean) /
            Real.sqrt (∑ j, ‖fdet j‖ ^ 2))) := by
  have := E.ground.probability
  have hB : BrownianFiltration E.ground.μ E.ground.filtration E.ground.brownian :=
    E.bridge.brownian
  let R : ℝ≥0 := ⟨release,release.property.1⟩
  let X := deterministicReference E R mean fdet
  have hX : HasLaw X (gaussianReal mean (∑ j, ‖fdet j‖ ^ 2).toNNReal) E.ground.μ := by
    have hl := gaussianReal_const_add (itoVec_deterministic_hasLaw hB R fdet) mean
    change HasLaw (fun z ↦ mean +
      itoVec hB R (fun j ↦ deterministicLp R (fdet j)) z) _ _
    convert hl using 1
    simp only [zero_add]
    rfl
  obtain ⟨tube,htm,htc,htmass,htube⟩ := complete_native_tube E hH y hadapt g hg v defect f
    clearance b Q hL he hm hc hQ hb hpos cap hcapm hcap budget href hrefdriver hdefect
    hstart hmodes hmode hlip hclose
  let yr (z : Ω) : ℝ → PhysicalState N n T Λ :=
    fun t ↦ ⟨y z t.toNNReal,hyphys z _⟩
  let S (z : Ω) := ((E.supportHistory z).native H c)
  have he' : 0 ≤ transactionError H L entering ‖b‖ mode comparison := by
    unfold transactionError
    positivity
  have hpath (z : Ω) (hz : z ∈ tube) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) H) :
      ‖((E.supportHistory z).realPath t).val - (yr z t).val‖ ≤
        transactionError H L entering ‖b‖ mode comparison := by
    have hh := (htube z hz ⟨t,ht⟩).1
    change ‖((E.supportHistory z).realPath t).val - y z ⟨t,ht.1⟩‖ ≤ _ at hh
    change ‖((E.supportHistory z).realPath t).val - y z t.toNNReal‖ ≤ _
    rw [Real.toNNReal_of_nonneg ht.1]
    exact hh
  have hrelease (z : Ω) (hz : z ∈ tube) : (S z).release query = release := by
    by_cases hzero : query = 0
    · rw [hzero, (S z).initial_release, initial hzero]
    · have hk : query-1 < query := by omega
      obtain ⟨t,ht,hevent⟩ := reference_native_prefix (E.supportHistory z) H (yr z) c
        (query-1) guardMod scoreMod he' hgm hsm hclose (hpath z hz)
        (guardLip z (htc hz)) (scoreLip z (htc hz)) (lo z) (hi z) (winner z)
        (fun k h ↦ htimes z (htc hz) k (by omega))
        (fun k h ↦ hreleases z (htc hz) k (by omega))
        (fun k h ↦ before z (htc hz) k (by omega))
        (fun k h ↦ qualifies z (htc hz) k (by omega))
        (fun k h ↦ dominates z (htc hz) k (by omega)) (query-1) le_rfl
      have ha := after z (htc hz) hzero
      have ht' : t = hi z (query-1) := by linarith [ht.1,ht.2,ha.1]
      have hq : query-1+1 = query := by omega
      have hs := (S z).next_release (query-1) t (winner z (query-1)) hevent
      rw [hq, ht', ha.2] at hs
      exact hs
  have hgerr (z : Ω) (hz : z ∈ tube) (j : Fin N) :
      |(E.supportHistory z).reads.guards c ((E.supportHistory z).realPath release) j -
        (E.supportHistory z).reads.guards c (yr z release) j| ≤
          guardMod j * transactionError H L entering ‖b‖ mode comparison := by
    exact (guardLip z (htc hz) release release.property _
      ((hpath z hz release release.property).trans hclose.le) j).trans
      (mul_le_mul_of_nonneg_left (hpath z hz release release.property) (hgm j))
  have hserr (z : Ω) (hz : z ∈ tube) (j : Fin N) :
      |(E.supportHistory z).reads.scores c ((E.supportHistory z).realPath release) j -
        (E.supportHistory z).reads.scores c (yr z release) j| ≤
          scoreMod j * transactionError H L entering ‖b‖ mode comparison := by
    exact (scoreLip z (htc hz) release release.property _
      ((hpath z hz release release.property).trans hclose.le) j).trans
      (mul_le_mul_of_nonneg_left (hpath z hz release release.property) (hsm j))
  have hyr (z : Ω) : yr z release = ⟨y z ⟨release,release.property.1⟩,hyphys z _⟩ := by
    apply Subtype.ext
    change y z (release : ℝ).toNNReal = _
    rw [Real.toNNReal_of_nonneg release.property.1]
    rfl
  let guard := fun z t ↦ (E.supportHistory z).reads.guards c ((E.supportHistory z).realPath t)
  let score := fun z t ↦ (E.supportHistory z).reads.scores c ((E.supportHistory z).realPath t)
  have hqual (z : Ω) (hz : z ∈ tube) :
      0 ≤ guard z release good ∧ 0 ≤ guard z release money := by
    have h1 := (abs_le.mp (hgerr z hz good)).1
    have h2 := (abs_le.mp (hgerr z hz money)).1
    rw [hyr z] at h1 h2
    have h := qGuard z (htc hz)
    constructor <;> dsimp [guard] <;> linarith [h.1,h.2]
  have hoth (z : Ω) (hz : z ∈ tube) (j : Fin N) (hj : j ≠ good) (hmj : j ≠ money) :
      guard z release j < 0 := by
    have h1 := (abs_le.mp (hgerr z hz j)).2
    rw [hyr z] at h1
    have h2 := qOthers z (htc hz) j hj hmj
    dsimp [guard]
    linarith
  have hres (z : Ω) (hz : z ∈ tube) :
      (E.supportRecord H c query z).2 = Sum.inl good ↔
        ((S z).search query).event = some ((S z).release query,good) := by
    have hp := qualified_pair_partition ((S z).search query)
      (by rw [hrelease z hz]; exact release.property.2) good money
      (by rw [hrelease z hz]; exact (hqual z hz).1)
      (by rw [hrelease z hz]; exact (hqual z hz).2)
      (by rw [hrelease z hz]; exact hoth z hz)
    rw [E.support_record_eq H c query z]
    change (((S z).search query).event.elim (emptyActionSlot (Fin N))
      (fun p ↦ (p.1,Sum.inl p.2))).2 = Sum.inl good ↔ _
    rcases hp with hp | hp
    · simp only [hp, Option.elim_some]
    · simp [hp, hne.symm]
  have hreaderr (z : Ω) (hz : z ∈ tube) :
      |score z ((S z).release query) good - score z ((S z).release query) money - X z| ≤
        (scoreMod good + scoreMod money) *
          transactionError H L entering ‖b‖ mode comparison := by
    rw [hrelease z hz]
    have h1 := hserr z hz good
    have h2 := hserr z hz money
    rw [hyr z] at h1 h2
    have hread := read_at_release z (htc hz)
    change _ = X z at hread
    rw [← hread]
    have hmarg := abs_sub (score z release good -
      (E.supportHistory z).reads.scores c (yr z release) good)
      (score z release money - (E.supportHistory z).reads.scores c (yr z release) money)
    rw [hyr z] at hmarg
    have hh := hmarg.trans (add_le_add h1 h2)
    convert hh using 1
    · congr 1
      dsimp only [score]
      ring
    · ring
  have hh := native_gaussian_mark_error E.ground.μ X hX
    (ne_of_gt (Real.toNNReal_pos.mpr hvariance)) guard score
    (fun z ↦ (S z).release query) (fun _ ↦ (H : ℝ))
    (fun z ↦ (S z).search query) good money
    {z | (E.supportRecord H c query z).2 = Sum.inl good} tube htm
    (mul_nonneg (add_nonneg (hsm good) (hsm money)) he') htmass
    (fun z hz ↦ by rw [hrelease z hz]; exact release.property.2)
    (fun z hz ↦ by rw [hrelease z hz]; exact (hqual z hz).1)
    (fun z hz ↦ by rw [hrelease z hz]; exact (hqual z hz).2)
    (fun z hz ↦ by rw [hrelease z hz]; exact hoth z hz) hres hreaderr
  have hbound := native_gaussian_chance_bounds E.ground.μ X hX
    (ne_of_gt (Real.toNNReal_pos.mpr hvariance)) guard score
    (fun z ↦ (S z).release query) (fun _ ↦ (H : ℝ))
    (fun z ↦ (S z).search query) good money
    {z | (E.supportRecord H c query z).2 = Sum.inl good} tube htm
    htmass
    (fun z hz ↦ by rw [hrelease z hz]; exact release.property.2)
    (fun z hz ↦ by rw [hrelease z hz]; exact (hqual z hz).1)
    (fun z hz ↦ by rw [hrelease z hz]; exact (hqual z hz).2)
    (fun z hz ↦ by rw [hrelease z hz]; exact hoth z hz) hres hreaderr
  constructor
  · simpa only [Real.coe_toNNReal _ hvariance.le] using hbound
  · simpa only [Real.coe_toNNReal _ hvariance.le, neg_mul] using hh

end
end MindFormal.Transactions
