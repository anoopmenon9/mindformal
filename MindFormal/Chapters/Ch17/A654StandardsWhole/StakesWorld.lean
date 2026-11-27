import MindFormal.Tools.A654StandardsWhole.Affine
import MindFormal.Tools.A654StandardsWhole.Exits
import MindFormal.Chapters.Ch17.A640Standards.StakesDirections
import MindFormal.Chapters.Ch17.A640Standards.ConditionalCovariance
import MindFormal.Chapters.Ch17.A640Standards.Information

set_option linter.style.header false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A654StandardsWhole
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld FiniteDecision
open A640Standards
open scoped BigOperators NNReal ENNReal

/-- The complete positive - requirement branch, with its fixed priority.
The requirement signs are checked at the parameter being tested. -/
theorem affine_held_test {N : ℕ} (T b d : Fin N → ℝ) (i : Fin N)
    {ν H z : ℝ} (hν : 0 < ν) (hH : 0 ≤ H) (hb : ∀ j, 0 < b j - d j * z) :
    (∃ t ≤ H, FirstAt (fun j ↦ referenceActivity ν (T j) 0)
      (fun j ↦ b j - d j * z) t i) ↔
    0 ≤ (1 - Real.exp (-ν * H)) * T i - b i + d i * z ∧
    ∀ j, 0 < T j →
      0 ≤ b j * T i - b i * T j + z * (d i * T j - d j * T i) ∧
      (b j * T i - b i * T j + z * (d i * T j - d j * T i) = 0 → i ≤ j) := by
  rw [Choice.held_first_iff _ _ hν hH hb]
  have he (j) : (b j - d j * z) * T i-(b i - d i * z) * T j = b j * T i - b i * T j + z
      * (d i * T j - d j * T i) := by ring
  constructor
  · rintro ⟨hd, hp⟩
    refine ⟨?_, fun j hj ↦ ?_⟩
    · dsimp [referenceActivity] at hd; nlinarith
    · refine ⟨?_, fun hz ↦ (hp j hj).2 ?_⟩
      · linarith [(hp j hj).1, he j]
      · linarith [he j]
  · rintro ⟨hd, hp⟩
    refine ⟨?_, fun j hj ↦ ?_⟩
    · dsimp [referenceActivity]; nlinarith
    · refine ⟨?_, fun hz ↦ (hp j hj).2 ?_⟩
      · linarith [(hp j hj).1, he j]
      · linarith [he j]

/-- Inactive targets cannot cross a positive requirement. The intended
port is omitted from the rival constraints because its self-margin is zero. -/
def StakeRival {N : ℕ} (T : Fin N → ℝ) (i : Fin N) :=
  {j : Fin N // 0 < T j ∧ j ≠ i}

def stakeMarginA {N : ℕ} (T b : Fin N → ℝ) (i : Fin N) (ν H : ℝ) :
    Option (StakeRival T i) → ℝ
  | none => (1-Real.exp (-ν*H))*T i-b i
  | some j => b j.val*T i-b i*T j.val

def stakeMarginB {N : ℕ} (T d : Fin N → ℝ) (i : Fin N) :
    Option (StakeRival T i) → ℝ
  | none => d i
  | some j => d i*T j.val-d j.val*T i

def stakeStrict {N : ℕ} (T : Fin N → ℝ) (i : Fin N) :
    Option (StakeRival T i) → Bool
  | none => false
  | some j => decide (j.val < i)

/-- Fixed priority makes an earlier rival's margin strict. A later rival
and the deadline keep their weak endpoint conventions. -/
theorem affine_held_margins {N : ℕ} (T b d : Fin N → ℝ) (i : Fin N)
    {ν H z : ℝ} (hν : 0 < ν) (hH : 0 ≤ H) (hb : ∀ j, 0 < b j - d j * z) :
    (∃ t ≤ H, FirstAt (fun j ↦ referenceActivity ν (T j) 0)
      (fun j ↦ b j-d j*z) t i) ↔
    ∀ k, if stakeStrict T i k then
      0 < stakeMarginA T b i ν H k+stakeMarginB T d i k*z
    else 0 ≤ stakeMarginA T b i ν H k+stakeMarginB T d i k*z := by
  rw [affine_held_test T b d i hν hH hb]
  constructor
  · rintro ⟨hd,hp⟩ k
    cases k with
    | none => simpa [stakeStrict,stakeMarginA,stakeMarginB] using hd
    | some j =>
      have hj := hp j.val j.property.1
      by_cases hji : j.val < i
      · have hpos : 0 < b j.val*T i-b i*T j.val+
            z*(d i*T j.val-d j.val*T i) := by
          by_contra hn
          have he := hj.2 (le_antisymm (le_of_not_gt hn) hj.1)
          exact (not_le_of_gt hji) he
        simpa [stakeStrict,hji,stakeMarginA,stakeMarginB,mul_comm] using hpos
      · simpa [stakeStrict,hji,stakeMarginA,stakeMarginB,mul_comm] using hj.1
  · intro hm
    refine ⟨by simpa [stakeStrict,stakeMarginA,stakeMarginB] using hm none,?_⟩
    intro j hj
    by_cases hji : j=i
    · subst j
      simp
    · have hmargin := hm (some ⟨j,hj,hji⟩)
      by_cases hlt : j < i
      · have hpos : 0 < b j*T i-b i*T j+z*(d i*T j-d j*T i) := by
          simpa [stakeStrict,hlt,stakeMarginA,stakeMarginB,mul_comm] using hmargin
        exact ⟨hpos.le,fun he ↦ (ne_of_gt hpos he).elim⟩
      · refine ⟨?_,fun _ ↦ le_of_not_gt hlt⟩
        simpa [stakeStrict,hlt,stakeMarginA,stakeMarginB,mul_comm] using hmargin

/-- The first algebraic outward root is the actual deadline-and-all-rivals
exit when it lies strictly within the positive-requirement branch. At a
zero requirement or a new release these coefficients must be recomputed. -/
theorem affine_held_exit {N : ℕ} (T b d : Fin N → ℝ) (i : Fin N)
    {ν H : ℝ} (hν : 0 < ν) (hH : 0 ≤ H)
    (initial : ∀ k, 0 < stakeMarginA T b i ν H k)
    {c R : ℝ≥0} (hcR : c < R)
    (valid : ∀ z : ℝ≥0, z < R → ∀ j, 0 < b j-d j*(z : ℝ))
    (root : (⨅ k, affineRoot (stakeMarginA T b i ν H k)
      (stakeMarginB T d i k)) = (c : ℝ≥0∞)) :
    FirstExit.outward (fun z ↦ ∃ t ≤ H,
      FirstAt (fun j ↦ referenceActivity ν (T j) 0)
        (fun j ↦ b j-d j*(z : ℝ)) t i) = (c : ℝ≥0∞) := by
  apply exit_local hcR
    (fun z _ hz ↦ (affine_held_margins T b d i hν hH (valid z hz)).symm)
  exact (affine_family_exit (stakeMarginA T b i ν H)
    (stakeMarginB T d i) (stakeStrict T i) initial).trans root

/-- Reward changes pass through the entire III residual, every kind and
horizon, and the surprise - dependent gain of BOTH II writers. -/
def PrimaryWriters {C T Λ : Type*} [Fintype C] [Fintype Λ] {n : ℕ}
    (d : MindDriftData C n T Λ) (k : (C → ℝ) → Fin n → ℝ)
    (u q : C → ℝ) (s : MindState C n T Λ) : Prop :=
    let d' := {d with reward := fun u b ↦ d.reward u b + k u b}
    (∀ a b, assembledResidual d' u s a b = assembledResidual d u s a b + k u b) ∧
    (∀ i b a, assembledDrift d' u q s (.inr (.inr (.inl (i, b, a))))-
      assembledDrift d u q s (.inr (.inr (.inl (i, b, a)))) = d.presence (mindTrace s i)
      * d.η b * (d.response (fun b ↦ assembledResidual d u s a b + k u b) b-
          d.response (assembledResidual d u s a) b)) ∧
    (∀ i j, assembledDrift d' u q s (.inl (i, j))-
      assembledDrift d u q s (.inl (i, j)) = ((1 - d.β) * d.presence (mindTrace s j)
      * (d.drive (u i) (q i) (mindValue s i)-
            ∑ l, mindRelation s i l * mindActivity s l) + d.β * mindActivity s i
      * (d.presence (mindTrace s j)-mindRelation s i j)) *
        (d.gain (fun a b ↦ |assembledResidual d u s a b + k u b|)-
        d.gain (fun a b ↦ |assembledResidual d u s a b|)))

theorem primary_stakes_coefficients {C T Λ : Type*} [Fintype C] [Fintype Λ] {n : ℕ}
    (d : MindDriftData C n T Λ) (k : (C → ℝ) → Fin n → ℝ)
    (u q : C → ℝ) (s : MindState C n T Λ) : PrimaryWriters d k u q s := by
  unfold PrimaryWriters
  dsimp only
  have hr (a b) : assembledResidual
      {d with reward := fun u b ↦ d.reward u b + k u b} u s a b = assembledResidual d u s a b
      + k u b := by
    simp only [assembledResidual, assembledPresenceRate]; ring
  refine ⟨hr, ?_, ?_⟩
  · intro i b a
    simp only [assembledDrift, Sum.elim_inr, Sum.elim_inl, hr]
    have hf : assembledResidual {d with reward := fun u b ↦ d.reward u b + k u b} u s a =
        (fun b ↦ assembledResidual d u s a b + k u b) := funext (hr a)
    rw [hf]; ring
  · intro i j
    simp only [assembledDrift, Sum.elim_inl, hr]
    ring

/-- Signed target sensitivity includes the own support, every other
support and offset. Positive and negative directions both occur already
in its numerator; no sign follows from a stakes label alone. -/
def TargetDirections : Prop :=
  (∀ {z other g : ℝ → ℝ} {dz dr dg t : ℝ},
    HasDerivAt z dz t → HasDerivAt other dr t → HasDerivAt g dg t →
    z t + other t ≠ 0 → 0 < z t/(z t + other t)-g t →
    HasDerivAt (fun s ↦ max (z s/(z s + other s)-g s) 0)
      ((other t * dz - z t * dr)/(z t + other t)^2 - dg) t) ∧
  (0 < (1 * 1 - 1 * 0)/(1 + 1 : ℝ)^2 ∧ (1 * 0 - 1 * 1)/(1 + 1 : ℝ)^2 < 0)

private theorem target_directions : TargetDirections :=
  ⟨fun hz hr hg hp hi ↦ result_native_target_direction_19_63_5_L641 hz hr hg hp hi,
    by norm_num⟩

/-- These are separately named noise - free, perfectly tracking ramp
comparisons. Probability validity is checked on the finite ramp, and an
outward failure is asserted there only when it is long enough. -/
def RampTests : Prop :=
  (∀ {ν : ℝ}, 0 < ν → ∀ p u t, 0 ≤ t →
    expConv ν p (fun s ↦ p + u * s) t-(p + u * t) = -u/ν * (1 - Real.exp (-ν * t))) ∧
  (∀ {ν u : ℝ}, 0 < ν → u ≠ 0 → ∀ p,
    FirstExit.outward (fun t ↦ expConv ν p (fun s ↦ p + u * s) t = p + u * t) = 0) ∧
  (∀ {ν ε u : ℝ}, 0 < ν → 0 < ε → ν * ε < |u| →
    let boundary := -Real.log (1 - ν * ε/|u|)/ν
    0 < boundary ∧ |-u/ν * (1 - Real.exp (-ν * boundary))| = ε ∧
    (∀ t, 0 ≤ t → (|-u/ν * (1 - Real.exp (-ν * t))| ≤ ε ↔ t ≤ boundary)) ∧
    FirstExit.outward (fun t ↦ |-u/ν * (1 - Real.exp (-ν
      * (t : ℝ)))| ≤ ε) = ENNReal.ofReal boundary ∧
    (∀ H p, boundary < H → (∀ t ∈ Icc (0 : ℝ) H, p + u * t ∈ Icc 0 1) →
      ∃ t ∈ Icc (0 : ℝ) H, p + u * t ∈ Icc 0 1 ∧
        ε < |expConv ν p (fun s ↦ p + u * s) t-(p + u * t)|)) ∧
  (∀ {ν ε u t : ℝ}, 0 < ν → 0 < ε → 0 ≤ t → |u| ≤ ν * ε →
    |-u/ν * (1 - Real.exp (-ν * t))| < ε) ∧
  (∀ {b : ℝ}, 0 < b → |b - b| < |b| ∧ |b-(-b)| > |b|)

private theorem ramp_tests : RampTests := by
  refine ⟨fun hν p u t ht ↦ StakesRamp.ramp_error hν ht p u,
    fun hν hu p ↦ result_exact_ramp_exit_19_63_5_L641 hν hu p, ?_,
    fun hν hε ht hs ↦ result_ramp_no_boundary_19_63_5_L641 hν hε ht hs,
    fun hb ↦ StakesRamp.bias_directions hb⟩
  intro ν ε u hν hε hu
  dsimp only
  have hb := StakesRamp.ramp_boundary hν hε hu
  refine ⟨hb.1, hb.2, fun t ht ↦ result_ramp_interval_19_63_5_L641 hν hε hu ht, ?_, ?_⟩
  · rw [result_ramp_outward_19_63_5_L641 hν hε hu, ENNReal.ofReal]
    congr 1
    exact (Real.toNNReal_of_nonneg hb.1.le).symm
  · intro H p hH valid
    let t := (-Real.log (1 - ν * ε/|u|)/ν + H)/2
    have ht : t ∈ Icc (0 : ℝ) H := by constructor <;> dsimp [t] <;> linarith [hb.1]
    refine ⟨t, ht, valid t ht, ?_⟩
    rw [StakesRamp.ramp_error hν ht.1]
    exact lt_of_not_ge (fun he ↦ (not_le_of_gt (by dsimp [t]; linarith :
      -Real.log (1 - ν * ε/|u|)/ν < t))
      ((result_ramp_interval_19_63_5_L641 hν hε hu ht.1).mp he))

/-- Scaling the game requires one positive scalar and the same joint
law. Read/error calibration must be transported by that scalar too. -/
theorem scaling_transport {A : Type*} [Fintype A] {C : A → Type*}
    [∀ i, Fintype (C i)] (S : MenuGames.Law A C)
    (u : A → ((i : A) → C i) → ℝ) {c : ℝ} (hc : 0 < c) :
    (S.Nash (fun i s ↦ c * u i s) ↔ S.Nash u) ∧
    (∀ x y χ α : ℝ, (c * x)/(c * χ) = x/χ ∧ (c * α ≤ c * x ↔ α ≤ x) ∧
      |c * x - c * y| = c * |x - y|) ∧
    ∀ {Y : Type*} (v : Y → ℝ) (y : Y),
      (∀ z, c*v z ≤ c*v y) ↔ ∀ z, v z ≤ v y := by
  refine ⟨result_scaled_best_responses_19_63_5_L641 S u hc, ?_, ?_⟩
  · intro x y χ α
    refine ⟨by simp [mul_div_mul_left _ _ hc.ne'], mul_le_mul_iff_right₀ hc, ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hc]
  · intro Y v y
    exact forall_congr' (fun _ ↦ mul_le_mul_iff_right₀ hc)

/-- The seed law is a law of preparations. This construction keeps
the native coefficients, future loading and actual - act return rule fixed. -/
def releaseResponse {Ω : Type*} [MeasurableSpace Ω]
    (records : Ω → Bool → FiniteActionHistory (Fin 4)) (ω : Ω) (a : Bool) : Bool :=
  decide (((records ω a).val 0).2 = Sum.inl 0)

def couplingClip (z : ℝ≥0) : ℝ := min (z : ℝ) 1

private theorem couplingClip_mem (z : ℝ≥0) : couplingClip z ∈ Icc 0 1 :=
  ⟨le_min z.property (by norm_num), min_le_right _ _⟩

theorem coupling_product_exit {p : ℝ} (hp : p ∈ Ioo 0 1) :
    FirstExit.outward (fun z ↦ ∀ s,
      BinaryCoupling.joint p (couplingClip z) s = BinaryCoupling.independent p s) = 0 := by
  apply FirstExit.immediate
  intro δ hδ
  refine ⟨δ/2, half_pos hδ, half_lt_self hδ, ?_⟩
  rw [BinaryCoupling.product_iff hp]
  exact ne_of_gt (lt_min (show (0 : ℝ) < (δ/2 : ℝ≥0) from half_pos hδ) (by norm_num))

theorem coupling_tolerance_exit {p d : ℝ} (hp : p ∈ Ioo 0 1)
    (hd : 0 ≤ d) (hsmall : d < 2 * p * (1 - p)) :
    FirstExit.outward (fun z ↦
      MarkError.tv (BinaryCoupling.joint p (couplingClip z)) (BinaryCoupling.independent p) ≤ d) =
        ENNReal.ofReal (d/(2 * p * (1 - p))) := by
  have hc : 0 < 2 * p * (1 - p) := by positivity [hp.1, sub_pos.mpr hp.2]
  have hr : 0 ≤ d/(2 * p * (1 - p)) := div_nonneg hd hc.le
  have hr1 : d/(2 * p * (1 - p)) < 1 := (div_lt_one hc).mpr hsmall
  have he : ENNReal.ofReal (d/(2 * p * (1 - p))) = (↑(NNReal.mk (d/(2 * p * (1
      - p))) hr) : ℝ≥0∞) := by
    rw [ENNReal.ofReal]
    congr 1
    exact Real.toNNReal_of_nonneg hr
  rw [he]
  apply FirstExit.cutoff
  intro z _
  rw [BinaryCoupling.tolerance hp (couplingClip_mem z).1]
  change min (z : ℝ) 1 ≤ d/(2 * p * (1 - p)) ↔ (z : ℝ) ≤ d/(2 * p * (1 - p))
  rw [min_le_iff]
  exact or_iff_left (not_le_of_gt hr1)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} [ℱ.IsRightContinuous]
  {B : Unit → ℝ≥0 → Ω → ℝ}

/-- Remaining separately quantified source holds. These are conclusions,
not fields accepted from a native trajectory or from a desired verdict. -/
def StakesRules (hB : BrownianFiltration μ ℱ B) : Prop :=
  (∀ {N : ℕ} (T b d : Fin N → ℝ) (i : Fin N) {ν H z : ℝ},
    0 < ν → 0 ≤ H → (∀ j, 0 < b j - d j * z) →
    ((∃ t ≤ H, FirstAt (fun j ↦ referenceActivity ν (T j) 0)
      (fun j ↦ b j - d j * z) t i) ↔
    0 ≤ (1-Real.exp (-ν * H)) * T i - b i + d i * z ∧
    ∀ j, 0 < T j → 0 ≤ b j * T i - b i * T j + z * (d i * T j - d j * T i) ∧
      (b j * T i - b i * T j + z * (d i * T j - d j * T i) = 0 → i ≤ j))) ∧
  (∀ {N : ℕ} (T b d : Fin N → ℝ) (i : Fin N) {ν H : ℝ},
    0 < ν → 0 ≤ H → (∀ k, 0 < stakeMarginA T b i ν H k) →
    ∀ {c R : ℝ≥0}, c < R →
    (∀ z : ℝ≥0, z < R → ∀ j, 0 < b j-d j*(z : ℝ)) →
    (⨅ k, affineRoot (stakeMarginA T b i ν H k) (stakeMarginB T d i k)) = (c : ℝ≥0∞) →
    FirstExit.outward (fun z ↦ ∃ t ≤ H,
      FirstAt (fun j ↦ referenceActivity ν (T j) 0)
        (fun j ↦ b j-d j*(z : ℝ)) t i) = (c : ℝ≥0∞)) ∧
  (∀ {C T Λ : Type*} [Fintype C] [Fintype Λ] {n : ℕ}
    (d : MindDriftData C n T Λ) (k : (C → ℝ) → Fin n → ℝ)
    (u q : C → ℝ) (s : MindState C n T Λ), PrimaryWriters d k u q s) ∧
  (∀ {A : Type*} [Fintype A] {C : A → Type*} [∀ i, Fintype (C i)]
    (S : MenuGames.Law A C) (u : A → ((i : A) → C i) → ℝ) {c : ℝ}, 0 < c →
    (S.Nash (fun i s ↦ c * u i s) ↔ S.Nash u) ∧
      (∀ x y χ α : ℝ, (c * x)/(c * χ) = x/χ ∧ (c * α ≤ c * x ↔ α ≤ x) ∧ |c * x-c * y| = c
      * |x-y|) ∧
      ∀ {Y : Type*} (v : Y → ℝ) (y : Y),
        (∀ z, c*v z ≤ c*v y) ↔ ∀ z, v z ≤ v y) ∧
  (∀ {X : Type*} [MeasurableSpace X]
    (E₀ E₁ : CompleteExperiment (A := Bool) (N := fun _ ↦ 4) (n := fun _ ↦ 2)
      (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) hB)
    (p₀ p₁ : NativeRows.EncounterProtocol (Ω := Ω) (A := Bool)
      (N := fun _ ↦ 4) (n := fun _ ↦ 2) (V := fun _ ↦ Unit) (Λ := fun _ ↦ Unit) (X := X))
    (π₀ π₁ : Measure X) [IsProbabilityMeasure π₀] [IsProbabilityMeasure π₁]
    (decision : Set (OfferRecord Bool (fun _ ↦ 4) (fun _ ↦ 2)
      (fun _ ↦ Unit) (fun _ ↦ Unit) Unit)), MeasurableSet decision →
      1-Page.totalVariation (p₀.kernel E₀ ∘ₘ π₀) (p₁.kernel E₁ ∘ₘ π₁) ≤
        (p₀.kernel E₀ ∘ₘ π₀).real decision + (p₁.kernel E₁ ∘ₘ π₁).real decisionᶜ) ∧
  (let mass := ∑ s : Bool × Bool, if s.1 then BinaryCoupling.independent (1/2) s else 0
   mass = (1/2 : ℝ) ∧ ∀ a : Bool,
     MarkError.push (fun s : Bool × Bool ↦
       if s.1 then BinaryCoupling.independent (1/2) s/mass else 0) Prod.fst a = if a then 1 else 0)

omit [ℱ.IsRightContinuous] in
private theorem stakes_rules (hB : BrownianFiltration μ ℱ B) : StakesRules hB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N T b d i ν H z hν hH hb
    exact affine_held_test T b d i hν hH hb
  · intro N T b d i ν H hν hH initial c R hcR valid root
    exact affine_held_exit T b d i hν hH initial hcR valid root
  · intro C T Λ _ _ n d k u q s
    exact primary_stakes_coefficients d k u q s
  · intro A _ C _ S u c hc
    exact scaling_transport S u hc
  · intro X _ E₀ E₁ p₀ p₁ π₀ π₁ _ _ decision hd
    exact result_19_22_72_L641 E₀ E₁ p₀ p₁ π₀ π₁ decision hd
  · constructor
    · norm_num [BinaryCoupling.independent, BinaryCoupling.marginal, Fintype.sum_prod_type]
    · intro a
      cases a <;> norm_num [MarkError.push, BinaryCoupling.independent,
        BinaryCoupling.marginal, Fintype.sum_prod_type]

/-- SM3.5--9: one complete stakes/world/coupling result. Affine roots
apply on their positive - requirement branches; all rivals, fixed priority
and deadlines are identified by the held - test equivalence. A qualified
release is separately constructed below, rather than extrapolating those
roots past a branch change. The actual complete release law, marginals,
dependence, product/tolerance exits and fixed matching countercase are
connected. Ramp, covariance and controlled - record holds remain explicit;
no learning, stationary limit or mean - zero innovation is inferred. -/
@[clause "19.63" 5]
theorem result_19_63_5_L655
    {ε p z : ℝ} (hε : 0 < ε) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hp : ρ.real (Ioi 0) = p) (hpint : p ∈ Ioo 0 1) (hz : z ∈ Icc 0 1)
    (Z : Bool → Ω → ℝ) (hZ : ∀ a, StronglyMeasurable[ℱ 0] (Z a))
    (seedLaw : HasLaw (fun ω ↦ (Z false ω, Z true ω)) (PreparedLaw.mixture ρ z) μ)
    (hprep : ∀ᵐ ω ∂μ, ∀ a, |Z a ω| < 1 ∧ Z a ω ≠ 0)
    (hB : BrownianFiltration μ ℱ B)
    (hnull : ∀ s : Set Ω, μ s = 0 → MeasurableSet[ℱ 0] s) :
    RampTests ∧ TargetDirections ∧
    (∀ {K : Type*} (a b : K → ℝ) (strict : K → Bool), (∀ k, 0 < a k) →
      FirstExit.outward (fun z ↦ ∀ k,
        if strict k then 0 < a k + b k * (z : ℝ) else 0 ≤ a k + b k * (z : ℝ))=
          ⨅ k, affineRoot (a k) (b k)) ∧
    (∃ (r : PrimitiveGroup.NativeContinuation (PreparedRelease.group hε Z hZ) hB)
      (L : r.Regulator),
      (∀ᵐ ω ∂μ, ∀ a, (L.observed.records 1 ω a false).val.val 0 =
        (0, Sum.inl (PreparedRelease.winner (Z a ω)))) ∧
      let actual := fun s : Bool × Bool ↦ μ.real {ω |
        (decide (((L.observed.records 1 ω false false).val.val 0).2 = Sum.inl (0 : Fin 4)),
         decide (((L.observed.records 1 ω true false).val.val 0).2 = Sum.inl (0 : Fin 4))) = s}
      (∀ s, actual s = (1 - z) * BinaryCoupling.independent p s + z * BinaryCoupling.diagonal p s) ∧
      (∀ a, MarkError.push actual Prod.fst a = BinaryCoupling.marginal p a ∧
        MarkError.push actual Prod.snd a = BinaryCoupling.marginal p a) ∧
      MarkError.tv actual (BinaryCoupling.independent p) = 2 * z * p * (1 - p) ∧
      ((∀ s, actual s = BinaryCoupling.independent p s) ↔ z = 0) ∧
      (∀ d, MarkError.tv actual (BinaryCoupling.independent p) ≤ d ↔ z ≤ d/(2 * p * (1 - p)))) ∧
    (∀ s : Set ℝ, MeasurableSet s →
      μ.real {ω | Z false ω ∈ s}=ρ.real s ∧ μ.real {ω | Z true ω ∈ s}=ρ.real s) ∧
    FirstExit.outward (fun z ↦ ∀ s,
      BinaryCoupling.joint p (couplingClip z) s = BinaryCoupling.independent p s) = 0 ∧
    (∀ d, 0 ≤ d → d < 2 * p * (1 - p) →
      FirstExit.outward (fun z ↦
        MarkError.tv (BinaryCoupling.joint p (couplingClip z))
          (BinaryCoupling.independent p) ≤ d) = ENNReal.ofReal (d/(2 * p * (1 - p)))) ∧
    (∀ z, 0 < z →
      (∀ a : Bool, ∑ b : Bool, BinaryCoupling.marginal (1/2) b
      * (if a = b then (1 : ℝ) else 0) = 1/2) ∧
      (Finset.univ.sup' Finset.univ_nonempty (fun _ : Bool ↦ (1/2 : ℝ))-
        mean (BinaryCoupling.marginal (1/2)) (fun _ ↦ (1/2 : ℝ)) = 0) ∧
      ¬(∀ s, BinaryCoupling.joint (1/2) z s = BinaryCoupling.independent (1/2) s) ∧
      MarkError.tv (BinaryCoupling.joint (1/2) z) (BinaryCoupling.independent (1/2)) = z/2) ∧
    (∀ (m : MeasurableSpace Ω), m ≤ mΩ → ∀ s t : Set Ω,
      MeasurableSet[mΩ] s → MeasurableSet[mΩ] t →
      (μ[(s∩t).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
        fun ω ↦ μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω * μ[t.indicator (fun _ ↦ (1 : ℝ)) | m] ω) →
      μ.real (s∩t)-μ.real s * μ.real t=
        ∫ ω, (μ[s.indicator (fun _ ↦ (1 : ℝ)) | m] ω - μ.real s)
      * (μ[t.indicator (fun _ ↦ (1 : ℝ)) | m] ω - μ.real t) ∂μ) ∧ StakesRules hB := by
  obtain ⟨r, L, hr, hlaw⟩ := PreparedRelease.result_native_coupling_19_63_5_L641
    hε ρ hp hz Z hZ seedLaw hprep hB hnull
  refine ⟨ramp_tests, target_directions, fun a b strict ha ↦ affine_family_exit a b strict ha,
    ⟨r, L, hr, ?_⟩, ?_, coupling_product_exit hpint,
    fun d hd hs ↦ coupling_tolerance_exit hpint hd hs,
    fun z hz ↦ result_fair_matching_19_63_5_L641 hz,
    fun m hm s t hs ht hi ↦
      @result_conditional_covariance_19_63_5_L641 Ω mΩ μ ‹IsProbabilityMeasure μ›
        m hm s t hs ht hi, stakes_rules hB⟩
  · dsimp only
    have hf (s : Bool × Bool) : μ.real {ω |
        (decide (((L.observed.records 1 ω false false).val.val 0).2 = Sum.inl (0 : Fin 4)),
         decide (((L.observed.records 1 ω true false).val.val 0).2 = Sum.inl (0 : Fin 4))) = s}=
        BinaryCoupling.joint p z s := hlaw s.1 s.2
    simp_rw [hf]
    exact ⟨fun _ ↦ rfl, BinaryCoupling.marginals p z,
      BinaryCoupling.defect ⟨hpint.1.le, hpint.2.le⟩ hz.1,
      BinaryCoupling.product_iff hpint,
      fun _ ↦ BinaryCoupling.tolerance hpint hz.1⟩
  · intro s hs
    have hf := seedLaw.measureReal_eq (hs.preimage measurable_fst)
    have ht := seedLaw.measureReal_eq (hs.preimage measurable_snd)
    exact ⟨hf.trans (PreparedLaw.marginals ρ hz s hs).1,
      ht.trans (PreparedLaw.marginals ρ hz s hs).2⟩

end
end MindFormal.A654StandardsWhole
