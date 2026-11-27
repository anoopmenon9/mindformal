import MindFormal.Chapters.Ch15.ContractCompletion.HeldBounds
import MindFormal.Example.ContractCompletion.Counterpair

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false
set_option backward.isDefEq.respectTransparency false

/-! Complete clause binders for L494. These are conjunctions of the source
conclusions, not fields postulating an event or a winner. Reference conditions
are separated from arbitrary-state coefficient certificates, whose event is
constructed by the original solver. -/
namespace MindFormal.ContractCompletion
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {N n : ℕ} {T Λ J : Type*}
  [Fintype T] [Fintype Λ] [Fintype J]

def EntryLaw : Prop := ∀ J₀ P₀ w load α g z : ℝ,
  J₀ < (g+α)*P₀ → 0 ≤ z →
    ((g+α)*(P₀+load*z) ≤ J₀+w*z ↔
      (g+α)*load < w ∧ ((g+α)*P₀-J₀)/(w-(g+α)*load) ≤ z)

def ClippingLaw (a d P g : ℝ) : Prop :=
  (g ≤ a/P → g ≤ d/P → max (a/P-g) 0-max (d/P-g) 0 = (a-d)/P) ∧
  (g ≤ a/P → d/P ≤ g → max (a/P-g) 0-max (d/P-g) 0 = a/P-g) ∧
  (a/P ≤ g → g ≤ d/P → max (a/P-g) 0-max (d/P-g) 0 = -(d/P-g)) ∧
  (a/P ≤ g → d/P ≤ g → max (a/P-g) 0-max (d/P-g) 0 = 0)

def SelectionLaw (E : StateExperiment Ω N n T Λ J) : Prop :=
  ∀ (ω : Ω) (H : ℝ≥0) (k : ℕ) (r : ℝ) (w : Fin N),
    ((E.supportHistory ω).native H false).release k = r → r ≤ H →
    (E.supportRecord H false k ω = (r,Sum.inl w) ↔
      E.mind.reads.outputs w = true ∧
      E.mind.reads.actionBar ≤ (E.supportHistory ω).reads.scores false
        ((E.supportHistory ω).realPath r) w ∧
      (∀ j, E.mind.reads.outputs j = true →
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) j ≤
          (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) w) ∧
      (∀ j, E.mind.reads.outputs j = true →
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) j =
          (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath r) w → w ≤ j))

structure CountCompletion (E : StateExperiment Ω N n T Λ J) : Prop where
  algebra : ∀ F : AffineSupportFamily E, ∀ A B : ℝ, F.CountLaws A B
  reference : ∀ (F : AffineSupportFamily E) (read : AffineOutput E) (H xa xd : ℝ),
    0 ≤ H → 0 ≤ xa → 0 ≤ xd → ∀ va vd : Fin n → T → ℝ, ∀ k : ℕ, k ≤ F.cap →
    physicalReadReal E.mind.reads.output
        (referenceActivity E.mind.activity.ν (F.target k F.accept) xa H) va-
      physicalReadReal E.mind.reads.output
        (referenceActivity E.mind.activity.ν (F.target k F.refuse) xd H) vd =
      ContractCount.comparison (F.A read H xa xd va vd) (F.B read H) F.d₀ F.d₁ F.P F.L k
  unit_B : ∀ (F : AffineSupportFamily E) (read : AffineOutput E), read.activity=1 →
    ∀ H : ℝ, 0 < H → 0 < F.B read H
  entry : EntryLaw
  clipped : ∀ (F : AffineSupportFamily E) (k : ℕ), k ≤ F.cap →
    ClippingLaw (F.support k F.accept) (F.support k F.refuse)
      (F.P+(k:ℝ)*F.L) E.mind.activity.g
  native : SelectionLaw E

theorem count_completion (E : StateExperiment Ω N n T Λ J) : CountCompletion E where
  algebra := fun F ↦ F.count_laws
  reference := fun F ↦ F.reference_difference
  unit_B := fun F ↦ F.unit_B_positive
  entry := fun _ _ _ _ _ _ _ ↦ ContractSupport.associate_entry
  clipped := fun F k hk ↦ F.clipped_branches k hk
  native := fun ω _ k r w ↦ qualified_release_iff ω k r w

variable {E : StateExperiment Ω N n T Λ J} {H : ℝ≥0} {B : OwnBox E H}
  {C : LoadComparison B}

/-- All qualifications and release brackets are primitive comparison tests.
The prefix certifies the entire earlier search history, not just its last slot. -/
structure QualifiedComparison (R : OutputComparison C) (K : ℕ) (P : OutputPrefix R K) where
  (accept refuse : Fin N)
  distinct : accept ≠ refuse
  accept_output : E.mind.reads.outputs accept = true
  refuse_output : E.mind.reads.outputs refuse = true
  Dbar : Ω → ℝ
  measurable : Measurable Dbar
  E_D : ℝ
  range : ∀ ω ∈ B.stream, ∀ r ∈
    Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
      (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K), r ∈ Icc (0:ℝ) H
  matched : ∀ ω ∈ B.stream, ∀ r ∈
    Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
      (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
    Dbar ω = R.score r accept-R.score r refuse
  error : ∀ ω ∈ B.stream, ∀ r ∈
    Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
      (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
    R.error r accept+R.error r refuse ≤ E_D
  qualifies : ∀ ω ∈ B.stream, ∀ r ∈
    Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
      (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
    E.mind.reads.actionBar ≤ max (R.score r accept-R.error r accept)
      (R.score r refuse-R.error r refuse)
  rivals : ∀ ω ∈ B.stream, ∀ r ∈
    Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
      (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
    ∀ j, j ≠ accept → j ≠ refuse → E.mind.reads.outputs j = true →
      R.score r j+R.error r j < max (R.score r accept-R.error r accept)
        (R.score r refuse-R.error r refuse)

def NativeSignLaw (R : OutputComparison C) (K : ℕ) (P : OutputPrefix R K)
    (Q : QualifiedComparison R K P) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
    1-B.errorProbability ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,
      let r := ((E.supportHistory ω).native H false).release K
      (Q.E_D < Q.Dbar ω → E.supportRecord H false K ω = (r,Sum.inl Q.accept)) ∧
      (Q.Dbar ω < -Q.E_D → E.supportRecord H false K ω = (r,Sum.inl Q.refuse))

/-- Both signs transfer on the constructed full-state event. Qualification
and every other output are checked before applying V's priority rule. -/
theorem QualifiedComparison.signs {R : OutputComparison C} {K : ℕ}
    {P : OutputPrefix R K} (Q : QualifiedComparison R K P) (hH : H ≤ E.horizon) :
    NativeSignLaw R K P Q := by
  obtain ⟨good,hgm,hsub,hmass,he⟩ := R.event hH
  refine ⟨good,hgm,hsub,hmass,?_⟩
  intro ω hω
  let r := ((E.supportHistory ω).native H false).release K
  let score := fun i ↦ (E.supportHistory ω).reads.scores false
    ((E.supportHistory ω).realPath r) i
  have hr := P.release_bounds ω (hsub hω) (he ω hω)
  have ht := Q.range ω (hsub hω) r hr
  have herr := he ω hω r ht
  have hmatch := Q.matched ω (hsub hω) r hr
  have hbill := Q.error ω (hsub hω) r hr
  have hq := Q.qualifies ω (hsub hω) r hr
  have hqual (w : Fin N) (hmax : max
      (R.score r Q.accept-R.error r Q.accept) (R.score r Q.refuse-R.error r Q.refuse) ≤ score w) :
      E.mind.reads.actionBar ≤ score w := hq.trans hmax
  have hother (j : Fin N) (ha : j ≠ Q.accept) (hd : j ≠ Q.refuse)
      (hj : E.mind.reads.outputs j = true) : score j < max
        (R.score r Q.accept-R.error r Q.accept) (R.score r Q.refuse-R.error r Q.refuse) := by
    have hrv := Q.rivals ω (hsub hω) r hr j ha hd hj
    linarith [(abs_le.mp (herr j)).2]
  have win (w : Fin N) (hw : E.mind.reads.outputs w = true)
      (hq : E.mind.reads.actionBar ≤ score w)
      (hlead : ∀ j, j ≠ w → E.mind.reads.outputs j = true → score j < score w) :
      E.supportRecord H false K ω = (r,Sum.inl w) := by
    apply (qualified_release_iff ω K r w rfl ht.2).mpr
    refine ⟨hw,hq,?_,?_⟩
    · intro j hj
      by_cases h : j=w
      · subst j; exact le_rfl
      · exact (hlead j h hj).le
    · intro j hj heq
      by_cases h : j=w
      · subst j; exact le_rfl
      · exact False.elim ((ne_of_lt (hlead j h hj)) heq)
  constructor
  · intro hpos
    have hlead : score Q.refuse < score Q.accept := by
      linarith [(abs_le.mp (herr Q.accept)).1,(abs_le.mp (herr Q.refuse)).2]
    have hmax : max (R.score r Q.accept-R.error r Q.accept)
        (R.score r Q.refuse-R.error r Q.refuse) ≤ score Q.accept := by
      apply max_le <;> linarith [(abs_le.mp (herr Q.accept)).1,(abs_le.mp (herr Q.refuse)).1]
    apply win Q.accept Q.accept_output (hqual _ hmax)
    intro j hja hj
    by_cases hjd : j=Q.refuse
    · subst j; exact hlead
    · exact (hother j hja hjd hj).trans_le hmax
  · intro hneg
    have hlead : score Q.accept < score Q.refuse := by
      linarith [(abs_le.mp (herr Q.accept)).2,(abs_le.mp (herr Q.refuse)).1]
    have hmax : max (R.score r Q.accept-R.error r Q.accept)
        (R.score r Q.refuse-R.error r Q.refuse) ≤ score Q.refuse := by
      apply max_le <;> linarith [(abs_le.mp (herr Q.accept)).1,(abs_le.mp (herr Q.refuse)).1]
    apply win Q.refuse Q.refuse_output (hqual _ hmax)
    intro j hjd hj
    by_cases hja : j=Q.accept
    · subst j; exact hlead
    · exact (hother j hja hjd hj).trans_le hmax

def NativeProbabilityLaw (R : OutputComparison C) (K : ℕ) (P : OutputPrefix R K)
    (Q : QualifiedComparison R K P) : Prop :=
  max 0 (E.ground.μ.real {ω | Q.E_D < Q.Dbar ω}-B.errorProbability) ≤
      E.ground.μ.real {ω | (E.supportRecord H false K ω).2 = Sum.inl Q.accept} ∧
    E.ground.μ.real {ω | (E.supportRecord H false K ω).2 = Sum.inl Q.accept} ≤
      min 1 (E.ground.μ.real {ω | -Q.E_D ≤ Q.Dbar ω}+B.errorProbability)

def ReflectedBoundLaw (D : HeldBounds B) : Prop :=
  ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
    1-B.errorProbability ≤ E.ground.μ.real good ∧
    ∀ ω ∈ good, (∀ t ∈ Icc (0:ℝ) H, ∀ i,
      |(E.supportHistory ω).x t i-D.reference t i| ≤ D.Eₓ i) ∧
    (∀ t ∈ Icc (0:ℝ) H,
      |((E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) D.accept-
        (E.supportHistory ω).reads.scores false ((E.supportHistory ω).realPath t) D.refuse)-
          D.Dbar t| ≤ D.E_D)

/-- Release/qualification/rival tests for the reflected comparison itself.
No sum of unrelated C2 score errors is substituted for the printed E_D. -/
structure ReflectedQualification (D : HeldBounds B) (R : OutputComparison C)
    (K : ℕ) (P : OutputPrefix R K) where
  distinct : D.accept ≠ D.refuse
  accept_output : E.mind.reads.outputs D.accept = true
  refuse_output : E.mind.reads.outputs D.refuse = true
  Dbar : Ω → ℝ
  measurable : Measurable Dbar
  range : ∀ ω ∈ B.stream, ∀ r ∈
    Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
      (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K), r ∈ Icc (0:ℝ) H
  matched : ∀ ω ∈ B.stream, ∀ r ∈
    Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
      (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K), Dbar ω = D.Dbar r
  qualifies : ∀ ω ∈ B.stream, ∀ r ∈
    Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
      (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
    E.mind.reads.actionBar ≤ max (R.score r D.accept-R.error r D.accept)
      (R.score r D.refuse-R.error r D.refuse)
  rivals : ∀ ω ∈ B.stream, ∀ r ∈
    Icc (Transactions.windowRelease (P.lo ω) (E.mind.pause false) K)
      (Transactions.windowRelease (P.hi ω) (E.mind.pause false) K),
    ∀ j, j ≠ D.accept → j ≠ D.refuse → E.mind.reads.outputs j = true →
      R.score r j+R.error r j < max (R.score r D.accept-R.error r D.accept)
        (R.score r D.refuse-R.error r D.refuse)

def ReflectedNativeLaw (D : HeldBounds B) (R : OutputComparison C) (K : ℕ)
    (P : OutputPrefix R K) (Q : ReflectedQualification D R K P) : Prop :=
  (∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
    1-B.errorProbability ≤ E.ground.μ.real good ∧ ∀ ω ∈ good,
      let r := ((E.supportHistory ω).native H false).release K
      (D.E_D < Q.Dbar ω → E.supportRecord H false K ω = (r,Sum.inl D.accept)) ∧
      (Q.Dbar ω < -D.E_D → E.supportRecord H false K ω = (r,Sum.inl D.refuse))) ∧
  (max 0 (E.ground.μ.real {ω | D.E_D < Q.Dbar ω}-B.errorProbability) ≤
      E.ground.μ.real {ω | (E.supportRecord H false K ω).2 = Sum.inl D.accept} ∧
    E.ground.μ.real {ω | (E.supportRecord H false K ω).2 = Sum.inl D.accept} ≤
      min 1 (E.ground.μ.real {ω | -D.E_D ≤ Q.Dbar ω}+B.errorProbability))

theorem ReflectedQualification.result {D : HeldBounds B} {R : OutputComparison C}
    {K : ℕ} {P : OutputPrefix R K} (Q : ReflectedQualification D R K P)
    (hH : H ≤ E.horizon) : ReflectedNativeLaw D R K P Q := by
  obtain ⟨good,hgm,hsub,hmass,he⟩ := D.joint_event R hH
  have hsign : ∀ ω ∈ good,
      let r := ((E.supportHistory ω).native H false).release K
      (D.E_D < Q.Dbar ω → E.supportRecord H false K ω = (r,Sum.inl D.accept)) ∧
      (Q.Dbar ω < -D.E_D → E.supportRecord H false K ω = (r,Sum.inl D.refuse)) := by
    intro ω hω
    let r := ((E.supportHistory ω).native H false).release K
    let score := fun i ↦ (E.supportHistory ω).reads.scores false
      ((E.supportHistory ω).realPath r) i
    have hr := P.release_bounds ω (hsub hω) (he ω hω).2
    have ht := Q.range ω (hsub hω) r hr
    have herr := (he ω hω).2 r ht
    have hc := (he ω hω).1 r ht
    change |(score D.accept-score D.refuse)-D.Dbar r| ≤ D.E_D at hc
    rw [← Q.matched ω (hsub hω) r hr] at hc
    have hq := Q.qualifies ω (hsub hω) r hr
    have hother (j : Fin N) (ha : j ≠ D.accept) (hd : j ≠ D.refuse)
        (hj : E.mind.reads.outputs j = true) : score j < max
          (R.score r D.accept-R.error r D.accept) (R.score r D.refuse-R.error r D.refuse) := by
      have hrv := Q.rivals ω (hsub hω) r hr j ha hd hj
      linarith [(abs_le.mp (herr j)).2]
    have win (w : Fin N) (hw : E.mind.reads.outputs w = true)
        (hm : max (R.score r D.accept-R.error r D.accept)
          (R.score r D.refuse-R.error r D.refuse) ≤ score w)
        (hlead : ∀ j, j ≠ w → E.mind.reads.outputs j = true → score j < score w) :
        E.supportRecord H false K ω = (r,Sum.inl w) := by
      apply (qualified_release_iff ω K r w rfl ht.2).mpr
      refine ⟨hw,hq.trans hm,?_,?_⟩
      · intro j hj
        by_cases h : j=w
        · subst j; exact le_rfl
        · exact (hlead j h hj).le
      · intro j hj heq
        by_cases h : j=w
        · subst j; exact le_rfl
        · exact False.elim ((ne_of_lt (hlead j h hj)) heq)
    constructor
    · intro hpos
      have hlead : score D.refuse < score D.accept := by linarith [(abs_le.mp hc).1]
      have hm : max (R.score r D.accept-R.error r D.accept)
          (R.score r D.refuse-R.error r D.refuse) ≤ score D.accept := by
        apply max_le <;> linarith [(abs_le.mp (herr D.accept)).1,(abs_le.mp (herr D.refuse)).1]
      apply win D.accept Q.accept_output hm
      intro j hja hj
      by_cases hjd : j=D.refuse
      · subst j; exact hlead
      · exact (hother j hja hjd hj).trans_le hm
    · intro hneg
      have hlead : score D.accept < score D.refuse := by linarith [(abs_le.mp hc).2]
      have hm : max (R.score r D.accept-R.error r D.accept)
          (R.score r D.refuse-R.error r D.refuse) ≤ score D.refuse := by
        apply max_le <;> linarith [(abs_le.mp (herr D.accept)).1,(abs_le.mp (herr D.refuse)).1]
      apply win D.refuse Q.refuse_output hm
      intro j hjd hj
      by_cases hja : j=D.accept
      · subst j; exact hlead
      · exact (hother j hja hjd hj).trans_le hm
  refine ⟨⟨good,hgm,hsub,hmass,hsign⟩,?_⟩
  let := E.ground.probability
  apply clipped_probability E.ground.μ good {ω | D.E_D < Q.Dbar ω}
    {ω | (E.supportRecord H false K ω).2 = Sum.inl D.accept} {ω | -D.E_D ≤ Q.Dbar ω}
    hgm (measurableSet_lt measurable_const Q.measurable)
    ((E.support_record_measurable H false K).snd (measurableSet_singleton _))
    (measurableSet_le measurable_const Q.measurable) B.errorProbability hmass
  · rintro ω ⟨hω,hpos⟩
    exact congrArg Prod.snd ((hsign ω hω).1 hpos)
  · rintro ω ⟨hω,haccept⟩
    change -D.E_D ≤ Q.Dbar ω
    by_contra hn
    have hrec := (hsign ω hω).2 (lt_of_not_ge hn)
    exact Q.distinct (Sum.inl.inj ((congrArg Prod.snd hrec).symm.trans haccept)).symm

structure ResponseCompletion (E : StateExperiment Ω N n T Λ J) : Prop where
  reflected : ∀ (H : ℝ≥0), H ≤ E.horizon → ∀ (B : OwnBox E H) (D : HeldBounds B),
    ReflectedBoundLaw D
  uniform : ∀ (H : ℝ≥0) (B : OwnBox E H) (D : HeldBounds B) (di dT b : ℝ),
    (∀ i, D.d_in i ≤ di) → (∀ i, D.d_T i ≤ dT) →
    (∀ i, B.allowance (.inr (.inl i)) ≤ b) → D.E_D ≤ 2*(di+dT+4*b)+D.d_v
  matched : ∀ (H : ℝ≥0) (B : OwnBox E H) (D : HeldBounds B)
    (F : AffineSupportFamily E) (k : ℕ), k ≤ F.cap →
    D.accept=F.accept → D.refuse=F.refuse →
    (∀ i, D.target i=F.target k i) → (∀ i, 0 ≤ D.start i) → ∀ t : ℝ, 0 ≤ t →
    D.Dbar t = ContractCount.comparison
      (F.A D.read t (D.start F.accept) (D.start F.refuse)
        (D.endpoint_value F.accept) (D.endpoint_value F.refuse)) (F.B D.read t)
      F.d₀ F.d₁ F.P F.L k
  signs : ∀ (H : ℝ≥0), H ≤ E.horizon → ∀ (B : OwnBox E H) (C : LoadComparison B)
    (R : OutputComparison C) (K : ℕ) (P : OutputPrefix R K) (Q : QualifiedComparison R K P),
    NativeSignLaw R K P Q
  reflected_native : ∀ (H : ℝ≥0), H ≤ E.horizon → ∀ (B : OwnBox E H) (D : HeldBounds B)
    (C : LoadComparison B) (R : OutputComparison C) (K : ℕ) (P : OutputPrefix R K)
    (Q : ReflectedQualification D R K P), ReflectedNativeLaw D R K P Q
  native : ∀ (H : ℝ≥0), H ≤ E.horizon → ∀ (B : OwnBox E H) (C : LoadComparison B)
    (R : OutputComparison C) (K : ℕ) (P : OutputPrefix R K) (Q : QualifiedComparison R K P),
    NativeProbabilityLaw R K P Q
  windows : ∀ (H : ℝ≥0), H ≤ E.horizon → ∀ (B : OwnBox E H) (C : LoadComparison B)
    (R : OutputComparison C) (K : ℕ) (P : OutputPrefix R (K+1)),
    ∃ good : Set Ω, MeasurableSet good ∧ good ⊆ B.stream ∧
      1-B.errorProbability ≤ E.ground.μ.real good ∧
      ∀ ω ∈ good, ∀ k ≤ K, ∃ t ∈ Icc (P.lo ω k) (P.hi ω k),
        E.supportRecord H false k ω = (t,Sum.inl (P.winner ω k))
  selection : SelectionLaw E

theorem response_completion (E : StateExperiment Ω N n T Λ J) : ResponseCompletion E where
  reflected := fun _ hH _ D ↦ D.event hH
  uniform := fun _ _ D ↦ D.uniform_bill
  matched := fun _ _ D ↦ D.matches_count
  signs := fun _ hH _ _ _ _ _ Q ↦ Q.signs hH
  reflected_native := fun _ hH _ _ _ _ _ _ Q ↦ Q.result hH
  native := fun _ hH _ _ R K P Q ↦ native_probability R hH K P Q.accept Q.refuse
    Q.distinct Q.accept_output Q.refuse_output Q.Dbar Q.measurable Q.E_D
    Q.range Q.matched Q.error Q.qualifies Q.rivals
  windows := fun _ hH _ _ R K P ↦ prefix_event R hH K P
  selection := fun ω _ k r w ↦ qualified_release_iff ω k r w

/-- Exact both-writer accounting on any admitted complete history. The old
unrelated-scalar counterassignment is deliberately absent from this binder. -/
def LearnedAccounting (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t s : ℝ) (a d : Fin N) : Prop :=
  let R := E.supportHistory ω
  (∀ i j, R.W s i j-R.W t i j =
    (∫ u in t..s, currentGain R.data (R.input u) (R.state u)*
      ((1-R.data.β)*R.p u j*(R.e u i-∑ l, R.W u i l*R.x u l)+
        R.data.β*R.x u i*(R.p u j-R.W u i j)))+
    (R.driver s.toNNReal (.inl (i,j))-R.driver t.toNNReal (.inl (i,j)))) ∧
  ((R.e s a+R.residue s a+∑ j, R.W s a j*R.x s j)-
    (R.e s d+R.residue s d+∑ j, R.W s d j*R.x s j) =
    (R.e s a-R.e s d)+(R.residue s a-R.residue s d)+
      ∑ j, (R.W s a j-R.W s d j)*R.x s j) ∧
  (E.supportPool ω s-E.supportPool ω t = ∑ j, (R.J s j-R.J t j)) ∧
  ((R.target a s-R.target d s)-(R.target a t-R.target d t) =
    (E.supportPool ω t*((R.J s a-R.J t a)-(R.J s d-R.J t d))-
      (R.J t a-R.J t d)*(E.supportPool ω s-E.supportPool ω t))/
        (E.supportPool ω t*E.supportPool ω s)) ∧
  ((R.target a t-R.target d t < R.target a s-R.target d s) ↔
    0 < E.supportPool ω t*((R.J s a-R.J t a)-(R.J s d-R.J t d))-
      (R.J t a-R.J t d)*(E.supportPool ω s-E.supportPool ω t))

theorem learned_accounting (E : StateExperiment Ω N n T Λ J) (ω : Ω)
    (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (a d : Fin N)
    (branches : ∀ u ∈ ({t,s}:Set ℝ), ∀ i ∈ ({a,d}:Set (Fin N)),
      E.mind.activity.g ≤ (E.supportHistory ω).J u i/E.supportPool ω u) :
    LearnedAccounting E ω t s a d := by
  have h := ContractSupport.learned_associates E ω t s ht hts a d branches
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem complete_counterpair (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1/10)
    (G : EquationGround Ω ContractPresentation.Coord) (hG : CompletedEquationGround G) :
    ∀ᵐ ω ∂G.μ, SameAmountPair ε hε G hG ω ∧ AmountAloneFails ε hε G hG ω ∧
      ∀ (b : Bool) (t s : ℝ), 0 ≤ t → t ≤ s →
        (∀ u ∈ ({t,s}:Set ℝ), ∀ i ∈ ({0,1}:Set (Fin 12)),
          (ContractPresentation.mind ε).activity.g ≤
            ((loaded ε hε b G hG).supportHistory ω).J u i/(loaded ε hε b G hG).supportPool ω u) →
        LearnedAccounting (loaded ε hε b G hG) ω t s 0 1 := by
  filter_upwards [same_amount_counterpair ε hε hsmall G hG] with ω hω
  exact ⟨hω,hω.amount_alone_fails,
    fun b t s ht hts branches ↦ learned_accounting _ ω t s ht hts 0 1 branches⟩

end
end MindFormal.ContractCompletion
