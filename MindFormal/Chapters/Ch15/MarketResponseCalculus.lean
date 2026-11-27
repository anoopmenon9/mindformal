import MindFormal.Chapters.Ch15.MarketResponseCalculus.Comparisons
import MindFormal.Chapters.Ch15.MarketResponseCalculus.Witness
import MindFormal.Chapters.Ch15.MarketResponseCalculus.Response
import MindTag
set_option linter.style.header false

/-! L542: complete matched-state writer/read comparisons and the normalized
finite accepted-price response calculus. Original noise indices are unrestricted.
No solver, stationary component, differentiability or acquisition is constructed. -/
namespace MindFormal
noncomputable section
open Set MarketResponseCalculus
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq

variable {N n : ℕ} {T Λ J : Type*} [Fintype Λ]

/-- 18.11.21; L542. P: any original EquationInstance, full actual state,
input and attention, receiver i, source j and arbitrary signed drive increment.
H: this is the direct same-state partial: all other displayed arguments stay
fixed. J is unrestricted, including countably many original sources; the state
can be any sample/time of a given complete physical native history, with its
original loading. C: the actual II coordinate is the full signed correction
PLUS binding writer, using the full horizon/vector forecast residual in gain.
Its exact difference is (1-beta) M C_j de_i; under the printed nonnegative
factors it is nondecreasing, with a zero increment giving equality. Recurrence,
changed presence and later occupation/gain correlations remain in the total
response, rather than being inferred from this partial. U: none. -/
@[clause "18.11" 21]
theorem result_18_11_21_L542 (I : EquationInstance N n T Λ J)
    (s : MindState (Fin N) n T Λ) (u q : Fin N → ℝ) (i j : Fin N) (de : ℝ) :
    let e := driveVector I u q s
    let e' := Function.update e i (e i + de)
    assembledDrift I.drift u q s (.inl (i,j)) = rowWriter I u s e i j ∧
    rowWriter I u s e' i j - rowWriter I u s e i j =
      (1 - I.β) * I.gain (fun a b ↦ |assembledResidual I.drift u s a b|) *
        I.presence (mindTrace s j) * de ∧
    (I.β ≤ 1 → 0 ≤ I.gain (fun a b ↦ |assembledResidual I.drift u s a b|) →
      0 ≤ I.presence (mindTrace s j) → 0 ≤ de →
      rowWriter I u s e i j ≤ rowWriter I u s e' i j) ∧
    (de = 0 → rowWriter I u s e' i j = rowWriter I u s e i j) := by
  dsimp only
  refine ⟨actual_row I u q s i j, receiver_drive_difference I u s _ i j de, ?_, ?_⟩
  · intro hβ hM hC hde
    apply sub_nonneg.mp
    rw [receiver_drive_difference]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ) hM) hC) hde
  · intro hz
    have h := receiver_drive_difference I u s (driveVector I u q s) i j de
    rw [hz, mul_zero] at h
    rw [hz]
    exact sub_eq_zero.mp h

/-- 18.11.22; L542. P: the same unrestricted original instance and full
actual state, a value-kind b and horizon a. H: its old learning rate is
positive, the new rate is at least it, and actual presence is nonnegative,
as on the source's physical domain. All other displayed arguments are held
fixed. C: exact difference and positive-ratio scaling of the COMPLETE III
coordinate C_i eta_b k_b(delta), with actual delivered reward and the full
presence-rate/discounted-value forecast retained inside delta. Absolute writer
magnitude grows; its signed direction follows that kind's actual response,
including either orientation and zero. No common favorable value, read,
acceptance or price sign, or unchanged future occupation, follows. U: none. -/
@[clause "18.11" 22]
theorem result_18_11_22_L542 (I : EquationInstance N n T Λ J)
    (s : MindState (Fin N) n T Λ) (u q : Fin N → ℝ)
    (i : Fin N) (b : Fin n) (a : T) (eta : ℝ)
    (hold : 0 < I.η b) (heta : I.η b ≤ eta) (hC : 0 ≤ I.presence (mindTrace s i)) :
    let old := assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a))))
    let new := assembledDrift ({I with η := Function.update I.η b eta}).drift u q s
      (.inr (.inr (.inl (i,b,a))))
    new - old = I.presence (mindTrace s i) * (eta - I.η b) *
      I.response (assembledResidual I.drift u s a) b ∧
    new = (eta / I.η b) * old ∧ 1 ≤ eta / I.η b ∧ |old| ≤ |new| ∧
    (0 ≤ I.response (assembledResidual I.drift u s a) b → old ≤ new) ∧
    (I.response (assembledResidual I.drift u s a) b ≤ 0 → new ≤ old) ∧
    (I.response (assembledResidual I.drift u s a) b = 0 → old = 0 ∧ new = 0) := by
  dsimp only
  have hd := rate_difference I u q s i b a eta
  have hs := rate_scale I u q s i b a eta hold.ne'
  have hr : 1 ≤ eta / I.η b := (le_div_iff₀ hold).mpr (by simpa using heta)
  refine ⟨hd, hs, hr, ?_, ?_, ?_, ?_⟩
  · rw [hs, abs_mul, abs_of_nonneg (le_trans (by norm_num) hr)]
    exact le_mul_of_one_le_left (abs_nonneg _) hr
  · intro hk
    apply sub_nonneg.mp
    rw [hd]
    exact mul_nonneg (mul_nonneg hC (sub_nonneg.mpr heta)) hk
  · intro hk
    apply sub_nonpos.mp
    rw [hd]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC (sub_nonneg.mpr heta)) hk
  · intro hk
    have hz : assembledDrift I.drift u q s (.inr (.inr (.inl (i,b,a)))) = 0 := by
      change I.presence (mindTrace s i) * I.η b *
        I.response (assembledResidual I.drift u s a) b = 0
      rw [hk, mul_zero]
    exact ⟨hz, by rw [hs, hz, mul_zero]⟩

omit [Fintype Λ] in
/-- 18.11.43; L542. P: actual O/Y read primitives on nonnegative activity
and the whole signed value bank, at an arbitrary original state and label.
H: each read has its source-declared, uniform coordinate orientation, which
may differ between reads and between value-kind/horizon coordinates; activity
is nonnegative. C: every weak coordinate increase changes each actual read
in its own orientation, including zero, equality and boundary activity zero.
The bank replacement is identified with the actual full-state read, retaining
all other coordinates. Signed coordinate order is not magnitude order: the
explicit negative-coordinate example reverses absolute size. J is unrestricted;
no finite-original-noise wrapper, later writer or price direction is used. U: none. -/
@[clause "18.11" 43]
theorem result_18_11_43_L542 (I : EquationInstance N n T Λ J)
    (hO : ReadValueMonotone I.reads.output) (hY : ReadValueMonotone I.reads.attention)
    (s : MindState (Fin N) n T Λ) (i : Fin N) (hx : 0 ≤ mindActivity s i) :
    (∀ f ∈ ({(I.reads.output : NativeReadState n T → ℝ),
      (I.reads.attention : NativeReadState n T → ℝ)} : Set (NativeReadState n T → ℝ)),
      ∀ b a,
      ((∀ x : ℝ≥0, ∀ v r r', r ≤ r' →
        readBank f x (Function.update v b (Function.update (v b) a r)) ≤
          readBank f x (Function.update v b (Function.update (v b) a r'))) ∨
       (∀ x : ℝ≥0, ∀ v r r', r ≤ r' →
        readBank f x (Function.update v b (Function.update (v b) a r')) ≤
          readBank f x (Function.update v b (Function.update (v b) a r))))) ∧
    (∀ v, I.reads.output
      ⟨(mindActivity (withBank s i v) i, mindValue (withBank s i v) i), hx⟩ =
        readBank I.reads.output ⟨mindActivity s i,hx⟩ v) ∧
    (∀ v, I.reads.attention
      ⟨(mindActivity (withBank s i v) i, mindValue (withBank s i v) i), hx⟩ =
        readBank I.reads.attention ⟨mindActivity s i,hx⟩ v) ∧
    ((-2 : ℝ) < -1 ∧ |(-1 : ℝ)| < |(-2 : ℝ)|) := by
  refine ⟨?_, fun v ↦ read_bank_is_actual I.reads.output s i v hx,
    fun v ↦ read_bank_is_actual I.reads.attention s i v hx, by norm_num⟩
  intro f hf b a
  rcases hf with hf | hf
  · subst f
    exact oriented_read _ hO b a
  · have he : f = I.reads.attention := by simpa using hf
    subst f
    exact oriented_read _ hY b a

/-- 18.11.44; L542. P: any unrestricted original instance, actual full
state and drive vector, including its complete recurrent row and residue.
H: receiver drive rises by de≥0 with other displayed arguments fixed.
C: actual transformed support is identified, every outside support is
unchanged, the entire positive pool gains exactly the own-support increment,
and PoolComparison gives exact own/other share changes and weak directions
after positive-part clipping. Own support is strict for a positive drive
increment reaching positive raw input; target strictness additionally needs
the active branch. Zero/clipped cases are retained. This local target
comparison establishes neither eventual qualification nor price order. U: none. -/
@[clause "18.11" 44]
theorem result_18_11_44_L542 (I : EquationInstance N n T Λ J)
    (s : MindState (Fin N) n T Λ) (u q : Fin N → ℝ) (i : Fin N)
    (de : ℝ) (hde : 0 ≤ de) :
    let e := driveVector I u q s
    let e' := Function.update e i (e i + de)
    assembledInputs I.drift u q s = supportFromDrive I s e ∧
    PoolComparison I.activity.σ I.activity.g (assembledInputs I.drift u q s)
      (supportFromDrive I s e') i ∧
    (0 < de → 0 < rawInput e (fun j ↦ I.residue (mindTrace s j))
      (mindRelation s) (mindActivity s) i + de →
      assembledInputs I.drift u q s i < supportFromDrive I s e' i) := by
  dsimp only
  refine ⟨actual_support I s u q, ?_, ?_⟩
  · rw [actual_support]
    exact direct_drive_support I s _ i de hde
  · intro hd ha
    rw [actual_support]
    exact drive_support_strict I s _ i de hd ha

/-- 18.11.45; L542. P: the actual D/psi, full physical state, nonnegative
received input and binary native attention, with every coordinate of the
chosen bank weakly larger in ABSOLUTE magnitude. H: D's printed magnitude
monotonicity, with all other displayed arguments fixed. C: actual D grows
weakly; the actual assembled supports at the two states satisfy the full
PoolComparison, including every outside support, complete denominator,
clipped/active branches and the strict-support condition. Physical activity
and traces are preserved. A concrete already admitted noisy mind realizes
strict magnitude, D and full-pool increase; its finite-source existence
example restricts none of the arbitrary-J comparison. Signed O/Y directions
remain their own orientations (.43), and changed future writers/occupation
are not held fixed in a total distributional comparison. U: none. -/
@[clause "18.11" 45]
theorem result_18_11_45_L542 (I : EquationInstance N n T Λ J)
    (hD : ∀ u, 0 ≤ u → ∀ q ∈ ({0,1} : Set ℝ), ∀ v w,
      (∀ b a, |v b a| ≤ |w b a|) → I.drive u q v ≤ I.drive u q w)
    (s : MindState (Fin N) n T Λ) (hs : PhysicalMindState s)
    (u q : Fin N → ℝ) (i : Fin N) (hu : 0 ≤ u i) (hq : q i ∈ ({0,1} : Set ℝ))
    (w : Fin n → T → ℝ) (hw : ∀ b a, |mindValue s i b a| ≤ |w b a|) :
    (I.drive (u i) (q i) (mindValue s i) ≤ I.drive (u i) (q i) w ∧
      PoolComparison I.activity.σ I.activity.g
        (assembledInputs I.drift u q s) (assembledInputs I.drift u q (withBank s i w)) i ∧
      (I.drive (u i) (q i) (mindValue s i) < I.drive (u i) (q i) w →
        0 < rawInput (driveVector I u q (withBank s i w))
          (fun j ↦ I.residue (mindTrace s j)) (mindRelation s) (mindActivity s) i →
        assembledInputs I.drift u q s i <
          assembledInputs I.drift u q (withBank s i w) i)) ∧
    PhysicalMindState (withBank s i w) ∧
    (InstanceAdmission strictMind ∧ PhysicalMindState strictBefore ∧
      PhysicalMindState strictAfter ∧
      (∀ b a, |mindValue strictBefore 0 b a| ≤ |mindValue strictAfter 0 b a|) ∧
      (∃ b a, |mindValue strictBefore 0 b a| < |mindValue strictAfter 0 b a|) ∧
      strictMind.drive 100 0 (mindValue strictBefore 0) <
        strictMind.drive 100 0 (mindValue strictAfter 0) ∧
      pool strictMind.activity.σ
        (assembledInputs strictMind.drift (fun _ ↦ 100) (fun _ ↦ 0) strictBefore) <
      pool strictMind.activity.σ
        (assembledInputs strictMind.drift (fun _ ↦ 100) (fun _ ↦ 0) strictAfter)) := by
  exact ⟨magnitude_support I hD s u q i hu hq w hw,
    bank_physical s i w hs, strict_magnitude_witness⟩

/-- 18.11.46; L542. P: PM1.4's actual finite accepted masses F(theta),
their derivatives and fixed posted prices, nonnegative masses at the point
and positive total acceptance. H: differentiability is supplied at source
scope; the elasticity branch requires literal locally fixed support, while
zero-mass unlogged quotient derivatives need no logarithm. C: AcceptedResponse
derives normalized nonnegative probabilities, the exact quotient and mean
derivatives, fixed-support elasticity and mean-covariance identities, the
pairwise covariance formula and its nonnegative sign under elasticity order
ON POSITIVE SUPPORT. Strictness holds for two positive-mass distinct-price
points with distinct ordered elasticities. Zero cases remain weak. These
conditional calculations do not construct a stationary component, its
regularity or occupation convergence. Threshold changes use finite changes. U: none. -/
@[clause "18.11" 46]
theorem result_18_11_46_L542 {K : Type*} [Fintype K]
    (F : ℝ → K → ℝ) (dot price : K → ℝ) (x : ℝ)
    (hd : ∀ i, HasDerivAt (fun y ↦ F y i) (dot i) x)
    (hn : ∀ i, 0 ≤ F x i) (ha : 0 < ∑ i, F x i) :
    AcceptedResponse F dot price x := accepted_response F dot price x hd hn ha

/-- 18.11.47; L542. P: two actual finite accepted-mass arrays at the same
posted prices, nonnegative masses and positive totals. H: the finite-change
increasing likelihood-ratio comparison, expressed either by cross products
(allowing zero masses), or finite ratios on the old positive support with
zero old mass implying zero new mass. C: FiniteOrder proves actual normalization
and nonnegativity and every increasing-test expectation inequality, including
all upper tails. Ties and zero individual masses are included. This is a
finite comparison, requiring neither stationarity/convergence, independent
traders nor any native-noise finiteness or acquired sibling witness. U: none. -/
@[clause "18.11" 47]
theorem result_18_11_47_L542 {K : Type*} [Fintype K]
    (a b price : K → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i) : FiniteOrder a b price :=
  finite_order a b price ha hb hA hB

/-- 18.11.51; L542. P: the named two-price accepted-mass control and the
source's scalar Gaussian cutoff comparison, with distinct low/high prices
and positive Gaussian scale. H: the two-price mass h is a probability on
[0,1]; the derivative describes that control, not a universal native-noise
perturbation. The Gaussian read has its explicitly stated law. C: NoiseControls
proves actual normalization and variance (H-L)^2 h(1-h), whose derivative is
positive below h=1/2 and negative above it, zero at the midpoint and variance
zero at endpoints. The actual Gaussian acceptance probability is the standard
CDF((b-p)/s), with derivative -(b-p) PDF((b-p)/s)/s^2, negative/zero/positive
as p is below/equal/above b. These opposite directions preclude an unconditional
widening inference from native noise, and assert no infinite confinement,
independent-trader law or general stationary response. U: none. -/
@[clause "18.11" 51]
theorem result_18_11_51_L542 (low high : ℝ) (hp : low < high) :
    NoiseControls low high := noise_controls low high hp

end
end MindFormal
