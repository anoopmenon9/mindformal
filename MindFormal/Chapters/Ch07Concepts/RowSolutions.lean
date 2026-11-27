import MindFormal.Chapters.Ch07.ClauseProofs
import MindFormal.Chapters.Ch07.CoupledRecall
set_option linter.style.header false
set_option linter.style.whitespace false

/-!
Chapter 7's (Concepts) coholding row: II's complete row, both writers, solved exactly along a
constant coholding activity and presence vector a, constant write gain m and a fixed receiver drive
U (10.16 (C1)); it is the carried-bank row of 10.18 (AB1.5), CC7's corner row of 10.17 (CC9.11),
the shedding rows of 10.15 (CC6.3) and the old fine row of 10.14 (CC5.6). Nothing here is tagged.
-/

namespace MindFormal
noncomputable section
open Set Finset
open scoped BigOperators

variable {N : ℕ}

/-- (C1): the linear part of II's held row equation, w ↦ −m(ζa(aᵀw)+βa_iw), ζ=1−β. -/
def coholdLoss (m β ai : ℝ) (a : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w j ↦ -(m * ((1 - β) * a j * ∑ l, a l * w l + β * ai * w j))
      map_add' := fun w w' ↦ by
        funext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c w ↦ by
        funext j
        have : ∑ l, a l * (c * w l) = c * ∑ l, a l * w l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, this]
        ring }

theorem coholdLoss_apply (m β ai : ℝ) (a w : Fin N → ℝ) (j : Fin N) :
    coholdLoss m β ai a w j = -(m * ((1 - β) * a j * ∑ l, a l * w l + β * ai * w j)) := rfl

/-- (C1): the source of II's held row equation, m(ζU+βa_i)a. -/
def coholdSource (m β U ai : ℝ) (a : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ m * ((1 - β) * U + β * ai) * a j

/-- (C1): the closed row w(t)=e^{−mβa_it}Q_aw⁰+e^{−md_it}P_aw⁰+(1−e^{−md_it})k_ia, with
d_i=ζ‖a‖²+βa_i, k_i=(ζU+βa_i)/d_i and P_aw⁰=((aᵀw⁰)/‖a‖²)a. -/
def coholdRow (m β U ai : ℝ) (a w0 : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  fun j ↦ Real.exp (-(m * β * ai * t)) *
      (w0 j - (∑ l, a l * w0 l) / (∑ l, a l ^ 2) * a j) +
    Real.exp (-(m * ((1 - β) * ∑ l, a l ^ 2 + β * ai) * t)) *
      ((∑ l, a l * w0 l) / (∑ l, a l ^ 2) * a j) +
    (1 - Real.exp (-(m * ((1 - β) * ∑ l, a l ^ 2 + β * ai) * t))) *
      (((1 - β) * U + β * ai) / ((1 - β) * ∑ l, a l ^ 2 + β * ai)) * a j

theorem coholdRow_dot (m β U ai : ℝ) (a w0 : Fin N → ℝ) (t : ℝ) (hA : 0 < ∑ l, a l ^ 2) :
    ∑ l, a l * coholdRow m β U ai a w0 t l =
      Real.exp (-(m * ((1 - β) * ∑ l, a l ^ 2 + β * ai) * t)) * ∑ l, a l * w0 l +
      (1 - Real.exp (-(m * ((1 - β) * ∑ l, a l ^ 2 + β * ai) * t))) *
        (((1 - β) * U + β * ai) / ((1 - β) * ∑ l, a l ^ 2 + β * ai)) * ∑ l, a l ^ 2 := by
  set A2 := ∑ l, a l ^ 2
  set S := ∑ l, a l * w0 l
  set e1 := Real.exp (-(m * β * ai * t))
  set e2 := Real.exp (-(m * ((1 - β) * A2 + β * ai) * t))
  set k := ((1 - β) * U + β * ai) / ((1 - β) * A2 + β * ai)
  have h : ∀ l, a l * coholdRow m β U ai a w0 t l =
      e1 * (a l * w0 l - S / A2 * a l ^ 2) + e2 * (S / A2) * a l ^ 2 + (1 - e2) * k * a l ^ 2 :=
    fun l ↦ by simp only [coholdRow]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hS : ∑ x, a x * w0 x = S := rfl
  have hA2 : ∑ i, a i ^ 2 = A2 := rfl
  rw [hS, hA2]
  field_simp
  ring

theorem coholdRow_zero (m β U ai : ℝ) (a w0 : Fin N → ℝ) : coholdRow m β U ai a w0 0 = w0 := by
  funext j
  simp [coholdRow]

/-- (C1): the closed row solves II's held row equation ẇ=𝖧w+𝐝 with 𝖧 the loss and 𝐝 the source, when
‖a‖²>0 and d_i ≠ 0. -/
theorem coholdRow_hasDerivAt (m β U ai : ℝ) (a w0 : Fin N → ℝ) (t : ℝ) (hA : 0 < ∑ l, a l ^ 2)
    (hd : (1 - β) * ∑ l, a l ^ 2 + β * ai ≠ 0) :
    HasDerivAt (coholdRow m β U ai a w0)
      (coholdLoss m β ai a (coholdRow m β U ai a w0 t) + coholdSource m β U ai a) t := by
  rw [hasDerivAt_pi]
  intro j
  set A2 := ∑ l, a l ^ 2
  set S := ∑ l, a l * w0 l
  set d := (1 - β) * A2 + β * ai
  set k := ((1 - β) * U + β * ai) / d
  have h1 : HasDerivAt (fun t ↦ Real.exp (-(m * β * ai * t))) (-(m * β * ai) *
      Real.exp (-(m * β * ai * t))) t := by
    have := ((hasDerivAt_id t).const_mul (-(m * β * ai))).exp
    convert this using 1
    · funext s; simp only [id]; ring_nf
    · simp only [id]; ring_nf
  have h2 : HasDerivAt (fun t ↦ Real.exp (-(m * d * t))) (-(m * d) *
      Real.exp (-(m * d * t))) t := by
    have := ((hasDerivAt_id t).const_mul (-(m * d))).exp
    convert this using 1
    · funext s; simp only [id]; ring_nf
    · simp only [id]; ring_nf
  have hfun : (fun t ↦ coholdRow m β U ai a w0 t j) = fun t ↦
      Real.exp (-(m * β * ai * t)) * (w0 j - S / A2 * a j) +
        Real.exp (-(m * d * t)) * (S / A2 * a j) + (1 - Real.exp (-(m * d * t))) * k * a j := by
    funext s; rfl
  have hrow := ((h1.mul_const (w0 j - S / A2 * a j)).add (h2.mul_const (S / A2 * a j))).add
      (((h2.const_sub 1).mul_const k).mul_const (a j))
  rw [hfun]
  refine hrow.congr_deriv ?_
  rw [Pi.add_apply, coholdLoss_apply, coholdRow_dot m β U ai a w0 t hA]
  have hk : (1 - β) * U + β * ai = k * d := by
    simp only [k]; field_simp
  have hS : ∑ x, a x * w0 x = S := rfl
  have hA2 : ∑ i, a i ^ 2 = A2 := rfl
  simp only [coholdSource, coholdRow, hS, hA2]
  change _ = -(m * (((1 - β) * a j * (Real.exp (-(m * d * t)) * S + (1 - Real.exp (-(m * d * t))) *
    k * A2)) + β * ai * (Real.exp (-(m * β * ai * t)) * (w0 j - S / A2 * a j) +
      Real.exp (-(m * d * t)) * (S / A2 * a j) + (1 - Real.exp (-(m * d * t))) * k * a j))) +
    m * ((1 - β) * U + β * ai) * a j
  rw [hk]
  have hA2' : A2 ≠ 0 := hA.ne'
  field_simp
  simp only [d]
  ring

/-- (C1): the closed row is the only solution of II's held row equation from w⁰. -/
theorem coholdRow_unique (m β U ai : ℝ) (a w0 : Fin N → ℝ) (hA : 0 < ∑ l, a l ^ 2)
    (hd : (1 - β) * ∑ l, a l ^ 2 + β * ai ≠ 0) (w : ℝ → Fin N → ℝ)
    (hw : ∀ t, HasDerivAt w (coholdLoss m β ai a (w t) + coholdSource m β U ai a) t)
    (h0 : w 0 = w0) : w = coholdRow m β U ai a w0 := by
  have h1 := affineLesson_unique (coholdLoss m β ai a) (coholdSource m β U ai a) w0 w hw h0
  have h2 := affineLesson_unique (coholdLoss m β ai a) (coholdSource m β U ai a) w0
    (coholdRow m β U ai a w0) (fun t ↦ coholdRow_hasDerivAt m β U ai a w0 t hA hd)
    (coholdRow_zero m β U ai a w0)
  rw [h1, h2]

/-- II's relation drift, with the gain held at m, the receiver's drive at U and activity and
presence both a, is the held row equation's right side. -/
theorem relationDrift_held {n : ℕ} {T Λ : Type*} [Fintype Λ] (d : MindDriftData (Fin N) n T Λ)
    (u q : Fin N → ℝ) (s : MindState (Fin N) n T Λ) (i : Fin N) {m U : ℝ} (a : Fin N → ℝ)
    (hgain : currentGain d u s = m) (hdrive : d.drive (u i) (q i) (mindValue s i) = U)
    (hx : ∀ j, mindActivity s j = a j) (hc : ∀ j, d.presence (mindTrace s j) = a j) :
    (fun j ↦ assembledDrift d u q s (.inl (i, j))) =
      coholdLoss m d.β (a i) a (mindRelation s i) + coholdSource m d.β U (a i) a := by
  funext j
  rw [relation_drift_eq, hgain, Pi.add_apply, coholdLoss_apply]
  simp only [structuralBracket, coholdSource, hdrive, hx, hc]
  rw [show ∑ l, mindRelation s i l * a l = ∑ l, a l * mindRelation s i l from
    Finset.sum_congr rfl fun l _ ↦ mul_comm _ _]
  ring

/-! ### The alternating split calendar (10.15 (CC6.5)) -/

section split

variable (m β a ℓ : ℝ)

/-- (CC6.5): one cycle of the alternating calendar on the four-content bank (P,A,B,Q): a block of
length ℓ coholding G₁={P,A} at activity a, then one coholding G₂={B,Q}; every row follows II's held
row over each block, active or not, with zero drives. -/
def splitCycle (W : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i ↦ coholdRow m β 0 ((![0, 0, a, a] : Fin 4 → ℝ) i) ![0, 0, a, a]
    (coholdRow m β 0 ((![a, a, 0, 0] : Fin 4 → ℝ) i) ![a, a, 0, 0] (W i) ℓ) ℓ

/-- (CC6.5): the closed bank after n cycles from the clique {P,A,B} at w₀ (Q unused):
p_n=w_∞+(w₀−w_∞)k^n, q_n=w_∞(1−k^n), c_n=(w₀/2)(r^n+k^n), d_n=(w₀/2)(r^n−k^n), k=rs. -/
def splitBank (w0 r s : ℝ) (n : ℕ) : Fin 4 → Fin 4 → ℝ :=
  ![![β * a / (2 * (1 - β) * a + β) + (w0 - β * a / (2 * (1 - β) * a + β)) * (r * s) ^ n,
      β * a / (2 * (1 - β) * a + β) + (w0 - β * a / (2 * (1 - β) * a + β)) * (r * s) ^ n,
      w0 / 2 * (r ^ n + (r * s) ^ n), -(w0 / 2 * (r ^ n - (r * s) ^ n))],
    ![β * a / (2 * (1 - β) * a + β) + (w0 - β * a / (2 * (1 - β) * a + β)) * (r * s) ^ n,
      β * a / (2 * (1 - β) * a + β) + (w0 - β * a / (2 * (1 - β) * a + β)) * (r * s) ^ n,
      w0 / 2 * (r ^ n + (r * s) ^ n), -(w0 / 2 * (r ^ n - (r * s) ^ n))],
    ![w0 * (r * s) ^ n, w0 * (r * s) ^ n,
      β * a / (2 * (1 - β) * a + β) * (1 - (r * s) ^ n) + w0 / 2 * (r ^ n + (r * s) ^ n),
      β * a / (2 * (1 - β) * a + β) * (1 - (r * s) ^ n) - w0 / 2 * (r ^ n - (r * s) ^ n)],
    ![0, 0, β * a / (2 * (1 - β) * a + β) * (1 - (r * s) ^ n),
      β * a / (2 * (1 - β) * a + β) * (1 - (r * s) ^ n)]]

variable {m β a ℓ}

theorem splitCycle_rows (ha : a ≠ 0) (hd1 : (1 - β) * (2 * a ^ 2) + β * a ≠ 0) {r s : ℝ}
    (hr : Real.exp (-(m * β * a * ℓ)) = r)
    (hs : Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * ℓ)) = s) (x y z : ℝ) :
    coholdRow m β 0 0 ![0, 0, a, a] (coholdRow m β 0 a ![a, a, 0, 0] ![x, x, y, z] ℓ) ℓ =
      ![β * a / (2 * (1 - β) * a + β) + (x - β * a / (2 * (1 - β) * a + β)) * (r * s),
        β * a / (2 * (1 - β) * a + β) + (x - β * a / (2 * (1 - β) * a + β)) * (r * s),
        r * ((y - z) / 2 + s * (y + z) / 2), r * (-(y - z) / 2 + s * (y + z) / 2)] ∧
    coholdRow m β 0 a ![0, 0, a, a] (coholdRow m β 0 0 ![a, a, 0, 0] ![x, x, y, z] ℓ) ℓ =
      ![r * s * x, r * s * x,
        r * (y - z) / 2 + r * s * (y + z) / 2 + (1 - r * s) * (β * a / (2 * (1 - β) * a + β)),
        -(r * (y - z) / 2) + r * s * (y + z) / 2 +
          (1 - r * s) * (β * a / (2 * (1 - β) * a + β))] := by
  have hk : Real.exp (-(m * ((1 - β) * (2 * a ^ 2) + β * a) * ℓ)) = r * s := by
    rw [← hr, ← hs, ← Real.exp_add]; ring_nf
  have h0 : Real.exp (-(m * β * 0 * ℓ)) = 1 := by simp
  have hs0 : Real.exp (-(m * ((1 - β) * (2 * a ^ 2) + β * 0) * ℓ)) = s := by
    rw [← hs]; ring_nf
  have hA : (∑ l : Fin 4, (![a, a, 0, 0] : Fin 4 → ℝ) l ^ 2) = 2 * a ^ 2 := by
    simp [Fin.sum_univ_four]; ring
  have hA2 : (∑ l : Fin 4, (![0, 0, a, a] : Fin 4 → ℝ) l ^ 2) = 2 * a ^ 2 := by
    simp [Fin.sum_univ_four]; ring
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hw : 2 * (1 - β) * a + β ≠ 0 := by intro h; apply hd1; linear_combination a * h
  constructor
  · funext j
    simp only [coholdRow, hA, hA2, hk, h0, hs0, hr, Fin.sum_univ_four]
    fin_cases j <;> simp <;> field_simp <;> ring
  · funext j
    simp only [coholdRow, hA, hA2, hk, h0, hs0, hr, Fin.sum_univ_four]
    fin_cases j <;> simp <;> field_simp <;> ring

/-- (CC6.5): one cycle maps the closed bank at n to the closed bank at n+1. -/
theorem splitCycle_bank (ha : a ≠ 0) (hd1 : (1 - β) * (2 * a ^ 2) + β * a ≠ 0) {r s : ℝ}
    (hr : Real.exp (-(m * β * a * ℓ)) = r)
    (hs : Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * ℓ)) = s) (w0 : ℝ) (n : ℕ) :
    splitCycle m β a ℓ (splitBank β a w0 r s n) = splitBank β a w0 r s (n + 1) := by
  set wi := β * a / (2 * (1 - β) * a + β)
  have h := splitCycle_rows (m := m) (ℓ := ℓ) ha hd1 hr hs
  funext i
  fin_cases i
  · change coholdRow m β 0 0 ![0, 0, a, a] (coholdRow m β 0 a ![a, a, 0, 0]
      ![wi + (w0 - wi) * (r * s) ^ n, wi + (w0 - wi) * (r * s) ^ n,
        w0 / 2 * (r ^ n + (r * s) ^ n), -(w0 / 2 * (r ^ n - (r * s) ^ n))] ℓ) ℓ =
      ![wi + (w0 - wi) * (r * s) ^ (n + 1), wi + (w0 - wi) * (r * s) ^ (n + 1),
        w0 / 2 * (r ^ (n + 1) + (r * s) ^ (n + 1)),
        -(w0 / 2 * (r ^ (n + 1) - (r * s) ^ (n + 1)))]
    rw [(h _ _ _).1]
    funext j; fin_cases j <;> simp [pow_succ] <;> ring
  · change coholdRow m β 0 0 ![0, 0, a, a] (coholdRow m β 0 a ![a, a, 0, 0]
      ![wi + (w0 - wi) * (r * s) ^ n, wi + (w0 - wi) * (r * s) ^ n,
        w0 / 2 * (r ^ n + (r * s) ^ n), -(w0 / 2 * (r ^ n - (r * s) ^ n))] ℓ) ℓ =
      ![wi + (w0 - wi) * (r * s) ^ (n + 1), wi + (w0 - wi) * (r * s) ^ (n + 1),
        w0 / 2 * (r ^ (n + 1) + (r * s) ^ (n + 1)),
        -(w0 / 2 * (r ^ (n + 1) - (r * s) ^ (n + 1)))]
    rw [(h _ _ _).1]
    funext j; fin_cases j <;> simp [pow_succ] <;> ring
  · change coholdRow m β 0 a ![0, 0, a, a] (coholdRow m β 0 0 ![a, a, 0, 0]
      ![w0 * (r * s) ^ n, w0 * (r * s) ^ n,
        wi * (1 - (r * s) ^ n) + w0 / 2 * (r ^ n + (r * s) ^ n),
        wi * (1 - (r * s) ^ n) - w0 / 2 * (r ^ n - (r * s) ^ n)] ℓ) ℓ =
      ![w0 * (r * s) ^ (n + 1), w0 * (r * s) ^ (n + 1),
        wi * (1 - (r * s) ^ (n + 1)) + w0 / 2 * (r ^ (n + 1) + (r * s) ^ (n + 1)),
        wi * (1 - (r * s) ^ (n + 1)) - w0 / 2 * (r ^ (n + 1) - (r * s) ^ (n + 1))]
    rw [(h _ _ _).2]
    funext j; fin_cases j <;> simp [pow_succ] <;> ring
  · change coholdRow m β 0 a ![0, 0, a, a] (coholdRow m β 0 0 ![a, a, 0, 0]
      ![0, 0, wi * (1 - (r * s) ^ n), wi * (1 - (r * s) ^ n)] ℓ) ℓ =
      ![0, 0, wi * (1 - (r * s) ^ (n + 1)), wi * (1 - (r * s) ^ (n + 1))]
    rw [(h _ _ _).2]
    funext j; fin_cases j <;> simp [pow_succ] <;> ring

/-- (CC6.5): from the clique {P,A,B} at w₀ with Q unused, the bank after n cycles is the closed
bank: the four-by-four matrix in full. -/
theorem splitCycle_iterate (ha : a ≠ 0) (hd1 : (1 - β) * (2 * a ^ 2) + β * a ≠ 0) {r s : ℝ}
    (hr : Real.exp (-(m * β * a * ℓ)) = r)
    (hs : Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * ℓ)) = s) (w0 : ℝ) (n : ℕ) :
    (splitCycle m β a ℓ)^[n]
        ![![w0, w0, w0, 0], ![w0, w0, w0, 0], ![w0, w0, w0, 0], ![0, 0, 0, 0]] =
      splitBank β a w0 r s n := by
  have h0 : splitBank β a w0 r s 0 =
      ![![w0, w0, w0, 0], ![w0, w0, w0, 0], ![w0, w0, w0, 0], ![0, 0, 0, 0]] := by
    funext i j; fin_cases i <;> fin_cases j <;> (simp [splitBank]; try ring)
  rw [← h0]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, splitCycle_bank ha hd1 hr hs]

/-- (CC6.6): the complete pool on a held cue of sender j at feature activity h: the floor and drive
K₀ plus every receiver's positive raw input W_dj·h (the positive-part transform). -/
def cuePool (K0 h : ℝ) (W : Fin 4 → Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  K0 + ∑ d, max (W d j * h) 0

/-- (CC6.6): the four reads of the split-and-return test on a bank (P,A,B,Q) at the required share
θ: the parent accepts the A cue, the parent rejects the B cue, Q accepts the B cue, and B returns on
the Q cue. -/
def splitReads (θ K0 h : ℝ) (W : Fin 4 → Fin 4 → ℝ) : Prop :=
  θ * cuePool K0 h W 1 ≤ W 0 1 * h ∧ W 0 2 * h < θ * cuePool K0 h W 2 ∧
    θ * cuePool K0 h W 2 ≤ W 3 2 * h ∧ θ * cuePool K0 h W 3 ≤ W 2 3 * h

/-- (CC6.6): the four tests in the closed bank's entries p_n, q_n, c_n, d_n and pools 𝒫_A, 𝒫_B,
𝒫_Q. -/
def splitTests (θ K0 h w0 winf r k : ℝ) (n : ℕ) : Prop :=
  θ * (K0 + (2 * (winf + (w0 - winf) * k ^ n) + w0 * k ^ n) * h) ≤
      (winf + (w0 - winf) * k ^ n) * h ∧
    w0 / 2 * (r ^ n + k ^ n) * h <
      θ * (K0 + (3 * (w0 / 2 * (r ^ n + k ^ n)) + 2 * (winf * (1 - k ^ n))) * h) ∧
    θ * (K0 + (3 * (w0 / 2 * (r ^ n + k ^ n)) + 2 * (winf * (1 - k ^ n))) * h) ≤
      winf * (1 - k ^ n) * h ∧
    θ * (K0 + (2 * (winf * (1 - k ^ n)) - w0 / 2 * (r ^ n - k ^ n)) * h) ≤
      (winf * (1 - k ^ n) - w0 / 2 * (r ^ n - k ^ n)) * h

/-- (CC6.6): on the bank after n cycles, the four held-cue reads with the complete positive-part
pools are exactly the four elementary tests in r^n and k^n=(rs)^n (0 ≤ r,s ≤ 1, w₀ ≥ 0,
w_∞ ≥ w₀/2, h ≥ 0): the A, B and Q cues' pools are K₀+(2p_n+w₀k^n)h, K₀+(3c_n+2q_n)h and
K₀+(2q_n−d_n)h, P's and A's negative Q links clipped to zero. -/
theorem splitReads_iff (ha : a ≠ 0) (hd1 : (1 - β) * (2 * a ^ 2) + β * a ≠ 0) {r s : ℝ}
    (hr : Real.exp (-(m * β * a * ℓ)) = r)
    (hs : Real.exp (-(m * ((1 - β) * (2 * a ^ 2)) * ℓ)) = s) {θ K0 h w0 : ℝ} (hh : 0 ≤ h)
    (hw0 : 0 ≤ w0) (hwinf : w0 / 2 ≤ β * a / (2 * (1 - β) * a + β)) (hr1 : r ≤ 1) (hs1 : s ≤ 1)
    (n : ℕ) :
    splitReads θ K0 h ((splitCycle m β a ℓ)^[n]
        ![![w0, w0, w0, 0], ![w0, w0, w0, 0], ![w0, w0, w0, 0], ![0, 0, 0, 0]]) ↔
      splitTests θ K0 h w0 (β * a / (2 * (1 - β) * a + β)) r (r * s) n := by
  rw [splitCycle_iterate ha hd1 hr hs w0 n]
  simp only [splitReads, splitTests, cuePool, splitBank, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, max_self]
  obtain ⟨winf, hw⟩ : ∃ w, w = β * a / (2 * (1 - β) * a + β) := ⟨_, rfl⟩
  rw [← hw] at hwinf ⊢
  have hr0 : 0 ≤ r := hr ▸ (Real.exp_pos _).le
  have hs0 : 0 ≤ s := hs ▸ (Real.exp_pos _).le
  have hk0 : 0 ≤ (r * s) ^ n := pow_nonneg (mul_nonneg hr0 hs0) n
  have hk1 : (r * s) ^ n ≤ 1 :=
    pow_le_one₀ (mul_nonneg hr0 hs0) (by nlinarith [mul_le_mul hr1 hs1 hs0 zero_le_one])
  have hrn1 : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
  have hkr : (r * s) ^ n ≤ r ^ n :=
    pow_le_pow_left₀ (mul_nonneg hr0 hs0) (by nlinarith) n
  have hwinf0 : 0 ≤ winf := by linarith
  have hp : 0 ≤ winf + (w0 - winf) * (r * s) ^ n := by nlinarith
  have hq : 0 ≤ winf * (1 - (r * s) ^ n) := mul_nonneg hwinf0 (by linarith)
  have hc : 0 ≤ w0 / 2 * (r ^ n + (r * s) ^ n) := by positivity
  have hd : 0 ≤ w0 / 2 * (r ^ n - (r * s) ^ n) := mul_nonneg (by positivity) (by linarith)
  have hqd : 0 ≤ winf * (1 - (r * s) ^ n) - w0 / 2 * (r ^ n - (r * s) ^ n) := by
    have h1 : w0 / 2 * (r ^ n - (r * s) ^ n) ≤ w0 / 2 * (1 - (r * s) ^ n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : w0 / 2 * (1 - (r * s) ^ n) ≤ winf * (1 - (r * s) ^ n) :=
      mul_le_mul_of_nonneg_right hwinf (by linarith)
    linarith
  simp only [max_eq_left (mul_nonneg hp hh), max_eq_left (mul_nonneg hq hh),
    max_eq_left (mul_nonneg hc hh),
    max_eq_left (mul_nonneg (add_nonneg hq hc) hh), max_eq_left (mul_nonneg hqd hh),
    max_eq_left (mul_nonneg (mul_nonneg hw0 hk0) hh),
    max_eq_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hd) hh)]
  ring_nf

end split

end
end MindFormal
