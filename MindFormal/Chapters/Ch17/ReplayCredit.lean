import MindFormal.Chapters.Ch17.ReplayAccounting
set_option linter.style.header false

namespace MindFormal.Replay
noncomputable section
open Set MeasureTheory
open scoped BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def cueValue (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (o : Fin N) (a : T) (t : ℝ) : ℝ := ∑ b, ell a b * G.data.η b * G.v t o b a

def cueRate (G : PhysicalGlobalData N n T Λ) (o : Fin N) (a : T) (t : ℝ) : ℝ :=
  G.dp t o - G.p t o / G.data.τ a

def cueDensity (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j o : Fin N) (t : ℝ) : ℝ :=
  eligibility G i j t * ∑ a, cueRate G o a t * cueValue G ell o a t

def restDensity (G : PhysicalGlobalData N n T Λ) (ell : T → Fin n → ℝ)
    (i j o : Fin N) (t : ℝ) : ℝ :=
  eligibility G i j t * ∑ a, ∑ b, ell a b * G.data.η b *
    (G.reward t b + ∑ k ∈ Finset.univ.erase o, cueRate G k a t * G.v t k b a)

/-- The full identity response splits one cue from every other prediction
and the original primary reward. All horizons and rates are retained. -/
theorem secondary_density (G : PhysicalGlobalData N n T Λ)
    (identity_response : ∀ z, G.data.response z = z)
    (ell : T → Fin n → ℝ) (i j o : Fin N) (t : ℝ) :
    eligibility G i j t * surprise G ell t =
      cueDensity G ell i j o t + restDensity G ell i j o t := by
  classical
  unfold surprise cueDensity restDensity cueValue
  simp only [identity_response, assembledResidual]
  have hsum (a : T) (b : Fin n) :
      (∑ k, (assembledPresenceRate G.data (G.state t) k -
        G.data.presence (mindTrace (G.state t) k) / G.data.τ a) *
          mindValue (G.state t) k b a) =
        cueRate G o a t * G.v t o b a +
          ∑ k ∈ Finset.univ.erase o, cueRate G k a t * G.v t k b a :=
    (Finset.add_sum_erase Finset.univ
      (fun k ↦ cueRate G k a t * G.v t k b a) (Finset.mem_univ o)).symm
  simp_rw [hsum]
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [PhysicalGlobalData.reward]
  ring

/-- SA4 on the complete history. Integrability is the entry's finite or
stopped integral condition, not an assumed credit or score conclusion. -/
theorem secondary_credit (G : PhysicalGlobalData N n T Λ)
    (identity_response : ∀ z, G.data.response z = z)
    (ell : T → Fin n → ℝ) (i j o : Fin N) {H : ℝ} (hH : 0 ≤ H)
    (hcue : IntervalIntegrable (cueDensity G ell i j o) volume 0 H)
    (hrest : IntervalIntegrable (restDensity G ell i j o) volume 0 H) :
    values G ell i j H - values G ell i j 0 =
      (∫ t in (0 : ℝ)..H, cueDensity G ell i j o t) +
      (∫ t in (0 : ℝ)..H, restDensity G ell i j o t) +
      Transactions.ownershipNoise G ell i j H := by
  have he := value_accounting G ell i j hH
  simp_rw [secondary_density G identity_response ell i j o] at he
  rw [intervalIntegral.integral_add hcue hrest] at he
  linarith

omit [Fintype T] in
/-- A nonprimary display cannot create another primary reward channel. -/
theorem no_second_primary {J : Type*}
    (I : EquationInstance N n T Λ J) (o : Fin N) (ho : o ∉ I.primary)
    (u : Fin N → ℝ) (amount : ℝ) :
    I.drift.reward (Function.update u o amount) = I.drift.reward u := by
  classical
  rw [instance_reward_primary, instance_reward_primary]
  congr 1
  funext b
  have hb : b.val ≠ o := by
    intro he
    apply ho
    rw [← he]
    exact b.property
  exact Function.update_of_ne hb amount u

theorem growth_bound {E F S : ℝ → ℝ} {H e f s : ℝ}
    (hH : 0 ≤ H) (he : 0 ≤ e) (hf : 0 ≤ f) (hs : 0 ≤ s)
    (hlower : ∀ t ∈ Icc 0 H, e ≤ E t ∧ f ≤ F t ∧ s ≤ S t)
    (hi : IntervalIntegrable (fun t ↦ E t * F t * S t) volume 0 H) :
    H * e * f * s ≤ ∫ t in (0 : ℝ)..H, E t * F t * S t := by
  have h := intervalIntegral.integral_mono_on hH
    (intervalIntegrable_const (c := e * f * s)) hi (fun t ht ↦ by
      obtain ⟨hE,hF,hS⟩ := hlower t ht
      exact mul_le_mul (mul_le_mul hE hF hf (he.trans hE)) hS hs
        (mul_nonneg (he.trans hE) (hf.trans hF)))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc] using h

theorem maintained_cue (G : PhysicalGlobalData N n T Λ) (o : Fin N) (a : T)
    (t : ℝ) (hτ : 0 < G.data.τ a) (hC : 0 < G.p t o) (held : G.dp t o = 0) :
    cueRate G o a t = -G.p t o / G.data.τ a ∧ cueRate G o a t < 0 := by
  unfold cueRate
  rw [held, zero_sub, neg_div]
  exact ⟨rfl, neg_lt_zero.mpr (div_pos hC hτ)⟩

/-- A maintained positive cue has negative integrated secondary credit when
eligibility and the signed cue value stay positive on a positive interval. -/
theorem maintained_credit (G : PhysicalGlobalData N n T Λ) (o i j : Fin N)
    (a : T) (ell : T → Fin n → ℝ) {H : ℝ} (hH : 0 < H)
    (hτ : 0 < G.data.τ a)
    (held : ∀ t ∈ Ioo 0 H, G.dp t o = 0)
    (positive : ∀ t ∈ Ioo 0 H,
      0 < eligibility G i j t ∧ 0 < G.p t o ∧ 0 < cueValue G ell o a t)
    (hi : IntervalIntegrable (fun t ↦
      eligibility G i j t * cueRate G o a t * cueValue G ell o a t) volume 0 H) :
    (∀ t ∈ Ioo 0 H, cueRate G o a t = -G.p t o / G.data.τ a) ∧
    (∫ t in (0 : ℝ)..H,
      eligibility G i j t * cueRate G o a t * cueValue G ell o a t) < 0 := by
  refine ⟨fun t ht ↦ (maintained_cue G o a t hτ (positive t ht).2.1 (held t ht)).1, ?_⟩
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on hi.neg (fun t ht ↦ by
    have hn := (maintained_cue G o a t hτ (positive t ht).2.1 (held t ht)).2
    have hd := mul_neg_of_pos_of_neg (positive t ht).1 hn
    exact neg_pos.mpr (mul_neg_of_neg_of_pos hd (positive t ht).2.2)) hH
  change 0 < ∫ t in (0 : ℝ)..H,
    -(eligibility G i j t * cueRate G o a t * cueValue G ell o a t) at hp
  rw [intervalIntegral.integral_neg] at hp
  linarith

end
end MindFormal.Replay
