import MindFormal.Chapters.Ch10.L82.PrimitiveNativeRead

set_option linter.style.header false
set_option linter.style.whitespace false

/-! The complete provisional-box raw-input and shared-pool calculation
for an ordinary CR0 block. Every relation, trace, current value and native
focus coordinate is retained. Closing this provisional box and composing
the literal paper routine are still separate ordinary obligations. -/
namespace MindFormal.Logic.L82.Paper
noncomputable section
open Set
open scoped BigOperators
attribute [local instance] Classical.decEq

variable {N : ℕ}

def bareSignal (foreground : Finset (Fin N)) (i : Fin N) : ℝ :=
  if i∈foreground then foregroundRaw N else 1

theorem bare_signal_sum (foreground : Finset (Fin N)) :
    (∑ i,bareSignal foreground i)=(N:ℝ)+4*N*foreground.card := by
  have he (i : Fin N) : bareSignal foreground i=1+if i∈foreground then (4:ℝ)*N else 0 := by
    unfold bareSignal foregroundRaw
    split_ifs <;> ring
  simp_rw [he]
  simp [Finset.sum_add_distrib,Finset.sum_ite_mem,mul_comm]

theorem bare_signal_totals (foreground : Finset (Fin N))
    (hl : 1 ≤ foreground.card) (hu : foreground.card ≤ 2) :
    5*(N:ℝ) ≤ ∑ i,bareSignal foreground i ∧
      (∑ i,bareSignal foreground i) ≤ 9*(N:ℝ) := by
  rw [bare_signal_sum]
  have hc₁ : (1:ℝ) ≤ foreground.card := by exact_mod_cast hl
  have hc₂ : (foreground.card:ℝ) ≤ 2 := by exact_mod_cast hu
  have hn : (0:ℝ) ≤ N := by positivity
  constructor <;> nlinarith

theorem row_prediction_bound {K : ℝ} (hK : 0 ≤ K) (W x : Fin N → ℝ)
    (hW : ∀ j,|W j| ≤ 2*K) (hx : ∀ j,|x j| ≤ 2) :
    |∑ j,W j*x j| ≤ 4*N*K := by
  calc
    _ ≤ ∑ j,|W j*x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N,(4*K) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have h := mul_le_mul (hW j) (hx j) (abs_nonneg _) (by positivity : 0 ≤ 2*K)
      nlinarith
    _ = _ := by simp; ring

/-- This discrepancy pays drive, residue, every incoming link and the
full activity vector. No scalar winner or fixed value is substituted. -/
theorem computational_raw_discrepancy (P : ComputationalParameters N)
    (u q : Fin N → ℝ) (s : PhysicalState N 2 Unit Unit) {K : ℝ}
    (hK : 0 ≤ K) (hu : ∀ i,0 ≤ u i) (hq : ∀ i,q i∈({0,1}:Set ℝ))
    (hx : ∀ i,mindActivity s.val i ≤ 2)
    (hr : ∀ i,mindTrace s.val i () ≤ 2)
    (hW : ∀ i j,|mindRelation s.val i j| ≤ 2*K) (i : Fin N) :
    |rawInput (fun j ↦ P.mind.drive (u j) (q j) (mindValue s.val j))
      (fun j ↦ P.mind.residue (mindTrace s.val j)) (mindRelation s.val)
      (mindActivity s.val) i-sensoryGain N*u i| ≤ 4*N*K+5*P.χ := by
  have hd := computational_drive_bounds N P.χ_pos.le (hu i) (hq i) (mindValue s.val i)
  have hs := row_prediction_bound hK (mindRelation s.val i) (mindActivity s.val) (hW i)
    (fun j ↦ by rw [abs_of_nonneg (s.property.1 j)]; exact hx j)
  have hres : 0 ≤ P.χ*mindTrace s.val i () ∧ P.χ*mindTrace s.val i () ≤ 2*P.χ := by
    have hnon := s.property.2 i ()
    constructor
    · exact mul_nonneg P.χ_pos.le hnon
    · nlinarith [hr i]
  change |computationalDrive N P.χ (u i) (q i) (mindValue s.val i)+
    P.χ*mindTrace s.val i ()+(∑ j,mindRelation s.val i j*mindActivity s.val j)-
      sensoryGain N*u i| ≤ _
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp hs).2]⟩

theorem code_bare_signal (n : ℕ) (foreground : Finset (Fin (n+4))) (i : Fin (n+4)) :
    sensoryGain (n+4)*sensoryCode n foreground i=bareSignal foreground i := by
  have hg := (sensory_gain_positive (n+4)).ne'
  unfold sensoryCode bareSignal foregroundRaw sensoryGain at *
  split_ifs
  · ring
  · field_simp

/-- Uniform per-content discrepancy bounds charge the full pool. -/
theorem pool_from_raw (foreground : Finset (Fin N)) (hl : 1 ≤ foreground.card)
    (hu : foreground.card ≤ 2) (raw : Fin N → ℝ)
    (hraw : ∀ i,|raw i-bareSignal foreground i|<1/8) :
    (∀ i,0<raw i) ∧
      1+5*(N:ℝ)-(N:ℝ)/8 ≤ pool 1 raw ∧ pool 1 raw ≤ 1+9*(N:ℝ)+(N:ℝ)/8 := by
  have hb := bare_signal_totals foreground hl hu
  have hpos (i : Fin N) : 0<raw i := by
    have hd := (abs_lt.mp (hraw i)).1
    have he : 1 ≤ bareSignal foreground i := by
      unfold bareSignal foregroundRaw
      split_ifs <;> nlinarith [show (0:ℝ) ≤ N by positivity]
    linarith
  have hs : |(∑ i,raw i)-(∑ i,bareSignal foreground i)| ≤ (N:ℝ)/8 := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      (∑ i,|raw i-bareSignal foreground i|) ≤ ∑ _i : Fin N,(1/8:ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (hraw i).le
      _ = _ := by simp; ring
  refine ⟨hpos,?_,?_⟩
  · unfold pool
    linarith [(abs_le.mp hs).1]
  · unfold pool
    linarith [(abs_le.mp hs).2]

theorem all_targets_from_raw (foreground : Finset (Fin N))
    (hN : (4:ℝ) ≤ N) (hl : 1 ≤ foreground.card) (hu : foreground.card ≤ 2)
    (raw : Fin N → ℝ) (hraw : ∀ i,|raw i-bareSignal foreground i|<1/8) :
    (∀ i,2*activityRoom N<normalizedTarget 1 (activityFloor N) raw i) ∧
      (∀ i∈foreground,(41/100:ℝ)<normalizedTarget 1 (activityFloor N) raw i) ∧
      (∀ i,i∉foreground → normalizedTarget 1 (activityFloor N) raw i<12/100) := by
  have hp := pool_from_raw foreground hl hu raw hraw
  have hpool := full_pool_bounds hN hp.2.1 hp.2.2
  refine ⟨?_,?_,?_⟩
  · intro i
    have hbare : (1:ℝ) ≤ bareSignal foreground i := by
      unfold bareSignal foregroundRaw
      split_ifs <;> nlinarith [show (0:ℝ) ≤ N by positivity]
    have hri : (7/8:ℝ)<raw i := by linarith [(abs_lt.mp (hraw i)).1]
    exact minimum_target hN hri hpool.1 hpool.2.2
  · intro i hi
    have hri : 4*(N:ℝ)<raw i := by
      have hd := (abs_lt.mp (hraw i)).1
      simp only [bareSignal,hi,ite_true,foregroundRaw] at hd
      linarith
    exact foreground_target hN hri hpool.1 hpool.2.2
  · intro i hi
    have hri : raw i<9/8 := by
      have hd := (abs_lt.mp (hraw i)).2
      simp only [bareSignal,hi,ite_false] at hd
      linarith
    exact background_target hN hri hpool.1 hpool.2.1

/-- On the source's provisional box, the actual full target satisfies
all three CR0.3 clearances. The remaining row and activity stop closure
must establish this box on the native unit interval, not assume it. -/
theorem actual_fixed_targets (n : ℕ) (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hdata : G.data=(fixedParameters n).mind.drift) (t : ℝ)
    (foreground : Finset (Fin (n+4))) (hl : 1 ≤ foreground.card) (hu : foreground.card ≤ 2)
    (hinput : G.input t=sensoryCode n foreground)
    (hx : ∀ i,G.x t i ≤ 2) (hr : ∀ i,G.r t i () ≤ 2)
    (hW : ∀ i j,|G.W t i j| ≤ 2*preparedRowRadius n) :
    (∀ i,2*activityRoom (n+4)<G.target i t) ∧
      (∀ i∈foreground,(41/100:ℝ)<G.target i t) ∧
      (∀ i,i∉foreground → G.target i t<12/100) := by
  let P := fixedParameters n
  let raw := fun i ↦ rawInput
    (fun j ↦ P.mind.drive (G.input t j) (G.pulse t j) (mindValue (G.state t) j))
    (fun j ↦ P.mind.residue (mindTrace (G.state t) j))
    (mindRelation (G.state t)) (mindActivity (G.state t)) i
  have hN : (4:ℝ) ≤ n+4 := by exact_mod_cast (show 4 ≤ n+4 by omega)
  have hsmall := raw_discrepancy_small hN (prepared_radius_bound n)
    (prepared_read_scale_bounds n).2
  have hunon : ∀ j,0 ≤ G.input t j := by
    intro j
    rw [hinput]
    exact (sensory_code_bounds n foreground j).1.le
  have hraw (i : Fin (n+4)) : |raw i-bareSignal foreground i|<1/8 := by
    have h := computational_raw_discrepancy P (G.input t) (G.pulse t) (G.realPath t)
      (prepared_radius_positive n).le hunon
      (G.pulse_mem t) hx hr hW i
    change |raw i-sensoryGain (n+4)*G.input t i| ≤ _ at h
    rw [hinput,code_bare_signal] at h
    apply h.trans_lt
    simpa only [P,fixedParameters,Nat.cast_add,Nat.cast_ofNat] using hsmall
  have hJ : G.J t=raw := by
    funext i
    change G.data.transform.ψ _=raw i
    rw [hdata]
    change max (raw i) 0=raw i
    exact max_eq_left (((pool_from_raw foreground hl hu raw hraw).1 i).le)
  have htarg (i : Fin (n+4)) : G.target i t=
      normalizedTarget 1 (activityFloor (n+4)) raw i := by
    change normalizedTarget G.data.activity.σ G.data.activity.g (G.J t) i=_
    rw [hJ,hdata]
    change normalizedTarget 1 (activityFloor (↑(n+4))) raw i=_
    simp only [Nat.cast_add,Nat.cast_ofNat]
  have ht := all_targets_from_raw foreground (by simp) hl hu raw hraw
  simpa only [htarg,Nat.cast_add,Nat.cast_ofNat] using ht

end
end MindFormal.Logic.L82.Paper
