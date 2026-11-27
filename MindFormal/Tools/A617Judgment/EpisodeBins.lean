import MindFormal.Tools.A617Judgment.EpisodeGridFinite
import Mathlib.Order.Interval.Set.Union
import Mathlib.Analysis.SpecificLimits.Basic
set_option linter.style.header false

/-! A finite collection of strictly ordered positive times is eventually
separated by uniform bins. Bin labels then preserve chronological order. -/
namespace MindFormal.A617Judgment.Episodes.Clock
noncomputable section
open Filter Set
open scoped Topology

theorem bin_cover {T t : ℝ} {n : ℕ} (hn : 0 < n)
    (ht : t ∈ Ioc 0 T) : ∃ k < n, t ∈ bin T n k := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hh : t ∈ Ioc (((0 : ℕ) : ℝ)*T/n) ((n : ℝ)*T/n) := by
    simpa [hn'] using ht
  obtain ⟨k,hk,htk⟩ := Set.mem_iUnion₂.1
    (Ioc_subset_biUnion_Ioc n (fun k : ℕ ↦ (k : ℝ)*T/n) hh)
  refine ⟨k,Finset.mem_range.1 hk,?_⟩
  simpa only [bin,Nat.cast_add,Nat.cast_one] using htk

open Classical in
def binLabel (T : ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  if h : ∃ k < n, t ∈ bin T n k then h.choose else 0

theorem binLabel_spec {T t : ℝ} {n : ℕ} (hn : 0 < n)
    (ht : t ∈ Ioc 0 T) : binLabel T n t < n ∧ t ∈ bin T n (binLabel T n t) := by
  have hh := bin_cover hn ht
  simp only [binLabel,dite_eq_left hh]
  exact hh.choose_spec

theorem bin_unique {T t : ℝ} (hT : 0 < T) {n k l : ℕ} (hn : 0 < n)
    (htk : t ∈ bin T n k) (htl : t ∈ bin T n l) : k = l := by
  have hw : 0 < T/(n : ℝ) := div_pos hT (Nat.cast_pos.mpr hn)
  simp only [bin,mul_div_assoc] at htk htl
  rcases lt_trichotomy k l with h | h | h
  · have hkl : (k : ℝ)+1 ≤ l := by exact_mod_cast h
    have hb := mul_le_mul_of_nonneg_right hkl hw.le
    exfalso
    nlinarith [htk.2,htl.1]
  · exact h
  · have hlk : (l : ℝ)+1 ≤ k := by exact_mod_cast h
    have hb := mul_le_mul_of_nonneg_right hlk hw.le
    exfalso
    nlinarith [htl.2,htk.1]

theorem binLabel_eq_iff {T t : ℝ} (hT : 0 < T) {n k : ℕ} (hn : 0 < n)
    (ht : t ∈ Ioc 0 T) : binLabel T n t = k ↔ t ∈ bin T n k := by
  have hs := binLabel_spec hn ht
  constructor
  · intro h
    simpa only [h] using hs.2
  · exact bin_unique hT hn hs.2

theorem binLabel_lt {T t u : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n)
    (ht : t ∈ Ioc 0 T) (hu : u ∈ Ioc 0 T) (hgap : T / n < u - t) :
    binLabel T n t < binLabel T n u := by
  have ht' := (binLabel_spec hn ht).2
  have hu' := (binLabel_spec hn hu).2
  have hw : 0 ≤ T/(n : ℝ) := div_nonneg hT.le (Nat.cast_nonneg n)
  simp only [bin,mul_div_assoc] at ht' hu'
  by_contra h
  have hlabels : (binLabel T n u : ℝ) ≤ binLabel T n t := by
    exact_mod_cast Nat.le_of_not_gt h
  have hb := mul_le_mul_of_nonneg_right hlabels hw
  nlinarith [ht'.1,hu'.2]

theorem eventually_list {α : Type*} (L : List α) (p : α → ℕ → Prop)
    (hp : ∀ e ∈ L, ∀ᶠ n in atTop, p e n) :
    ∀ᶠ n in atTop, ∀ e ∈ L, p e n := by
  induction L with
  | nil => exact Filter.Eventually.of_forall (by simp)
  | cons e L ih =>
    filter_upwards [hp e (List.mem_cons_self),
      ih (fun f hf ↦ hp f (List.mem_cons_of_mem _ hf))] with n he hL
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact he
    · exact hL f hf

theorem bins_eventually_separate {I : Type*} (events : List (FiniteJumps.Event I)) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ e ∈ events, ∀ f ∈ events,
      e.1 < f.1 → T/(n+1 : ℕ) < f.1-e.1 := by
  apply eventually_list events
  intro e _
  apply eventually_list events
  intro f _
  by_cases hef : e.1 < f.1
  · have hl : Tendsto (fun n : ℕ ↦ T/(n+1 : ℕ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
    exact (hl.eventually (eventually_lt_nhds (sub_pos.mpr hef))).mono fun n hn _ ↦ hn
  · exact Filter.Eventually.of_forall fun _ h ↦ (hef h).elim

end
end MindFormal.A617Judgment.Episodes.Clock
