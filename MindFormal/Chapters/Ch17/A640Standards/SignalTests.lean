import MindFormal.Chapters.Ch17.A640Standards.MenuGameTests

set_option linter.style.header false

namespace MindFormal.A640Standards
noncomputable section
open Set MeasureTheory ProbabilityTheory GroupsWorld NativeRows
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Ω A J X S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace S] [Fintype A] {N n : A → ℕ} {V Λ : A → Type*}
  [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
  {B : J → ℝ≥0 → Ω → ℝ} {hB : BrownianFiltration μ ℱ B}
  (E : CompleteExperiment (A := A) (N := N) (n := n) (V := V) (Λ := Λ) hB)
  (p : EncounterProtocol (Ω := Ω) (A := A) (N := N) (n := n)
    (V := V) (Λ := Λ) (X := X))
  (π : Measure X) [IsProbabilityMeasure π]
  {C : A → Type*} [∀ i, Fintype (C i)]
  [∀ i, MeasurableSpace (C i)] [∀ i, MeasurableSingletonClass (C i)]
  (decode : (i : A) → Fin (N i) → Option (C i)) (fallback : (i : A) → C i)

def nativeProfile : OfferRecord A N n V Λ Unit → ((i : A) → C i) :=
  fun r i ↦ (EncounterProtocol.menuRead decode (p.actRead r) i).getD (fallback i)

omit [Fintype A] [∀ a, Fintype (V a)] [∀ a, Fintype (Λ a)] [∀ i, Fintype (C i)]
  [∀ i, MeasurableSingletonClass (C i)] in
theorem nativeProfile_measurable [Finite A] : Measurable (nativeProfile p decode fallback) := by
  let : Fintype A := Fintype.ofFinite A
  exact (measurable_of_countable (fun r : NativeMark A N Unit ↦
    fun i ↦ (EncounterProtocol.menuRead decode r i).getD (fallback i))).comp
      p.actRead_measurable

/-- The free flag is part of the complete record, including when its
signal space is infinite. Missing/off-menu acts have a separate zero test. -/
def freePayoff (u : ((i : A) → C i) → ℝ)
    (profile : OfferRecord A N n V Λ Unit → ((i : A) → C i))
    (r : OfferRecord A N n V Λ Unit) : ℝ := if p.free r then u (profile r) else 0

omit [∀ i, Fintype (C i)] in
theorem freePayoff_integrable [∀ i, Finite (C i)] (u : ((i : A) → C i) → ℝ)
    (profile : OfferRecord A N n V Λ Unit → ((i : A) → C i))
    (hm : Measurable profile) : Integrable (freePayoff p u profile) (p.kernel E ∘ₘ π) := by
  let (i : A) : Fintype (C i) := Fintype.ofFinite (C i)
  have h : Measurable (freePayoff p u profile) :=
    (measurable_of_countable (fun z : Bool × ((i : A) → C i) ↦
      if z.1 then u z.2 else 0)).comp (p.free_measurable.prodMk hm)
  apply Integrable.of_bound h.aestronglyMeasurable (∑ s, |u s|)
  apply Filter.Eventually.of_forall
  intro r
  dsimp [freePayoff]
  split_ifs
  · simpa only [Real.norm_eq_abs] using
      Finset.single_le_sum (fun s _ ↦ abs_nonneg (u s)) (Finset.mem_univ (profile r))
  · simpa only [abs_zero] using Finset.sum_nonneg
      (fun s (_ : s ∈ Finset.univ) ↦ abs_nonneg (u s))

def NativeSignalObedience (_positive : 0 < (p.marks E π).accepted Prod.fst)
    (u : A → ((i : A) → C i) → ℝ)
    (signal : OfferRecord A N n V Λ Unit → S) : Prop :=
  p.menuInvalid E π decode ∧ ∀ i (d : S → C i), Measurable d →
    (∫ r, freePayoff p (u i)
      (fun r ↦ Function.update (nativeProfile p decode fallback r) i (d (signal r))) r
        ∂(p.kernel E ∘ₘ π))/(p.marks E π).accepted Prod.fst ≤
    (∫ r, freePayoff p (u i) (nativeProfile p decode fallback) r
        ∂(p.kernel E ∘ₘ π))/(p.marks E π).accepted Prod.fst

/-- Correlated play tests every recommendation/replacement and every
randomized recommendation deviation. A richer declared signal requires
every measurable deviation from that signal, on the complete native law.
The positive free denominator is retained before clearing the inequality. -/
@[clause "19.22" 31]
theorem result_19_22_31_L641
    (positive : 0 < (p.marks E π).accepted Prod.fst)
    (u : A → ((i : A) → C i) → ℝ)
    (signal : OfferRecord A N n V Λ Unit → S) (hs : Measurable signal) :
    (MenuCorrelated E p π decode positive fallback u ↔
      p.menuInvalid E π decode ∧ ∀ i (q : C i → C i → ℝ), (∀ a b, 0 ≤ q a b) →
        0 ≤ ∑ a, ∑ b, q a b*(p.menuLaw E π decode positive fallback).gain u i a b) ∧
    (NativeSignalObedience E p π decode fallback positive u signal ↔
      p.menuInvalid E π decode ∧ ∀ i (d : S → C i), Measurable d →
        0 ≤ ∫ r, freePayoff p (u i) (nativeProfile p decode fallback) r -
          freePayoff p (u i)
            (fun r ↦ Function.update (nativeProfile p decode fallback r) i (d (signal r))) r
              ∂(p.kernel E ∘ₘ π)) := by
  refine ⟨menu_correlated_tests E p π decode positive fallback u,?_⟩
  have hactual := nativeProfile_measurable p decode fallback
  have equivalence (i : A) (d : S → C i) (hd : Measurable d) :
      ((∫ r, freePayoff p (u i)
          (fun r ↦ Function.update (nativeProfile p decode fallback r) i (d (signal r))) r
            ∂(p.kernel E ∘ₘ π))/(p.marks E π).accepted Prod.fst ≤
        (∫ r, freePayoff p (u i) (nativeProfile p decode fallback) r
            ∂(p.kernel E ∘ₘ π))/(p.marks E π).accepted Prod.fst) ↔
      0 ≤ ∫ r, freePayoff p (u i) (nativeProfile p decode fallback) r -
        freePayoff p (u i)
          (fun r ↦ Function.update (nativeProfile p decode fallback r) i (d (signal r))) r
            ∂(p.kernel E ∘ₘ π) := by
    have hm : Measurable (fun r ↦ Function.update (nativeProfile p decode fallback r) i
        (d (signal r))) := measurable_update'.comp (hactual.prodMk (hd.comp hs))
    rw [integral_sub (freePayoff_integrable E p π (u i) _ hactual)
      (freePayoff_integrable E p π (u i) _ hm),div_le_div_iff_of_pos_right positive]
    exact sub_nonneg.symm
  unfold NativeSignalObedience
  exact and_congr_right (fun _ ↦ forall_congr' (fun i ↦ forall_congr' (fun d ↦
    imp_congr_right (fun hd ↦ equivalence i d hd))))

end
end MindFormal.A640Standards
