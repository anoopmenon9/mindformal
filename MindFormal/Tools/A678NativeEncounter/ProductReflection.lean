import MindFormal.Tools.CountableContinuationRepair.Corridor
import Mathlib.MeasureTheory.SpecificCodomains.Pi

set_option linter.style.header false

namespace MindFormal.A678NativeEncounter
noncomputable section
open Set MeasureTheory CountableContinuationRepair
open scoped Topology

def canonicalNormal {H : ℝ} {hH : 0 ≤ H} {K : Type*}
    {lo hi : K → Option ℝ} {x : C(HorizonTime H, K → ℝ)}
    (p : NormalPath hH lo hi x) (r : K → Bool)
    (hl : ∀ i, r i = true → lo i = some 0) (hu : ∀ i, hi i = none)
    (hz : ∀ t i, r i = false → p.correction t i = 0) :
    NormalPath hH (fun i ↦ if r i then some 0 else none) (fun _ ↦ none) x where
  lower := p.lower
  upper := p.upper
  lower_mono := p.lower_mono
  upper_mono := p.upper_mono
  lower_zero := p.lower_zero
  upper_zero := p.upper_zero
  lower_range := by
    intro i b hb t
    cases hr : r i
    · simp [hr] at hb
    · have hb0 : b = 0 := by simpa [hr] using hb.symm
      subst b
      exact p.lower_range i 0 (hl i hr) t
  upper_range := by intro i b hb; cases hb
  lower_absent := by
    intro i hb t
    cases hr : r i
    · have hh := hz t i hr
      simpa only [NormalPath.correction, ContinuousMap.sub_apply, Pi.sub_apply,
        p.upper_absent i (hu i) t, sub_zero] using hh
    · simp [hr] at hb
  upper_absent := fun i _ ↦ p.upper_absent i (hu i)
  lower_support := by
    intro i b hb s t hst hp
    cases hr : r i
    · simp [hr] at hb
    · have hb0 : b = 0 := by simpa [hr] using hb.symm
      subst b
      exact p.lower_support i 0 (hl i hr) s t hst hp
  upper_support := by intro i b hb; cases hb

variable {A : Type*} {I : A → Type*} [Fintype A] [∀ a, Fintype (I a)]

def flatten (z : (a : A) → I a → ℝ) : (Σ a, I a) → ℝ := fun i ↦ z i.1 i.2

def productPath {H : ℝ} (x : (a : A) → C(HorizonTime H, I a → ℝ)) :
    C(HorizonTime H, (Σ a, I a) → ℝ) :=
  ⟨fun t ↦ flatten (fun a ↦ x a t), continuous_pi fun i ↦
    (continuous_apply i.2).comp (x i.1).continuous⟩

def productNormal {H : ℝ} {hH : 0 ≤ H}
    {lo hi : (a : A) → I a → Option ℝ}
    {x : (a : A) → C(HorizonTime H, I a → ℝ)}
    (p : (a : A) → NormalPath hH (lo a) (hi a) (x a)) :
    NormalPath hH (fun i : Σ a, I a ↦ lo i.1 i.2)
      (fun i : Σ a, I a ↦ hi i.1 i.2) (productPath x) where
  lower := productPath (fun a ↦ (p a).lower)
  upper := productPath (fun a ↦ (p a).upper)
  lower_mono i := (p i.1).lower_mono i.2
  upper_mono i := (p i.1).upper_mono i.2
  lower_zero := funext fun i ↦ congrFun (p i.1).lower_zero i.2
  upper_zero := funext fun i ↦ congrFun (p i.1).upper_zero i.2
  lower_range i := (p i.1).lower_range i.2
  upper_range i := (p i.1).upper_range i.2
  lower_absent i := (p i.1).lower_absent i.2
  upper_absent i := (p i.1).upper_absent i.2
  lower_support i := (p i.1).lower_support i.2
  upper_support i := (p i.1).upper_support i.2

theorem product_integrable {H : ℝ} (f : (a : A) → ℝ → I a → ℝ)
    (hf : ∀ a, IntervalIntegrable (f a) volume 0 H) :
    IntervalIntegrable (fun t ↦ flatten (fun a ↦ f a t)) volume 0 H := by
  constructor <;> apply Integrable.of_eval <;> intro i
  · exact (hf i.1).1.eval i.2
  · exact (hf i.1).2.eval i.2

theorem product_equation {H : ℝ} (hH : 0 ≤ H)
    (lo hi : (a : A) → I a → Option ℝ) (f : (a : A) → ℝ → I a → ℝ)
    (hf : ∀ a, IntervalIntegrable (f a) volume 0 H)
    (z : (a : A) → I a → ℝ)
    (w x : (a : A) → C(HorizonTime H, I a → ℝ))
    (p : (a : A) → NormalPath hH (lo a) (hi a) (x a))
    (he : ∀ a t, x a t = forcingInput hH (f a) (hf a) (z a) (w a) t +
      (p a).correction t) :
    ∀ t, productPath x t =
      forcingInput hH (fun s ↦ flatten (fun a ↦ f a s)) (product_integrable f hf)
        (flatten z) (productPath w) t + (productNormal p).correction t := by
  intro t
  funext i
  have hs : uIcc (0 : ℝ) (t : ℝ) ⊆ uIcc 0 H := by
    rw [uIcc_of_le t.property.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl t.property.2
  have hflat := (ContinuousLinearMap.proj i : ((Σ a, I a) → ℝ) →L[ℝ] ℝ)
    |>.intervalIntegral_comp_comm ((product_integrable f hf).mono_set hs)
  have hmem := (ContinuousLinearMap.proj i.2 : (I i.1 → ℝ) →L[ℝ] ℝ)
    |>.intervalIntegral_comp_comm ((hf i.1).mono_set hs)
  have hh := congrFun (he i.1 t) i.2
  dsimp only [forcingInput, horizonPrimitive, productPath, flatten, NormalPath.correction,
    productNormal,
    ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.proj_apply] at hh hflat hmem ⊢
  change x i.1 t i.2 = z i.1 i.2 +
    (∫ s in (0 : ℝ)..(t : ℝ), flatten (fun a ↦ f a s)) i + w i.1 t i.2 +
      ((p i.1).lower t i.2 - (p i.1).upper t i.2)
  change x i.1 t i.2 = z i.1 i.2 + (∫ s in (0 : ℝ)..(t : ℝ), f i.1 s) i.2 +
    w i.1 t i.2 + ((p i.1).lower t i.2 - (p i.1).upper t i.2) at hh
  rw [← hflat]
  rw [← hmem] at hh
  exact hh

end
end MindFormal.A678NativeEncounter
