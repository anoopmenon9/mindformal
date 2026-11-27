import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MindFormal.Tools.ReceiptTiming.LinearSystem
import Mathlib.Analysis.ODE.ExistUnique

set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.A641Awareness
noncomputable section
open scoped BigOperators NNReal
variable {I : Type*} [Fintype I]

def overlap (C X : I → ℝ) : ℝ := ∑ j,C j*X j
def prediction (X w : I → ℝ) : ℝ := ∑ j,X j*w j
def expQuotient (b S t : ℝ) : ℝ := if S=0 then -b*t else (Real.exp (-b*S*t)-1)/S
def rankOneFlow (a b : ℝ) (C X : I → ℝ) (t : ℝ) (w : I → ℝ) (i : I) : ℝ :=
  Real.exp (-a*t)*(w i+expQuotient b (overlap C X) t*C i*prediction X w)

theorem expQuotient_identity (b S t : ℝ) :
    1+S*expQuotient b S t=Real.exp (-b*S*t) := by
  by_cases hs : S=0
  · simp [expQuotient,hs]
  · simp only [expQuotient,ite_eq_right hs]
    field_simp
    ring

theorem expQuotient_deriv (b S t : ℝ) :
    HasDerivAt (expQuotient b S) (-b*Real.exp (-b*S*t)) t := by
  by_cases hs : S=0
  · convert (hasDerivAt_id t).const_mul (-b) using 1
    · funext r;simp [expQuotient,hs]
    · simp [hs]
  · have hh := (((hasDerivAt_id t).const_mul (-b*S)).exp.sub_const 1).div_const S
    dsimp only [id_eq] at hh
    convert hh using 1
    · funext r;simp [expQuotient,hs]
    · field_simp

theorem prediction_rankOne (a b : ℝ) (C X w : I → ℝ) (t : ℝ) :
    prediction X (rankOneFlow a b C X t w)=
      Real.exp (-a*t)*Real.exp (-b*overlap C X*t)*prediction X w := by
  have he := expQuotient_identity b (overlap C X) t
  unfold prediction rankOneFlow
  simp only [mul_add,Finset.sum_add_distrib]
  simp_rw [show ∀ j,X j*(Real.exp (-a*t)*w j)=
    Real.exp (-a*t)*(X j*w j) by intro j;ring]
  simp_rw [show ∀ j,X j*(Real.exp (-a*t)*
      (expQuotient b (overlap C X) t*C j*prediction X w))=
    (Real.exp (-a*t)*expQuotient b (overlap C X) t*prediction X w)*(C j*X j)
      by intro j;ring]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  change Real.exp (-a*t)*prediction X w+
    (Real.exp (-a*t)*expQuotient b (overlap C X) t*prediction X w)*overlap C X=_
  rw [← he]
  unfold prediction
  ring

theorem rankOneFlow_deriv (a b : ℝ) (C X w : I → ℝ) (t : ℝ) (i : I) :
    HasDerivAt (fun s ↦ rankOneFlow a b C X s w i)
      (-a*rankOneFlow a b C X t w i-b*C i*prediction X (rankOneFlow a b C X t w)) t := by
  have hh := (((hasDerivAt_id t).const_mul (-a)).exp).mul
    ((((expQuotient_deriv b (overlap C X) t).mul_const (C i)).mul_const
      (prediction X w)).const_add (w i))
  dsimp only [id_eq] at hh
  convert hh using 1
  · funext s;rfl
  · rw [prediction_rankOne]
    unfold rankOneFlow
    ring

def heldRowMap (a b e : ℝ) (C X w : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  let star := fun j ↦ C j*(b*e+a)/(a+b*overlap C X)
  star i+rankOneFlow a b C X t (w-star) i

theorem heldRowMap_initial (a b e : ℝ) (C X w : I → ℝ) :
    heldRowMap a b e C X w 0=w := by
  ext i
  simp [heldRowMap,rankOneFlow,expQuotient,Pi.sub_apply]

theorem heldRowMap_deriv (a b e : ℝ) (C X w : I → ℝ)
    (hden : a+b*overlap C X ≠ 0) (t : ℝ) (i : I) :
    HasDerivAt (fun s ↦ heldRowMap a b e C X w s i)
      (b*C i*(e-prediction X (heldRowMap a b e C X w t))+
        a*(C i-heldRowMap a b e C X w t i)) t := by
  let star := fun j ↦ C j*(b*e+a)/(a+b*overlap C X)
  have hp : prediction X star=overlap C X*(b*e+a)/(a+b*overlap C X) := by
    calc
      prediction X star=(∑ j,X j*C j)*((b*e+a)/(a+b*overlap C X)) := by
        unfold prediction star
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _;ring
      _ = _ := by
        have he : (∑ j,X j*C j)=overlap C X := by simp [overlap,mul_comm]
        rw [he];ring
  have hsum : prediction X (heldRowMap a b e C X w t)=
      prediction X star+prediction X (rankOneFlow a b C X t (w-star)) := by
    simp [prediction,heldRowMap,star,mul_add,Finset.sum_add_distrib]
  have hh := (rankOneFlow_deriv a b C X (w-star) t i).const_add (star i)
  convert hh using 1
  · funext s;rfl
  · rw [hsum,hp]
    change b*C i*(e-(overlap C X*(b*e+a)/(a+b*overlap C X)+_))+
      a*(C i-(star i+_))=_
    dsimp only [star]
    field_simp [hden]
    ring

def heldZeroRowMap (b e : ℝ) (C X w : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  w i-C i*(e-prediction X w)*expQuotient b (overlap C X) t

theorem heldZeroRowMap_initial (b e : ℝ) (C X w : I → ℝ) :
    heldZeroRowMap b e C X w 0=w := by
  ext i;simp [heldZeroRowMap,expQuotient]

theorem heldZeroRowMap_deriv (b e : ℝ) (C X w : I → ℝ) (t : ℝ) (i : I) :
    HasDerivAt (fun s ↦ heldZeroRowMap b e C X w s i)
      (b*C i*(e-prediction X (heldZeroRowMap b e C X w t))) t := by
  have hp : prediction X (heldZeroRowMap b e C X w t)=
      prediction X w-overlap C X*(e-prediction X w)*expQuotient b (overlap C X) t := by
    have he (j : I) : X j*heldZeroRowMap b e C X w t j=
        X j*w j-(C j*X j)*((e-prediction X w)*expQuotient b (overlap C X) t) := by
      unfold heldZeroRowMap
      ring
    change (∑ j,X j*heldZeroRowMap b e C X w t j)=_
    simp_rw [he,Finset.sum_sub_distrib,← Finset.sum_mul]
    change prediction X w-overlap C X*((e-prediction X w)*expQuotient b (overlap C X) t)=_
    ring
  have he := expQuotient_identity b (overlap C X) t
  have hh := ((expQuotient_deriv b (overlap C X) t).const_mul
    (C i*(e-prediction X w))).const_sub (w i)
  convert hh using 1
  · funext s;simp [heldZeroRowMap,mul_assoc]
  · rw [hp]
    rw [← he]
    ring

theorem heldZeroRowMap_branches (b e : ℝ) (C X w : I → ℝ) (t : ℝ) (i : I) :
    heldZeroRowMap b e C X w t i=
      if overlap C X=0 then w i+b*C i*(e-prediction X w)*t else
        w i+C i/overlap C X*(e-prediction X w)*(1-Real.exp (-b*overlap C X*t)) := by
  unfold heldZeroRowMap expQuotient
  split <;> ring

def heldValueMap (η τ primary : ℝ) (C v : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  if overlap C C=0 then v i else
    v i+C i/overlap C C*(τ*primary-prediction C v)*
      (1-Real.exp (-(η*overlap C C/τ)*t))

theorem heldValueMap_initial (η τ primary : ℝ) (C v : I → ℝ) :
    heldValueMap η τ primary C v 0=v := by ext i;simp [heldValueMap]

theorem overlap_self_zero (C : I → ℝ) (hz : overlap C C=0) : C=0 := by
  ext i
  have hs : ∑ j,C j*C j=0 := hz
  have hi := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (C j))
    (Finset.mem_univ i)
  rw [hs] at hi
  exact mul_self_eq_zero.mp (le_antisymm hi (mul_self_nonneg _))

theorem heldValueMap_deriv (η τ primary : ℝ) (hτ : τ ≠ 0)
    (C v : I → ℝ) (t : ℝ) (i : I) :
    HasDerivAt (fun s ↦ heldValueMap η τ primary C v s i)
      (η*C i*(primary-prediction C (heldValueMap η τ primary C v t)/τ)) t := by
  by_cases hz : overlap C C=0
  · have hc := congrFun (overlap_self_zero C hz) i
    simpa [heldValueMap,hz,hc] using hasDerivAt_const t (v i)
  · have hp : prediction C (heldValueMap η τ primary C v t)=
        prediction C v+(τ*primary-prediction C v)*
          (1-Real.exp (-(η*overlap C C/τ)*t)) := by
      have he (j : I) : C j*heldValueMap η τ primary C v t j=
          C j*v j+(C j*C j)*((τ*primary-prediction C v)*
            (1-Real.exp (-(η*overlap C C/τ)*t))/overlap C C) := by
        simp only [heldValueMap,ite_eq_right hz]
        ring
      change (∑ j,C j*heldValueMap η τ primary C v t j)=_
      simp_rw [he,Finset.sum_add_distrib,← Finset.sum_mul]
      change prediction C v+overlap C C*((τ*primary-prediction C v)*
        (1-Real.exp (-(η*overlap C C/τ)*t))/overlap C C)=_
      field_simp [hz]
    have hexp := ((hasDerivAt_id t).const_mul (-(η*overlap C C/τ))).exp
    have hh := ((hexp.const_sub 1).const_mul
      (C i/overlap C C*(τ*primary-prediction C v))).const_add (v i)
    dsimp only [id_eq] at hh
    convert hh using 1
    · funext s;simp [heldValueMap,hz]
    · rw [hp]
      field_simp [hz,hτ]
      ring

def rowWriter (a b e : ℝ) (C X w : I → ℝ) (i : I) : ℝ :=
  b*C i*(e-prediction X w)+a*(C i-w i)

theorem rowWriter_lipschitz (a b e : ℝ) (C X : I → ℝ) :
    ∃ K : ℝ≥0,LipschitzWith K (rowWriter a b e C X) := by
  classical
  let L : I → I → ℝ := fun i j ↦ -b*C i*X j-(if i=j then a else 0)
  have hform (w : I → ℝ) : rowWriter a b e C X w=
      ReceiptTiming.matrixApply L w+(fun i ↦ b*C i*e+a*C i) := by
    ext i
    simp [rowWriter,prediction,ReceiptTiming.matrixApply,L,sub_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,mul_assoc]
    ring
  refine ⟨(Fintype.card I:ℝ≥0)*‖L‖₊,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro w v
  rw [hform,hform,dist_add_right]
  exact (ReceiptTiming.matrixApply_lipschitz L).dist_le_mul w v

theorem heldRowMap_unique (a b e : ℝ) (C X w : I → ℝ)
    (hden : a+b*overlap C X ≠ 0) (z : ℝ → I → ℝ)
    (hz : ∀ t,HasDerivAt z (rowWriter a b e C X (z t)) t) (h₀ : z 0=w) :
    z=heldRowMap a b e C X w := by
  obtain ⟨K,hK⟩ := rowWriter_lipschitz a b e C X
  apply ODE_solution_unique_univ (s:=fun _ ↦ Set.univ) (v:=fun _ ↦ rowWriter a b e C X)
    (K:=K) (fun _ ↦ hK.lipschitzOnWith)
    (fun t ↦ ⟨hz t,Set.mem_univ _⟩)
    (fun t ↦ ⟨hasDerivAt_pi.mpr (fun i ↦ heldRowMap_deriv a b e C X w hden t i),Set.mem_univ _⟩)
  rw [h₀,heldRowMap_initial]

theorem heldZeroRowMap_unique (b e : ℝ) (C X w : I → ℝ) (z : ℝ → I → ℝ)
    (hz : ∀ t,HasDerivAt z (rowWriter 0 b e C X (z t)) t) (h₀ : z 0=w) :
    z=heldZeroRowMap b e C X w := by
  obtain ⟨K,hK⟩ := rowWriter_lipschitz 0 b e C X
  apply ODE_solution_unique_univ (s:=fun _ ↦ Set.univ) (v:=fun _ ↦ rowWriter 0 b e C X)
    (K:=K) (fun _ ↦ hK.lipschitzOnWith)
    (fun t ↦ ⟨hz t,Set.mem_univ _⟩)
    (fun t ↦ ⟨hasDerivAt_pi.mpr (fun i ↦ by
      simpa [rowWriter] using heldZeroRowMap_deriv b e C X w t i),Set.mem_univ _⟩)
  rw [h₀,heldZeroRowMap_initial]

theorem heldValueMap_unique (η τ primary : ℝ) (hτ : τ ≠ 0) (C v : I → ℝ)
    (z : ℝ → I → ℝ)
    (hz : ∀ t,HasDerivAt z (fun i ↦ η*C i*(primary-prediction C (z t)/τ)) t)
    (h₀ : z 0=v) : z=heldValueMap η τ primary C v := by
  obtain ⟨K,hK⟩ := rowWriter_lipschitz 0 (η/τ) (τ*primary) C C
  have hform (w : I → ℝ) : rowWriter 0 (η/τ) (τ*primary) C C w=
      fun i ↦ η*C i*(primary-prediction C w/τ) := by
    ext i
    unfold rowWriter
    field_simp
    ring
  have hfunc : rowWriter 0 (η/τ) (τ*primary) C C=
      fun w i ↦ η*C i*(primary-prediction C w/τ) := funext hform
  apply ODE_solution_unique_univ (s:=fun _ ↦ Set.univ)
    (v:=fun _ w ↦ fun i ↦ η*C i*(primary-prediction C w/τ)) (K:=K)
    (fun _ ↦ by rw [← hfunc];exact hK.lipschitzOnWith)
    (fun t ↦ ⟨hz t,Set.mem_univ _⟩)
    (fun t ↦ ⟨hasDerivAt_pi.mpr (fun i ↦ heldValueMap_deriv η τ primary hτ C v t i),Set.mem_univ _⟩)
  rw [h₀,heldValueMap_initial]

/-- A finite prescribed calendar applies its explicit affine write maps
in physical order, carrying the entire entering bank between intervals. -/
def calendarMap {State : Type*} (maps : List (State → State)) (start : State) : State :=
  maps.foldl (fun bank f ↦ f bank) start

theorem calendarMap_append {State : Type*} (left right : List (State → State)) (start : State) :
    calendarMap (left++right) start=calendarMap right (calendarMap left start) := by
  exact List.foldl_append

end
end MindFormal.A641Awareness
