import MindFormal.Tools.A640Settings.Tangent
import MindFormal.Run.A641Practice.Writers

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings
noncomputable section
open scoped BigOperators
variable {C T Λ : Type*} {n : ℕ} [Fintype C] [Fintype Λ]

theorem zero_bank_residual (d : MindDriftData C n T Λ) (u : C → ℝ)
    (s : MindState C n T Λ) (hv : ∀ j b a, mindValue s j b a=0) (a : T) :
    assembledResidual d u s a=d.reward u := by
  funext b
  simp only [assembledResidual,hv,mul_zero,Finset.sum_const_zero,add_zero]

/-- Every full first velocity except III agrees under an element-rate
change. This holds at arbitrary banks; it does not freeze these coordinates. -/
theorem rate_nonvalue_velocities (d : MindDriftData C n T Λ) (η' : Fin n → ℝ)
    (u q : C → ℝ) (s : MindState C n T Λ) :
    (∀ i j, assembledDrift {d with η := η'} u q s (.inl (i,j))=
      assembledDrift d u q s (.inl (i,j))) ∧
    (∀ i, assembledDrift {d with η := η'} u q s (.inr (.inl i))=
      assembledDrift d u q s (.inr (.inl i))) ∧
    (∀ i l, assembledDrift {d with η := η'} u q s (.inr (.inr (.inr (i,l))))=
      assembledDrift d u q s (.inr (.inr (.inr (i,l))))) := by
  exact ⟨fun _ _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl⟩

/-- Differentiate the entire III residual at a zero entering bank along
a smooth full reference. The velocity premise is the whole native drift,
including I, both II terms and D4; identity response is the named hold. -/
theorem full_residual_tangent (d : MindDriftData C n T Λ)
    (u q : ℝ → C → ℝ) (s : ℝ → MindState C n T Λ) (a : T) (b : Fin n)
    (κ' : ℝ) (Γ' : C → ℝ)
    (hs : HasDerivAt s (assembledDrift d (u 0) (q 0) (s 0)) 0)
    (hv : ∀ j k h, mindValue (s 0) j k h=0)
    (hk : d.response (d.reward (u 0)) b=d.reward (u 0) b)
    (hκ : HasDerivAt (fun t ↦ d.reward (u t) b) κ' 0)
    (hΓ : ∀ j, HasDerivAt (fun t ↦ assembledPresenceRate d (s t) j-
      d.presence (mindTrace (s t) j)/d.τ a) (Γ' j) 0) :
    HasDerivAt (fun t ↦ assembledResidual d (u t) (s t) a b)
      (κ'+d.η b*d.reward (u 0) b*∑ j, d.presence (mindTrace (s 0) j)*
        (assembledPresenceRate d (s 0) j-d.presence (mindTrace (s 0) j)/d.τ a)) 0 := by
  apply complete_forecast_tangent _ _ _ κ' Γ' _ _ hκ hΓ
  · intro j
    have hh := hasDerivAt_pi.mp hs (.inr (.inr (.inl (j,b,a))))
    change HasDerivAt (fun t ↦ mindValue (s t) j b a)
      (d.presence (mindTrace (s 0) j)*d.η b*d.response (assembledResidual d (u 0) (s 0) a) b) 0 at hh
    rw [zero_bank_residual d _ _ hv a,hk] at hh
    exact hh
  · exact fun j ↦ hv j b a

/-- The complete forecast difference follows from the two full initial
ODEs. Derivatives of the presence-rate terms may differ: their factors are
zero entering values, so none is silently discarded before differentiation. -/
theorem full_paired_residual_tangent (d : MindDriftData C n T Λ) (η' : Fin n → ℝ)
    (u q : ℝ → C → ℝ) (hi lo : ℝ → MindState C n T Λ) (a : T) (b : Fin n)
    (h0 : hi 0=lo 0) (hv : ∀ j k h, mindValue (lo 0) j k h=0)
    (hhi : HasDerivAt hi (assembledDrift {d with η := η'} (u 0) (q 0) (hi 0)) 0)
    (hlo : HasDerivAt lo (assembledDrift d (u 0) (q 0) (lo 0)) 0)
    (hk : d.response (d.reward (u 0)) b=d.reward (u 0) b)
    (κ' : ℝ) (Γhi' Γlo' : C → ℝ)
    (hκ : HasDerivAt (fun t ↦ d.reward (u t) b) κ' 0)
    (hΓhi : ∀ j, HasDerivAt (fun t ↦ assembledPresenceRate d (hi t) j-
      d.presence (mindTrace (hi t) j)/d.τ a) (Γhi' j) 0)
    (hΓlo : ∀ j, HasDerivAt (fun t ↦ assembledPresenceRate d (lo t) j-
      d.presence (mindTrace (lo t) j)/d.τ a) (Γlo' j) 0) :
    HasDerivAt (fun t ↦ assembledResidual d (u t) (hi t) a b-
      assembledResidual d (u t) (lo t) a b)
      ((η' b-d.η b)*d.reward (u 0) b*∑ j, d.presence (mindTrace (lo 0) j)*
        (assembledPresenceRate d (lo 0) j-d.presence (mindTrace (lo 0) j)/d.τ a)) 0 := by
  have hhi' := full_residual_tangent {d with η := η'} u q hi a b κ' Γhi'
    hhi (by simpa only [h0] using hv) hk hκ hΓhi
  have hlo' := full_residual_tangent d u q lo a b κ' Γlo' hlo hv hk hκ hΓlo
  convert hhi'.sub hlo' using 1
  · rfl
  · rw [h0]
    dsimp only [assembledPresenceRate]
    ring

variable [Finite T]

/-- A primitive smooth drive with zero bank derivative has the same
initial drive derivative in the two complete references. The given map
L is the derivative in received input and current pulse only. -/
theorem common_drive_tangent (d : MindDriftData C n T Λ) (η' : Fin n → ℝ)
    (u q : ℝ → C → ℝ) (u' q' : C → ℝ) (hi lo : ℝ → MindState C n T Λ)
    (h0 : hi 0=lo 0) (hv : ∀ j k a, mindValue (lo 0) j k a=0)
    (hhi : HasDerivAt hi (assembledDrift {d with η := η'} (u 0) (q 0) (hi 0)) 0)
    (hlo : HasDerivAt lo (assembledDrift d (u 0) (q 0) (lo 0)) 0)
    (hu : HasDerivAt u u' 0) (hq : HasDerivAt q q' 0) (i : C)
    (L : (ℝ×ℝ) →L[ℝ] ℝ)
    (hD : HasFDerivAt (fun z : (ℝ×ℝ)×(Fin n → T → ℝ) ↦ d.drive z.1.1 z.1.2 z.2)
      (L.comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (Fin n → T → ℝ))) ((u 0 i,q 0 i),0)) :
    HasDerivAt (fun t ↦ d.drive (u t i) (q t i) (mindValue (hi t) i)) (L (u' i,q' i)) 0 ∧
    HasDerivAt (fun t ↦ d.drive (u t i) (q t i) (mindValue (lo t) i)) (L (u' i,q' i)) 0 := by
  let := Fintype.ofFinite T
  have hiV : HasDerivAt (fun t ↦ mindValue (hi t) i)
      (fun b a ↦ assembledDrift {d with η := η'} (u 0) (q 0) (hi 0)
        (.inr (.inr (.inl (i,b,a))))) 0 := by
    apply hasDerivAt_pi.mpr
    intro b
    apply hasDerivAt_pi.mpr
    intro a
    exact hasDerivAt_pi.mp hhi (.inr (.inr (.inl (i,b,a))))
  have loV : HasDerivAt (fun t ↦ mindValue (lo t) i)
      (fun b a ↦ assembledDrift d (u 0) (q 0) (lo 0)
        (.inr (.inr (.inl (i,b,a))))) 0 := by
    apply hasDerivAt_pi.mpr
    intro b
    apply hasDerivAt_pi.mpr
    intro a
    exact hasDerivAt_pi.mp hlo (.inr (.inr (.inl (i,b,a))))
  have hbank : mindValue (lo 0) i=0 := by funext b a; exact hv i b a
  have hbankhi : mindValue (hi 0) i=0 := by rw [h0,hbank]
  have huq := (hasDerivAt_pi.mp hu i).prodMk (hasDerivAt_pi.mp hq i)
  constructor
  · have hh := hD.comp_hasDerivAt_of_eq 0 (huq.prodMk hiV) (by simp only [hbankhi])
    exact hh
  · have hh := hD.comp_hasDerivAt_of_eq 0 (huq.prodMk loV) (by simp only [hbank])
    exact hh

/-- Both full structural brackets have the same initial derivative.
The proof differentiates every relation, activity, presence and drive term;
no equality of bracket derivatives is a premise. -/
theorem common_bracket_tangent (d : MindDriftData C n T Λ) (η' : Fin n → ℝ)
    (u q : ℝ → C → ℝ) (u' q' : C → ℝ) (hi lo : ℝ → MindState C n T Λ)
    (h0 : hi 0=lo 0) (hv : ∀ j k a, mindValue (lo 0) j k a=0)
    (hhi : HasDerivAt hi (assembledDrift {d with η := η'} (u 0) (q 0) (hi 0)) 0)
    (hlo : HasDerivAt lo (assembledDrift d (u 0) (q 0) (lo 0)) 0)
    (hu : HasDerivAt u u' 0) (hq : HasDerivAt q q' 0) (i j : C)
    (L : (ℝ×ℝ) →L[ℝ] ℝ)
    (hD : HasFDerivAt (fun z : (ℝ×ℝ)×(Fin n → T → ℝ) ↦ d.drive z.1.1 z.1.2 z.2)
      (L.comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (Fin n → T → ℝ))) ((u 0 i,q 0 i),0))
    (dc : (Λ → ℝ) →L[ℝ] ℝ) (hc : HasFDerivAt d.presence dc (mindTrace (lo 0) j)) :
    ∃ J', HasDerivAt (fun t ↦ A641Practice.fullRelationBracket d (u t) (q t) (hi t) i j) J' 0 ∧
      HasDerivAt (fun t ↦ A641Practice.fullRelationBracket d (u t) (q t) (lo t) i j) J' 0 := by
  let f := assembledDrift d (u 0) (q 0) (lo 0)
  have hxhi (k : C) : HasDerivAt (fun t ↦ mindActivity (hi t) k) (mindActivity f k) 0 := by
    have hh := hasDerivAt_pi.mp hhi (.inr (.inl k))
    rw [(rate_nonvalue_velocities d η' (u 0) (q 0) (hi 0)).2.1 k,h0] at hh
    exact hh
  have hxlo (k : C) : HasDerivAt (fun t ↦ mindActivity (lo t) k) (mindActivity f k) 0 :=
    hasDerivAt_pi.mp hlo (.inr (.inl k))
  have hwhi (k : C) : HasDerivAt (fun t ↦ mindRelation (hi t) i k) (mindRelation f i k) 0 := by
    have hh := hasDerivAt_pi.mp hhi (.inl (i,k))
    rw [(rate_nonvalue_velocities d η' (u 0) (q 0) (hi 0)).1 i k,h0] at hh
    exact hh
  have hwlo (k : C) : HasDerivAt (fun t ↦ mindRelation (lo t) i k) (mindRelation f i k) 0 :=
    hasDerivAt_pi.mp hlo (.inl (i,k))
  have hrhi : HasDerivAt (fun t ↦ mindTrace (hi t) j) (mindTrace f j) 0 := by
    apply hasDerivAt_pi.mpr
    intro l
    simpa only [mindTrace,h0,f,assembledDrift,Sum.elim_inl,Sum.elim_inr] using
      hasDerivAt_pi.mp hhi (.inr (.inr (.inr (j,l))))
  have hrlo : HasDerivAt (fun t ↦ mindTrace (lo t) j) (mindTrace f j) 0 :=
    hasDerivAt_pi.mpr (fun l ↦ hasDerivAt_pi.mp hlo (.inr (.inr (.inr (j,l)))))
  have hchi := hc.comp_hasDerivAt_of_eq 0 hrhi (by rw [h0])
  have hclo := hc.comp_hasDerivAt 0 hrlo
  obtain ⟨hdhi,hdlo⟩ := common_drive_tangent d η' u q u' q' hi lo h0 hv hhi hlo hu hq i L hD
  have hphi := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ ↦ (hwhi k).mul (hxhi k))
  have hplo := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ ↦ (hwlo k).mul (hxlo k))
  have hJhi := ((hchi.const_mul (1-d.β)).mul (hdhi.sub hphi)).add
    (((hxhi i).const_mul d.β).mul (hchi.sub (hwhi j)))
  have hJlo := ((hclo.const_mul (1-d.β)).mul (hdlo.sub hplo)).add
    (((hxlo i).const_mul d.β).mul (hclo.sub (hwlo j)))
  refine ⟨_,?_,hJlo⟩
  convert hJhi using 1
  · rfl
  · simp only [Pi.sub_apply,Pi.mul_apply,Function.comp_apply,h0]

end
end MindFormal.A640Settings
