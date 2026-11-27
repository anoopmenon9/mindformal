import MindFormal.Run.A640Settings.Tangent

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A640Settings
noncomputable section
open Set Filter
open scoped BigOperators Topology

/-- Positive branches are a local consequence of their strict entering
margin and continuity; no branch agreement along the path is assumed. -/
theorem positive_clip_derivative {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0)
    (hp : 0<f 0) : HasDerivAt (fun t ↦ max (f t) 0) a 0 := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hp)] with t ht
  exact max_eq_left ht.le

variable {C T : Type*} {n : ℕ} [Fintype C] [Finite T]
attribute [local instance] Classical.decEq Classical.propDecidable

def rawStateInput (d : MindDriftData C n T Unit) (u q : C → ℝ)
    (s : MindState C n T Unit) (i : C) :=
  d.drive (u i) (q i) (mindValue s i)+d.residue (mindTrace s i)+
    ∑ j, mindRelation s i j*mindActivity s j

omit [Finite T] in
/-- At a zero entering bank only D4's first velocity changes. In
particular all complete II and III first velocities are equal, including
both II writers and the shared gain. -/
theorem trace_nontrace_velocities (d : MindDriftData C n T Unit) (rate : ℝ)
    (u q : C → ℝ) (s : MindState C n T Unit) (hv : ∀ i b a,mindValue s i b a=0) :
    (∀ i j, assembledDrift {d with rate:=fun _ ↦ rate} u q s (.inl (i,j))=
      assembledDrift d u q s (.inl (i,j))) ∧
    (∀ i, assembledDrift {d with rate:=fun _ ↦ rate} u q s (.inr (.inl i))=
      assembledDrift d u q s (.inr (.inl i))) ∧
    (∀ i b a, assembledDrift {d with rate:=fun _ ↦ rate} u q s (.inr (.inr (.inl (i,b,a))))=
      assembledDrift d u q s (.inr (.inr (.inl (i,b,a))))) := by
  have hr (a : T) : assembledResidual {d with rate:=fun _ ↦ rate} u s a=
      assembledResidual d u s a := by rw [zero_bank_residual _ _ _ hv,zero_bank_residual _ _ _ hv]
  refine ⟨?_,fun _ ↦ rfl,?_⟩
  · intro i j
    dsimp only [assembledDrift,Sum.elim_inl]
    simp_rw [hr]
  · intro i b a
    dsimp only [assembledDrift,Sum.elim_inr,Sum.elim_inl]
    rw [hr]

omit [Fintype C] in
/-- Primitive drive chain rule with its value derivative zero. The
complete learned bank still has its full supplied ODE velocity. -/
theorem drive_chain_zero_bank (d : MindDriftData C n T Unit)
    (u q : ℝ → C → ℝ) (s : ℝ → MindState C n T Unit) (v : MindState C n T Unit)
    (u' q' : C → ℝ) (hs : HasDerivAt s v 0) (hu : HasDerivAt u u' 0) (hq : HasDerivAt q q' 0)
    (i : C) (hb : mindValue (s 0) i=0) (L : (ℝ×ℝ) →L[ℝ] ℝ)
    (hD : HasFDerivAt (fun z : (ℝ×ℝ)×(Fin n → T → ℝ) ↦ d.drive z.1.1 z.1.2 z.2)
      (L.comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (Fin n → T → ℝ))) ((u 0 i,q 0 i),0)) :
    HasDerivAt (fun t ↦ d.drive (u t i) (q t i) (mindValue (s t) i)) (L (u' i,q' i)) 0 := by
  let := Fintype.ofFinite T
  have hv : HasDerivAt (fun t ↦ mindValue (s t) i) (mindValue v i) 0 := by
    apply hasDerivAt_pi.mpr
    intro b
    apply hasDerivAt_pi.mpr
    intro a
    exact hasDerivAt_pi.mp hs (.inr (.inr (.inl (i,b,a))))
  exact hD.comp_hasDerivAt_of_eq 0
    (((hasDerivAt_pi.mp hu i).prodMk (hasDerivAt_pi.mp hq i)).prodMk hv) (by simp only [hb])

/-- Raw-input tangents are derived by differentiating every predictor,
activity, value-dependent drive and residue. The only surviving paired
term is the changed D4 velocity. -/
theorem trace_raw_tangents (d : MindDriftData C n T Unit) (rate ζ : ℝ)
    (u q : ℝ → C → ℝ) (u' q' : C → ℝ) (hi lo : ℝ → MindState C n T Unit)
    (h0 : hi 0=lo 0) (hv : ∀ j b a,mindValue (lo 0) j b a=0)
    (hhi : HasDerivAt hi (assembledDrift {d with rate:=fun _ ↦ rate} (u 0) (q 0) (hi 0)) 0)
    (hlo : HasDerivAt lo (assembledDrift d (u 0) (q 0) (lo 0)) 0)
    (hu : HasDerivAt u u' 0) (hq : HasDerivAt q q' 0)
    (hR : d.residue=fun r ↦ ζ*r ())
    (L : C → (ℝ×ℝ) →L[ℝ] ℝ)
    (hD : ∀ i, HasFDerivAt (fun z : (ℝ×ℝ)×(Fin n → T → ℝ) ↦ d.drive z.1.1 z.1.2 z.2)
      ((L i).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) (Fin n → T → ℝ))) ((u 0 i,q 0 i),0)) :
    ∃ A B : C → ℝ,
      (∀ j,HasDerivAt (fun t ↦ rawStateInput d (u t) (q t) (hi t) j) (A j) 0) ∧
      (∀ j,HasDerivAt (fun t ↦ rawStateInput d (u t) (q t) (lo t) j) (B j) 0) ∧
      (∀ j,A j-B j=ζ*(rate-d.rate ())*(mindActivity (lo 0) j-mindTrace (lo 0) j ())) := by
  let F := assembledDrift d (u 0) (q 0) (lo 0)
  let B := fun j ↦ L j (u' j,q' j)+ζ*d.rate ()*(mindActivity (lo 0) j-mindTrace (lo 0) j ())+ 
    ∑ k,(mindRelation F j k*mindActivity (lo 0) k+mindRelation (lo 0) j k*mindActivity F k)
  let A := fun j ↦ B j+ζ*(rate-d.rate ())*(mindActivity (lo 0) j-mindTrace (lo 0) j ())
  have hn := trace_nontrace_velocities d rate (u 0) (q 0) (lo 0) hv
  have hxhi j : HasDerivAt (fun t ↦ mindActivity (hi t) j) (mindActivity F j) 0 := by
    have hh := hasDerivAt_pi.mp hhi (.inr (.inl j))
    rw [h0,hn.2.1] at hh
    exact hh
  have hxlo j : HasDerivAt (fun t ↦ mindActivity (lo t) j) (mindActivity F j) 0 :=
    hasDerivAt_pi.mp hlo (.inr (.inl j))
  have hwhi j k : HasDerivAt (fun t ↦ mindRelation (hi t) j k) (mindRelation F j k) 0 := by
    have hh := hasDerivAt_pi.mp hhi (.inl (j,k))
    rw [h0,hn.1] at hh
    exact hh
  have hwlo j k : HasDerivAt (fun t ↦ mindRelation (lo t) j k) (mindRelation F j k) 0 :=
    hasDerivAt_pi.mp hlo (.inl (j,k))
  have hbhi j : mindValue (hi 0) j=0 := by funext b a;rw [h0];exact hv j b a
  have hblo j : mindValue (lo 0) j=0 := by funext b a;exact hv j b a
  refine ⟨A,B,?_,?_,?_⟩
  · intro j
    have hd := drive_chain_zero_bank d u q hi _ u' q' hhi hu hq j (hbhi j) (L j) (hD j)
    have hr : HasDerivAt (fun t ↦ ζ*mindTrace (hi t) j ())
        (ζ*rate*(mindActivity (lo 0) j-mindTrace (lo 0) j ())) 0 := by
      have hh := (hasDerivAt_pi.mp hhi (.inr (.inr (.inr (j,()))))).const_mul ζ
      convert hh using 1
      · rfl
      · change ζ*rate*(mindActivity (lo 0) j-mindTrace (lo 0) j ())=
          ζ*(rate*(mindActivity (hi 0) j-mindTrace (hi 0) j ()))
        rw [h0]
        ring
    have hp := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ ↦ (hwhi j k).mul (hxhi k))
    convert (hd.add hr).add hp using 1
    · funext t; dsimp only [rawStateInput]; rw [hR]; rfl
    · dsimp only [A,B]
      simp only [h0]
      ring
  · intro j
    have hd := drive_chain_zero_bank d u q lo _ u' q' hlo hu hq j (hblo j) (L j) (hD j)
    have hr : HasDerivAt (fun t ↦ ζ*mindTrace (lo t) j ())
        (ζ*d.rate ()*(mindActivity (lo 0) j-mindTrace (lo 0) j ())) 0 := by
      convert (hasDerivAt_pi.mp hlo (.inr (.inr (.inr (j,()))))).const_mul ζ using 1
      · rfl
      · change ζ*d.rate ()*(mindActivity (lo 0) j-mindTrace (lo 0) j ())=
          ζ*(d.rate ()*(mindActivity (lo 0) j-mindTrace (lo 0) j ()))
        ring
    have hp := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ ↦ (hwlo j k).mul (hxlo k))
    convert (hd.add hr).add hp using 1
    · funext t; dsimp only [rawStateInput]; rw [hR]; rfl
  · intro j
    dsimp only [A]
    ring

end
end MindFormal.A640Settings
