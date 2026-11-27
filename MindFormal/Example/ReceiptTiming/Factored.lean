import MindFormal.Example.ReceiptTiming.Coefficients
import MindFormal.Equations.AssembledRegularity

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.ReceiptTiming
noncomputable section
open Set
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev FactoredArguments := ℝ × (Fin 2 → ℝ) × (Content → ℝ) ×
  (Content → ℝ) × MindState Content 2 Unit Unit

def factoredInput (ε : ℝ) (K : Fin 2 → ℝ) (u : Content → ℝ) (i : Content) : ℝ :=
  if i=2 then ε*K 0 else if i=3 then ε*K 1 else u i

/-- Delivered quantities are coordinates independent of epsilon. This map
extends to epsilon zero without giving the primary delivery map slope 1/epsilon
to the stopped comparison. It is a reference coefficient, not an admitted mind. -/
def factoredData (ε : ℝ) (K : Fin 2 → ℝ) : MindDriftData Content 2 Unit Unit :=
  { (mind 1).drift with
    β := 1/2
    τ := fun _ ↦ 1
    rate := fun _ ↦ 1
    presence := fun r ↦ r ()
    presenceDerivative := fun _ _ ↦ 1
    response := fun z ↦ z
    drive := drive ε
    residue := fun r ↦ ε*r ()
    gain := gain ε
    reward := fun _ ↦ K }

def factoredDrift (z : FactoredArguments) : MindState Content 2 Unit Unit :=
  assembledDrift (factoredData z.1 z.2.1)
    (factoredInput z.1 z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2

theorem factoredDrift_regular : LocallyLipschitz factoredDrift := by
  have hε : LocallyLipschitz (fun z : FactoredArguments ↦ z.1) :=
    LipschitzWith.prod_fst.locallyLipschitz
  have hK : LocallyLipschitz (fun z : FactoredArguments ↦ z.2.1) :=
    (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).locallyLipschitz
  have hu : LocallyLipschitz (fun z : FactoredArguments ↦ z.2.2.1) :=
    (LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp
      LipschitzWith.prod_snd)).locallyLipschitz
  have hq : LocallyLipschitz (fun z : FactoredArguments ↦ z.2.2.2.1) :=
    (LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  have hstate : LocallyLipschitz (fun z : FactoredArguments ↦ z.2.2.2.2) :=
    (LipschitzWith.prod_snd.comp (LipschitzWith.prod_snd.comp
      (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))).locallyLipschitz
  have hs c := (LipschitzWith.eval c).locallyLipschitz.comp hstate
  have hx i : LocallyLipschitz (fun z : FactoredArguments ↦ mindActivity z.2.2.2.2 i) :=
    hs (.inr (.inl i))
  have hr i : LocallyLipschitz (fun z : FactoredArguments ↦ mindTrace z.2.2.2.2 i ()) :=
    hs (.inr (.inr (.inr (i,()))))
  have hv i : LocallyLipschitz (fun z : FactoredArguments ↦ mindValue z.2.2.2.2 i) :=
    localLipschitz_pi (fun d ↦ localLipschitz_pi
      (fun t ↦ hs (.inr (.inr (.inl (i,d,t))))))
  have hinput i : LocallyLipschitz (fun z : FactoredArguments ↦
      factoredInput z.1 z.2.1 z.2.2.1 i) := by
    by_cases hi : i=2
    · simpa only [factoredInput,ite_eq_left hi,
        Function.comp_def,Function.eval] using
        localLipschitz_real_mul hε ((LipschitzWith.eval 0).locallyLipschitz.comp hK)
    by_cases hj : i=3
    · simpa only [factoredInput,ite_eq_right hi,ite_eq_left hj,
        Function.comp_def,Function.eval] using
        localLipschitz_real_mul hε ((LipschitzWith.eval 1).locallyLipschitz.comp hK)
    · simpa only [factoredInput,ite_eq_right hi,ite_eq_right hj,
        Function.comp_def,Function.eval] using
        (LipschitzWith.eval i).locallyLipschitz.comp hu
  have hm i d : LocallyLipschitz (fun z : FactoredArguments ↦
      Saturation.magnitude (mindValue z.2.2.2.2 i d ())) :=
    Saturation.magnitude_lipschitz.locallyLipschitz.comp
      (hs (.inr (.inr (.inl (i,d,())))))
  have he i : LocallyLipschitz (fun z : FactoredArguments ↦
      drive z.1 (factoredInput z.1 z.2.1 z.2.2.1 i) (z.2.2.2.1 i)
        (mindValue z.2.2.2.2 i)) := by
    exact ((hinput i).add (localLipschitz_real_mul hε
      ((LipschitzWith.eval i).locallyLipschitz.comp hq))).add
      (localLipschitz_real_mul (localLipschitz_real_mul hε (hinput i))
        ((hm i 0).add (hm i 1)))
  have hδ d : LocallyLipschitz (fun z : FactoredArguments ↦
      z.2.1 d+∑ j,(mindActivity z.2.2.2.2 j-2*mindTrace z.2.2.2.2 j ())*
        mindValue z.2.2.2.2 j d ()) :=
    ((LipschitzWith.eval d).locallyLipschitz.comp hK).add
      (localLipschitz_sum (fun j ↦ localLipschitz_real_mul
        ((hx j).sub (localLipschitz_real_mul (LocallyLipschitz.const 2) (hr j)))
        (hs (.inr (.inr (.inl (j,d,())))))))
  have hpred i : LocallyLipschitz (fun z : FactoredArguments ↦
      ∑ j,mindRelation z.2.2.2.2 i j*mindActivity z.2.2.2.2 j) :=
    localLipschitz_sum (fun j ↦ localLipschitz_real_mul (hs (.inl (i,j))) (hx j))
  have hJ i : LocallyLipschitz (fun z : FactoredArguments ↦
      max (drive z.1 (factoredInput z.1 z.2.1 z.2.2.1 i) (z.2.2.2.1 i)
        (mindValue z.2.2.2.2 i)+z.1*mindTrace z.2.2.2.2 i ()+
        ∑ j,mindRelation z.2.2.2.2 i j*mindActivity z.2.2.2.2 j) 0) :=
    (((he i).add (localLipschitz_real_mul hε (hr i))).add (hpred i)).max_const 0
  have hpool := (LocallyLipschitz.const 1).add (localLipschitz_sum hJ)
  have hinv := localLipschitz_real_inv hpool (fun z ↦
    (by positivity : 0 < 1+∑ i,max (drive z.1
      (factoredInput z.1 z.2.1 z.2.2.1 i) (z.2.2.2.1 i) (mindValue z.2.2.2.2 i)+
        z.1*mindTrace z.2.2.2.2 i ()+
        ∑ j,mindRelation z.2.2.2.2 i j*mindActivity z.2.2.2.2 j) 0).ne')
  have hgain : LocallyLipschitz (fun z : FactoredArguments ↦
      gain z.1 (fun _ d ↦ |z.2.1 d+∑ j,
        (mindActivity z.2.2.2.2 j-2*mindTrace z.2.2.2.2 j ())*
          mindValue z.2.2.2.2 j d ()|)) := by
    have habs d := lipschitzWith_one_norm.locallyLipschitz.comp (hδ d)
    have hsat d := Saturation.magnitude_lipschitz.locallyLipschitz.comp (habs d)
    simpa only [gain,div_eq_mul_inv,Function.comp_def,Real.norm_eq_abs] using
      localLipschitz_real_mul hε ((LocallyLipschitz.const 1).add
        (localLipschitz_real_mul ((hsat 0).add (hsat 1)) (LocallyLipschitz.const ((2:ℝ)⁻¹))))
  have hχ i : (fun z : FactoredArguments ↦
      assembledPresenceRate (factoredData z.1 z.2.1) z.2.2.2.2 i) =
      fun z ↦ mindActivity z.2.2.2.2 i-mindTrace z.2.2.2.2 i () := by
    funext z
    simp [assembledPresenceRate,factoredData]
  have hres d (z : FactoredArguments) :
      assembledResidual (factoredData z.1 z.2.1)
        (factoredInput z.1 z.2.1 z.2.2.1) z.2.2.2.2 () d =
      z.2.1 d+∑ j,(mindActivity z.2.2.2.2 j-2*mindTrace z.2.2.2.2 j ())*
        mindValue z.2.2.2.2 j d () := by
    unfold assembledResidual
    simp only [factoredData,assembledPresenceRate,Fintype.sum_unique,one_mul,div_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply localLipschitz_pi
  intro c
  rcases c with ⟨i,j⟩ | (i | (⟨i,d,t⟩ | ⟨i,l⟩))
  · simpa only [factoredDrift,assembledDrift,Sum.elim_inl,Function.comp_def,Function.eval,
      factoredData,assembledResidual,assembledPresenceRate,Fintype.sum_unique,one_mul,
      mul_one,div_one,sub_sub,two_mul,mindRelation,
      show (default:Unit)=() from rfl,show (1:ℝ)-1/2=1/2 by norm_num,
      show ∀ t : Unit,t=() from fun t ↦ Subsingleton.elim t ()] using
      localLipschitz_real_mul
        ((localLipschitz_real_mul (localLipschitz_real_mul (LocallyLipschitz.const (1/2:ℝ))
          (hr j)) ((he i).sub (hpred i))).add
          (localLipschitz_real_mul (localLipschitz_real_mul (LocallyLipschitz.const (1/2:ℝ))
            (hx i)) ((hr j).sub (hs (.inl (i,j)))))) hgain
  · simpa [factoredDrift,assembledDrift,factoredData,assembledInputs,normalizedTarget,
      pool,rawInput,positivePartTransform,oneContentDriftData,mind,data,RationalMind.toInstance,
      EquationInstance.drift,div_eq_mul_inv] using
      (((localLipschitz_real_mul (hJ i) hinv).sub
        (LocallyLipschitz.const (1/10:ℝ))).max_const 0).sub (hx i)
  · cases t
    simpa only [factoredDrift,assembledDrift,Sum.elim_inr,Sum.elim_inl,factoredData,
      assembledResidual,assembledPresenceRate,Fintype.sum_unique,one_mul,mul_one,
      div_one,sub_sub,two_mul,show (default:Unit)=() from rfl] using
      localLipschitz_real_mul (localLipschitz_real_mul (hr i)
        (LocallyLipschitz.const ((mind 1).drift.η d))) (hδ d)
  · cases l
    simpa [factoredDrift,assembledDrift,factoredData,mind,data,RationalMind.toInstance,
      EquationInstance.drift] using (hx i).sub (hr i)

/-- The uniform stopped-set constant is selected before epsilon. All input,
delivery, focus and state coordinates lie in the one finite-dimensional ball. -/
theorem factoredDrift_uniform (R : ℝ) :
    ∃ L : ℝ≥0, ∀ z w : FactoredArguments, ‖z‖ ≤ R → ‖w‖ ≤ R →
      ‖factoredDrift z-factoredDrift w‖ ≤ L*‖z-w‖ := by
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : FactoredArguments) R)
      factoredDrift_regular.locallyLipschitzOn
  refine ⟨L,fun z w hz hw ↦ ?_⟩
  simpa only [dist_eq_norm] using hL.dist_le_mul z
    (by simpa using hz) w (by simpa using hw)

theorem factored_zero_focus (K : Fin 2 → ℝ) (u q q' : Content → ℝ)
    (s : MindState Content 2 Unit Unit) :
    factoredDrift (0,K,u,q,s)=factoredDrift (0,K,u,q',s) := by
  have hi : assembledInputs (factoredData 0 K) (factoredInput 0 K u) q s=
      assembledInputs (factoredData 0 K) (factoredInput 0 K u) q' s := by
    ext i
    simp [assembledInputs,factoredData,rawInput,drive]
  unfold factoredDrift
  simp only [assembledDrift,hi]
  simp only [factoredData,gain,zero_mul,mul_zero]

/-- The factored coefficient equals every coordinate of the actual admitted
drift on physical states. The cancellation of epsilon occurs only after the
specified primary deliveries are substituted. -/
theorem factored_actual {ε : ℝ} (hε : 0 < ε) (K : Fin 2 → ℝ)
    (u q : Content → ℝ) (s : MindState Content 2 Unit Unit)
    (hs : PhysicalMindState s) :
    assembledDrift (mind ε).drift (factoredInput ε K u) q s=
      factoredDrift (ε,K,u,q,s) := by
  have hre (d : Fin 2) : (mind ε).drift.reward (factoredInput ε K u) d=K d := by
    rw [reward_eq]
    fin_cases d <;> simp [factoredInput,hε.ne']
  have hr (d : Fin 2) : assembledResidual (mind ε).drift (factoredInput ε K u) s () d=
      K d+∑ j,(mindActivity s j-2*mindTrace s j ())*mindValue s j d () := by
    rw [residual_eq ε s hs]
    congr 1
    simpa only [reward_eq] using hre d
  have hfr (d : Fin 2) : assembledResidual (factoredData ε K) (factoredInput ε K u) s () d=
      K d+∑ j,(mindActivity s j-2*mindTrace s j ())*mindValue s j d () := by
    simp only [assembledResidual,assembledPresenceRate,factoredData,
      Fintype.sum_unique,one_mul,mul_one,div_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (mindActivity s j-mindTrace s j ()-mindTrace s j ())*_= _
    ring
  funext c
  rcases c with ij | (i | (⟨i,d,t⟩ | ⟨i,l⟩))
  · simp only [factoredDrift,assembledDrift,Sum.elim_inl]
    have he : (fun t d ↦ |assembledResidual (mind ε).drift (factoredInput ε K u) s t d|)=
        fun t d ↦ |assembledResidual (factoredData ε K) (factoredInput ε K u) s t d| := by
      funext t d
      cases t
      rw [hr,hfr]
    rw [he]
    simp [factoredData,mind,EquationInstance.drift,RationalMind.toInstance,data]
  · simp [factoredDrift,assembledDrift,factoredData,mind,
      EquationInstance.drift,RationalMind.toInstance,data]
    rfl
  · cases t
    change (mind ε).drift.presence (mindTrace s i)*(mind ε).drift.η d*
      (mind ε).drift.response (assembledResidual (mind ε).drift (factoredInput ε K u) s ()) d=_
    rw [presence_eq,response_eq,hr]
    change _=mindTrace s i ()*(mind 1).drift.η d*
      assembledResidual (factoredData ε K) (factoredInput ε K u) s () d
    rw [hfr]
    rfl
  · simp [factoredDrift,assembledDrift,factoredData,mind,EquationInstance.drift,
      RationalMind.toInstance,data]

end
end MindFormal.ReceiptTiming
