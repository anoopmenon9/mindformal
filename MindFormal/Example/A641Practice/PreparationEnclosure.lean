import MindFormal.Example.A641Practice.PreparationWriters
import MindFormal.Run.RestartedActivity

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.whitespace false
set_option backward.isDefEq.respectTransparency false

namespace MindFormal.A641Practice.Preparation
noncomputable section
open Set MeasureTheory
open scoped BigOperators NNReal
attribute [local instance] Classical.decEq Classical.propDecidable

theorem exp_1503 : Real.exp (1503/1000:ℝ) < 9/2 := by
  have h := exp_le_expUpper (y := 1503/2000) (by norm_num) (by norm_num)
  have hu : (expUpper (1503/2000):ℝ) < 2121/1000 := by
    norm_num [expUpper,Finset.sum_range_succ,Nat.factorial]
  have hb := h.trans_lt hu
  rw [show (1503/1000:ℝ)=1503/2000+1503/2000 by ring,Real.exp_add]
  nlinarith [Real.exp_pos (1503/2000)]

theorem exp_small {x : ℝ} (hx : x ≤ 1/10000) : Real.exp x < 1001/1000 := by
  have h := exp_le_expUpper (y := 1/10000) (by norm_num) (by norm_num)
  have hu : (expUpper (1/10000):ℝ) < 1001/1000 := by
    norm_num [expUpper,Finset.sum_range_succ,Nat.factorial]
  have hb : Real.exp (1/10000:ℝ) < 1001/1000 := by
    convert h.trans_lt hu using 1
    norm_num
  exact (Real.exp_le_exp.mpr hx).trans_lt hb

theorem activity_trace_enclosure (G : PhysicalGlobalData 6 2 Unit Unit)
    {ε noise : ℝ} (hd : G.data=(mind ε noise).drift)
    (hx0 : ∀ i,mindActivity (G.state 0) i ≤ 1/2)
    (hr0 : ∀ i,mindTrace (G.state 0) i ()=0)
    (hnoise : ∀ t∈Icc (0:ℝ) (3/2),∀ i,|G.driver t.toNNReal (.inr (.inl i))| ≤ 1/10000) :
    ∀ t∈Icc (0:ℝ) (3/2),
      (∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000)) ∧
      (∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) (1001/1000)) := by
  have hg : G.data.activity.g=1/100 := by
    rw [hd]
    norm_num [mind,A595Carried.Source.withOutput,A595Carried.Source.withAttention,
      A595Carried.Source.withGain,scaledPresence,pageDrive,EquationInstance.drift,RationalMind.toInstance,data]
  have hx : ∀ t∈Icc (0:ℝ) (3/2),∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000) := by
    intro t ht i
    refine ⟨(G.realPath t).property.1 i,?_⟩
    have hb := G.activity_from_bounds i (a:=0) (lo:=0) (hi:=99/100) (b:=1/10000)
      le_rfl ht.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun r _ ↦ ⟨(G.target_bounds i r).1,by have hb := (G.target_bounds i r).2.le;rw [hg] at hb;linarith⟩)
      (fun r hr ↦ by
        simp only [Real.toNNReal_zero,G.driver_zero,Pi.zero_apply,sub_zero]
        exact hnoise r ⟨hr.1,hr.2.trans ht.2⟩ i)
    have he : 0 ≤ Real.exp (-G.data.activity.ν*(t-0)) := (Real.exp_pos _).le
    have he₁ : Real.exp (-G.data.activity.ν*(t-0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [G.data.activity.ν_pos,ht.1])
    have hs := mul_le_mul_of_nonneg_right (hx0 i) he
    dsimp only [referenceActivity,PhysicalGlobalData.x] at hb
    nlinarith [hb.2]
  intro t ht
  refine ⟨hx t ht,fun i ↦ ⟨(G.realPath t).property.2 i (),?_⟩⟩
  have hb := actual_trace_upper G i () le_rfl ht.1 (hr0 i)
    (fun s hs ↦ (hx s ⟨hs.1,hs.2.trans ht.2⟩ i).2)
  nlinarith [Real.exp_pos (-G.data.rate ()*(t-0))]

/-- RD7.6 is a consequence of the original integral equations. In
particular no relation or value box is made into a physical boundary. -/
theorem signed_enclosure (G : PhysicalGlobalData 6 2 Unit Unit)
    {ε noise : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1/1000000) (hd : G.data=(mind ε noise).drift)
    (hx : ∀ t∈Icc (0:ℝ) (3/2),∀ i,mindActivity (G.state t) i∈Icc (0:ℝ) (1001/1000))
    (hr : ∀ t∈Icc (0:ℝ) (3/2),∀ i,mindTrace (G.state t) i ()∈Icc (0:ℝ) (1001/1000))
    (hW0 : ∀ i j,mindRelation (G.state 0) i j=0)
    (hv0 : ∀ i b,|mindValue (G.state 0) i b ()| ≤ 1)
    (hu : ∀ t∈Icc (0:ℝ) (3/2),∀ i,G.input t i∈Icc (0:ℝ) 10)
    (hprimary : ∀ t∈Icc (0:ℝ) (3/2),∀ b,|G.input t (if b=(0:Fin 2) then 4 else 5)| ≤ 1/5)
    (hq : ∀ t∈Icc (0:ℝ) (3/2),∀ i,G.pulse t i∈({0,1}:Set ℝ))
    (hnoise : ∀ t∈Icc (0:ℝ) (3/2),∀ c,mindFloor c=false → |G.driver t.toNNReal c| ≤ ε) :
    ∀ t∈Icc (0:ℝ) (3/2),
      ‖relationBank (G.state t)‖ < 86*ε ∧
      ‖valueBank (G.state t)‖ < 2 ∧
      ∀ i b,|mindValue (G.state t) i b ()-mindValue (G.state 0) i b ()| < 3*ε := by
  have hw := coordinate_bound G (A:=Fin 6 × Fin 6) (fun ij ↦ .inl ij) (fun _ ↦ rfl)
    (H:=3/2) (start:=0) (noise:=ε) (forcing:=12*ε) (rate:=501/500)
    (by norm_num) le_rfl he.le (by positivity) (by norm_num)
    (fun ij ↦ by change |mindRelation (G.state 0) ij.1 ij.2| ≤ 0;rw [hW0,abs_zero])
    (fun t ht ij ↦ hnoise t ht _ rfl)
    (fun t ht ij ↦ by
      rw [hd]
      exact relation_field_bound he.le he₁ noise (G.state t) (G.input t) (G.pulse t)
        (hx t ht) (hr t ht) (hu t ht) (hq t ht) ij.1 ij.2)
  have hv := coordinate_bound G (A:=Fin 6 × Fin 2) (fun ib ↦ .inr (.inr (.inl (ib.1,ib.2,()))))
    (fun _ ↦ rfl) (H:=3/2) (start:=1) (noise:=ε) (forcing:=(2/5)*ε) (rate:=(3303/25)*ε^2)
    (by norm_num) (by norm_num) he.le (by positivity) (by positivity)
    (fun ib ↦ hv0 ib.1 ib.2) (fun t ht ib ↦ hnoise t ht _ rfl)
    (fun t ht ib ↦ by
      rw [hd]
      exact value_field_bound he.le noise (G.state t) (G.input t) (G.pulse t)
        (hx t ht) (hr t ht) (hprimary t ht) ib.1 ib.2)
  have hvsmall : ∀ t∈Icc (0:ℝ) (3/2),‖valueBank (G.state t)‖ < 2 := by
    intro t ht
    have hs := mul_nonneg he.le (sub_nonneg.mpr he₁)
    have hexp : Real.exp ((3303/25)*ε^2*t) < 1001/1000 := exp_small (by
      have hm := mul_le_mul_of_nonneg_left ht.2 (by positivity : (0:ℝ) ≤ (3303/25)*ε^2)
      nlinarith)
    have hg := hv t ht
    change ‖valueBank (G.state t)‖ ≤ _ at hg
    nlinarith [mul_lt_mul_of_pos_left hexp (by positivity : (0:ℝ) < 1+ε+(2/5)*ε*(3/2))]
  intro t ht
  refine ⟨?_,hvsmall t ht,fun i b ↦ ?_⟩
  · have hh := hw t ht
    change ‖relationBank (G.state t)‖ ≤ _ at hh
    have hexp := (Real.exp_le_exp.mpr (show (501/500)*t ≤ 1503/1000 by linarith [ht.2])).trans_lt exp_1503
    have hm := mul_lt_mul_of_pos_left hexp (by positivity : (0:ℝ) < 0+ε+12*ε*(3/2))
    nlinarith
  · have hm := coordinate_movement G (.inr (.inr (.inl (i,b,())))) rfl ht.1
      (hnoise t ht _ rfl) (forcing:=(401/1000)*ε) (fun s hs ↦ by
        rw [hd]
        have ht' : s∈Icc (0:ℝ) (3/2) := ⟨hs.1,hs.2.trans ht.2⟩
        have hf := value_field_bound he.le noise (G.state s) (G.input s) (G.pulse s)
          (hx s ht') (hr s ht') (hprimary s ht') i b
        have hb := hvsmall s ht'
        have hsquare := mul_nonneg he.le (sub_nonneg.mpr he₁)
        have hmul := mul_le_mul_of_nonneg_left hb.le (sq_nonneg ε)
        nlinarith)
    change |mindValue (G.state t) i b ()-mindValue (G.state 0) i b ()| ≤ _ at hm
    have hmul := mul_le_mul_of_nonneg_left ht.2 he.le
    nlinarith

end
end MindFormal.A641Practice.Preparation
