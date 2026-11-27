import MindFormal.Example.A617Judgment.SupportBlankTrace
import MindFormal.Example.A617Judgment.SupportInputWriters
import MindFormal.Tools.A617Judgment.SupportBlankWriterBounds
import MindFormal.Tools.A617Judgment.SupportBlankBudget
import MindFormal.Run.A617Judgment.SupportIncrement
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d)

omit [NeZero d]

def blankGamma (K : ℝ) : ℝ := P.activity.ν*(1-P.blankRate K)
def blankC (K : ℝ) : ℝ := min P.rate (P.blankGamma K)
def blankRelationError (X K bx bw Lb : ℝ) : ℝ :=
  P.m*(((1-P.β)*(d+3)*K+P.β)*
    Real.sqrt (blankR2 X P.rate (P.blankC K) (P.blankFloor K bx) Lb*
      blankX2 X (P.blankGamma K) (P.blankFloor K bx) Lb)+
    P.β*K*blankX1 X (P.blankGamma K) (P.blankFloor K bx) Lb)+bw
def blankValueError (X K V bx bv Lb : ℝ) : ℝ :=
  P.η*(d+3)*V*(P.rate*
    Real.sqrt (blankR2 X P.rate (P.blankC K) (P.blankFloor K bx) Lb*
      blankX2 X (P.blankGamma K) (P.blankFloor K bx) Lb)+
    (P.rate+1/P.τ)*blankR2 X P.rate (P.blankC K) (P.blankFloor K bx) Lb)+bv

/-- Source S18, on a stopped prefix: the blank moves every relation and
both values by the displayed integral budgets, retaining the entering
activity, entering trace, and original innovation increments. -/
theorem blank_displacement (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData P.mind.drift)
    {a h Lb X K V bx bw bv : ℝ} (ha : 0 ≤ a) (hh : h ∈ Icc 0 Lb)
    (hX : 0 < X) (hK : 0 ≤ K) (hV : 0 ≤ V) (hbx : 0 ≤ bx)
    (hL : P.blankRate K < 1)
    (hstart : ∀ i, mindActivity (G.state a) i ≤ X)
    (hrstart : ∀ i, mindTrace (G.state a) i () ≤ X)
    (hW : ∀ s ∈ Ioc a (a + h), ∀ i j, |mindRelation (G.state s) i j| ≤ K)
    (hval : ∀ s ∈ Ioc a (a + h), ∀ i b, |mindValue (G.state s) i b ()| ≤ V)
    (hu : ∀ s ∈ Ioc a (a + h), G.input s = 0)
    (hq : ∀ s ∈ Ioc a (a + h), G.pulse s = 0)
    (hnx : ∀ s ∈ Icc a (a + h), ∀ i,
      |G.driver s.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ bx)
    (hnW : ∀ i j, |G.driver (a + h).toNNReal (.inl (i, j)) -
      G.driver a.toNNReal (.inl (i, j))| ≤ bw)
    (hnv : ∀ i b, |G.driver (a + h).toNNReal (.inr (.inr (.inl (i, b, ())))) -
      G.driver a.toNNReal (.inr (.inr (.inl (i, b, ()))))| ≤ bv) :
    (∀ i j,|mindRelation (G.state (a+h)) i j-mindRelation (G.state a) i j| ≤
      P.blankRelationError X K bx bw Lb) ∧
    (∀ i b,|mindValue (G.state (a+h)) i b ()-mindValue (G.state a) i b ()| ≤
      P.blankValueError X K V bx bv Lb) := by
  have hm := P.m_pos
  have hβ := P.β_pos
  have hη := P.η_pos
  have hlr := P.rate_pos
  have hτ := P.τ_pos
  let γ := P.blankGamma K
  let c := P.blankC K
  let e := P.blankFloor K bx
  let f := blankXEnvelope X γ e
  let r := blankREnvelope X P.rate c e
  have hγ : 0 < γ := mul_pos P.activity.ν_pos (sub_pos.mpr hL)
  have hc : 0 < c := lt_min P.rate_pos hγ
  have he : 0 ≤ e := by dsimp [e,blankFloor]; positivity
  have hf : Continuous f := by dsimp only [f]; unfold blankXEnvelope; fun_prop
  have hr : Continuous r := by dsimp only [r]; unfold blankREnvelope; fun_prop
  have hζ : 0 ≤ 1-P.β := sub_nonneg.mpr P.β_lt_one.le
  have hcoef : 0 ≤ (1-P.β)*(d+3)*K+P.β := by positivity
  have hxb := P.blank_enclosure G hdata ha hh.1 hX.le hK hbx hL hstart hW hu hq hnx
  have hrb := P.blank_trace_enclosure G hdata ha hh.1 hX.le hK hbx hL hstart hrstart hW hu hq hnx
  have hxabs (s : ℝ) (hs : s ∈ Ioo a (a+h)) (i : Port d) :
      |mindActivity (G.state s) i| ≤ f (s-a) := by
    have hi : s-a ∈ Icc 0 h := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hb := hxb (s-a) hi i
    rw [add_sub_cancel] at hb
    have hx0 : 0 ≤ mindActivity (G.state s) i := (G.realPath s).property.1 i
    rw [abs_of_nonneg hx0]
    simpa only [f,γ,blankGamma,blankError,blankXEnvelope,neg_mul] using hb
  have hrabs (s : ℝ) (hs : s ∈ Ioo a (a+h)) (i : Port d) :
      |mindTrace (G.state s) i ()| ≤ r (s-a) := by
    have hi : s-a ∈ Icc 0 h := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hb := hrb (s-a) hi i
    rw [add_sub_cancel] at hb
    have hr0 : 0 ≤ mindTrace (G.state s) i () := (G.realPath s).property.2 i ()
    rw [abs_of_nonneg hr0]
    exact hb
  have hf0 (s : ℝ) : 0 ≤ f s := by dsimp [f,blankXEnvelope]; positivity
  have hr0 (s : ℝ) (hs : a ≤ s) : 0 ≤ r (s-a) := by
    have hsa : 0 ≤ s-a := sub_nonneg.mpr hs
    dsimp [r,blankREnvelope]
    positivity
  constructor
  · intro i j
    let F := fun s ↦ P.m*((1-P.β)*(d+3)*K+P.β)*(f s*r s)+P.m*P.β*K*f s
    have hF : Continuous F := by dsimp only [F]; fun_prop
    have hd := native_increment_envelope G (.inl (i,j)) rfl ha hh.1 F hF (by
      intro s hs
      rw [hdata,hu s ⟨hs.1,hs.2.le⟩,hq s ⟨hs.1,hs.2.le⟩,P.native_II]
      simp only [Pi.zero_apply,zero_mul]
      have hb := blank_relation_bound P.β_pos.le P.β_lt_one.le P.m_pos.le
        (hf0 (s-a)) (hr0 s hs.1.le) hK
        (mindActivity (G.state s)) (fun j ↦ mindTrace (G.state s) j ())
        (mindRelation (G.state s)) (hxabs s hs) (hrabs s hs) (hW s ⟨hs.1,hs.2.le⟩) i j
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at hb
      exact hb.trans_eq (by dsimp only [F]; ring)) (hnW i j)
    have hi := blank_combination_integral hX hγ P.rate_pos.le hc he hh
      (mul_nonneg P.m_pos.le hcoef) (le_rfl : (0 : ℝ) ≤ 0)
      (by positivity : 0 ≤ P.m*P.β*K)
    simp only [zero_mul,add_zero] at hi
    calc
      _ ≤ (∫ s in 0..h,F s)+bw := hd
      _ ≤ _ := add_le_add hi (le_rfl : bw ≤ bw)
      _ = P.blankRelationError X K bx bw Lb := by
        dsimp only [blankRelationError,γ,c,e]
        ring
  · intro i b
    let F := fun s ↦ (P.η*(d+3)*V*P.rate)*(f s*r s)+
      (P.η*(d+3)*V*(P.rate+1/P.τ))*(r s)^2
    have hF : Continuous F := by dsimp only [F]; fun_prop
    have hd := native_increment_envelope G (.inr (.inr (.inl (i,b,())))) rfl ha hh.1 F hF (by
      intro s hs
      have hz : PhysicalMindState (G.state s) := (G.realPath s).property
      rw [hdata,hu s ⟨hs.1,hs.2.le⟩,hq s ⟨hs.1,hs.2.le⟩,
        P.native_III_no_primary 0 (by simp) (G.state s) hz]
      have hb := blank_value_bound P.η_pos.le P.rate_pos.le P.τ_pos
        (hf0 (s-a)) (hr0 s hs.1.le) hV
        (mindActivity (G.state s)) (fun j ↦ mindTrace (G.state s) j ())
        (fun j b ↦ mindValue (G.state s) j b ()) (hxabs s hs) (hrabs s hs)
        (hval s ⟨hs.1,hs.2.le⟩) i b
      simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at hb
      exact hb.trans_eq (by dsimp only [F]; ring)) (hnv i b)
    have hi := blank_combination_integral hX hγ P.rate_pos.le hc he hh
      (by positivity : 0 ≤ P.η*(d+3)*V*P.rate)
      (by positivity : 0 ≤ P.η*(d+3)*V*(P.rate+1/P.τ)) (le_rfl : (0 : ℝ) ≤ 0)
    simp only [zero_mul,add_zero] at hi
    calc
      _ ≤ (∫ s in 0..h,F s)+bv := hd
      _ ≤ _ := add_le_add hi (le_rfl : bv ≤ bv)
      _ = P.blankValueError X K V bx bv Lb := by
        dsimp only [blankValueError,γ,c,e]
        ring

end
end MindFormal.A617Judgment.SupportLearning.Parameters
