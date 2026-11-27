import MindFormal.Example.A617Judgment.SupportInputWriters
import MindFormal.Tools.A617Judgment.SupportQueryWriterBounds
import MindFormal.Run.A617Judgment.SupportIncrement
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning.Parameters
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d] (P : Parameters d)

omit [NeZero d]

def queryRelationRate (X K UQ : ℝ) : ℝ :=
  P.m*(X*((1-P.β)*(UQ*(P.ε+P.Ls))+P.β*X)+
    ((d+3)*(1-P.β)*X^2+P.β*X)*K)
def queryValueRate (X V : ℝ) : ℝ := P.η*(d+3)*(2*P.rate+1/P.τ)*X^2*V

theorem query_rates_nonneg {X K V UQ : ℝ} (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hV : 0 ≤ V) (hU : 0 ≤ UQ) :
    0 ≤ P.queryRelationRate X K UQ ∧ 0 ≤ P.queryValueRate X V := by
  have hm := P.m_pos
  have hη := P.η_pos
  have hβ := P.β_pos
  have hζ : 0 ≤ 1-P.β := sub_nonneg.mpr P.β_lt_one.le
  have hε := P.ε_pos
  have hLs := P.Ls_pos
  have hlr := P.rate_pos
  have hτ := P.τ_pos
  constructor <;> dsimp only [queryRelationRate,queryValueRate] <;> positivity

theorem query_displacement (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData P.mind.drift)
    {a h H X K V UQ bw bv : ℝ} (ha : 0 ≤ a) (hh : h ∈ Icc 0 H)
    (hX : 0 ≤ X) (hK : 0 ≤ K) (hV : 0 ≤ V) (hU : 0 ≤ UQ)
    (u : Port d → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ UQ) (hp : ∀ b, u (primaryPort d b) = 0)
    (hin : ∀ s ∈ Ioc a (a + h), G.input s = u)
    (hq : ∀ s ∈ Ioc a (a + h), G.pulse s = 0)
    (hx : ∀ s ∈ Ioc a (a + h), ∀ i, mindActivity (G.state s) i ≤ X)
    (hr : ∀ s ∈ Ioc a (a + h), ∀ i, mindTrace (G.state s) i () ≤ X)
    (hW : ∀ s ∈ Ioc a (a + h), ∀ i j, |mindRelation (G.state s) i j| ≤ K)
    (hv : ∀ s ∈ Ioc a (a + h), ∀ i b, |mindValue (G.state s) i b ()| ≤ V)
    (hnW : ∀ i j, |G.driver (a + h).toNNReal (.inl (i, j)) -
      G.driver a.toNNReal (.inl (i, j))| ≤ bw)
    (hnv : ∀ i b, |G.driver (a + h).toNNReal (.inr (.inr (.inl (i, b, ())))) -
      G.driver a.toNNReal (.inr (.inr (.inl (i, b, ()))))| ≤ bv) :
    (∀ i j,|mindRelation (G.state (a+h)) i j-mindRelation (G.state a) i j| ≤
      H*P.queryRelationRate X K UQ+bw) ∧
    (∀ i b,|mindValue (G.state (a+h)) i b ()-mindValue (G.state a) i b ()| ≤
      H*P.queryValueRate X V+bv) := by
  have hε := P.ε_pos
  have hLs := P.Ls_pos
  have hE : 0 ≤ UQ*(P.ε+P.Ls) := by positivity
  have hdrive (z : MindState (Port d) 2 Unit Unit) (i : Port d) :
      |u i*(P.ε+salience P.Ls (mindValue z i))| ≤ UQ*(P.ε+P.Ls) := by
    have hs := salience_bounds P.Ls_pos.le (mindValue z i)
    rw [abs_of_nonneg (mul_nonneg (hu i).1 (by linarith [hs.1]))]
    exact mul_le_mul (hu i).2 (by linarith [hs.2]) (by linarith [hs.1]) hU
  have hxa (s : ℝ) (hs : s ∈ Ioc a (a+h)) (i : Port d) :
      |mindActivity (G.state s) i| ≤ X := by
    have h0 : 0 ≤ mindActivity (G.state s) i := (G.realPath s).property.1 i
    rw [abs_of_nonneg h0]
    exact hx s hs i
  have hra (s : ℝ) (hs : s ∈ Ioc a (a+h)) (i : Port d) :
      |mindTrace (G.state s) i ()| ≤ X := by
    have h0 : 0 ≤ mindTrace (G.state s) i () := (G.realPath s).property.2 i ()
    rw [abs_of_nonneg h0]
    exact hr s hs i
  have hc := P.query_rates_nonneg hX hK hV hU
  constructor
  · intro i j
    have hd := native_increment_envelope G (.inl (i,j)) rfl ha hh.1
      (fun _ ↦ P.queryRelationRate X K UQ) continuous_const (by
        intro s hs
        have hs' : s ∈ Ioc a (a+h) := ⟨hs.1,hs.2.le⟩
        rw [hdata,hin s hs',hq s hs',P.native_II]
        have hb := query_relation_bound P.β_pos.le P.β_lt_one.le P.m_pos.le hX hK hE
          (fun k ↦ u k*(P.ε+salience P.Ls (mindValue (G.state s) k)))
          (mindActivity (G.state s)) (fun j ↦ mindTrace (G.state s) j ())
          (mindRelation (G.state s)) (hdrive (G.state s)) (hxa s hs') (hra s hs') (hW s hs') i j
        simpa only [queryRelationRate,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] using hb)
      (hnW i j)
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hd
    exact hd.trans (add_le_add (mul_le_mul_of_nonneg_right hh.2 hc.1) le_rfl)
  · intro i b
    have hd := native_increment_envelope G (.inr (.inr (.inl (i,b,())))) rfl ha hh.1
      (fun _ ↦ P.queryValueRate X V) continuous_const (by
        intro s hs
        have hs' : s ∈ Ioc a (a+h) := ⟨hs.1,hs.2.le⟩
        have hz : PhysicalMindState (G.state s) := (G.realPath s).property
        rw [hdata,hin s hs',hq s hs',P.native_III_no_primary u hp (G.state s) hz]
        have hb := blank_value_bound P.η_pos.le P.rate_pos.le P.τ_pos hX hX hV
          (mindActivity (G.state s)) (fun j ↦ mindTrace (G.state s) j ())
          (fun j b ↦ mindValue (G.state s) j b ()) (hxa s hs') (hra s hs') (hv s hs') i b
        simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at hb
        exact hb.trans_eq (by unfold queryValueRate; ring)) (hnv i b)
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hd
    exact hd.trans (add_le_add (mul_le_mul_of_nonneg_right hh.2 hc.2) le_rfl)

end
end MindFormal.A617Judgment.SupportLearning.Parameters
