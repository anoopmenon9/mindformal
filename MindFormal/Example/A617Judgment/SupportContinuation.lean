import MindFormal.Example.A617Judgment.SupportBlankDisplacement
import MindFormal.Example.A617Judgment.SupportQueryDisplacement
import MindFormal.Example.A617Judgment.SupportSlowPath
import MindFormal.Tools.A617Judgment.SupportCapFrom
set_option linter.style.header false

namespace MindFormal.A617Judgment.SupportLearning
noncomputable section
open Set MeasureTheory
open scoped NNReal
attribute [local instance] Classical.decEq Classical.propDecidable
variable {d : ℕ} [NeZero d]

omit [NeZero d]

def slowCeiling (W V : ℝ) : Slow d → ℝ
  | .inl _ => W
  | .inr _ => V

namespace Parameters
variable (P : Parameters d)

/-- The strict S18 cap closure carries the acquired bank into the blank
and query. The reference here is later instantiated by the computed
S13--S15 bank, and the entering error is proved by acquisition_event. -/
theorem continuation_path (G : PhysicalGlobalData (d + 3) 2 Unit Unit)
    (hdata : G.data = canonicalPresenceData P.mind.drift)
    {a Lb H X K V UQ bxB bwB bvB bwQ bvQ Δ Kbar Vbar : ℝ}
    (ha : 0 ≤ a) (hLb : 0 ≤ Lb) (hH : 0 ≤ H) (hX : 0 < X)
    (hK : 0 < K) (hV : 0 < V) (hU : 0 ≤ UQ)
    (hbxB : 0 ≤ bxB) (hbwQ : 0 ≤ bwQ) (hbvQ : 0 ≤ bvQ)
    (hL : P.blankRate K < 1)
    (ref : Slow d → ℝ)
    (href : ∀ c, |ref c| ≤ slowCeiling Kbar Vbar c)
    (hstartcap : ∀ c, |slowState (G.state a) c| < slowCeiling K V c)
    (hstart : ∀ c, |slowState (G.state a) c - ref c| ≤ Δ)
    (hxstart : ∀ i, mindActivity (G.state a) i ≤ X)
    (hrstart : ∀ i, mindTrace (G.state a) i () ≤ X)
    (hx : ∀ t ∈ Icc 0 (Lb + H), ∀ i, mindActivity (G.state (a + t)) i ≤ X)
    (htr : ∀ t ∈ Icc 0 (Lb + H), ∀ i, mindTrace (G.state (a + t)) i () ≤ X)
    (hpulse : ∀ t ∈ Ioc a (a + (Lb + H)), G.pulse t = 0)
    (hblank : ∀ t ∈ Ioc a (a + Lb), G.input t = 0)
    (u : Port d → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ UQ) (huP : ∀ b, u (primaryPort d b) = 0)
    (hquery : ∀ t ∈ Ioc (a + Lb) (a + (Lb + H)), G.input t = u)
    (hnxB : ∀ t ∈ Icc a (a + Lb), ∀ i,
      |G.driver t.toNNReal (.inr (.inl i)) - G.driver a.toNNReal (.inr (.inl i))| ≤ bxB)
    (hnWB : ∀ t ∈ Icc a (a + Lb), ∀ i j,
      |G.driver t.toNNReal (.inl (i, j)) - G.driver a.toNNReal (.inl (i, j))| ≤ bwB)
    (hnvB : ∀ t ∈ Icc a (a + Lb), ∀ i b,
      |G.driver t.toNNReal (.inr (.inr (.inl (i, b, ())))) -
        G.driver a.toNNReal (.inr (.inr (.inl (i, b, ()))))| ≤ bvB)
    (hnWQ : ∀ t ∈ Icc (a + Lb) (a + (Lb + H)), ∀ i j,
      |G.driver t.toNNReal (.inl (i, j)) - G.driver (a + Lb).toNNReal (.inl (i, j))| ≤ bwQ)
    (hnvQ : ∀ t ∈ Icc (a + Lb) (a + (Lb + H)), ∀ i b,
      |G.driver t.toNNReal (.inr (.inr (.inl (i, b, ())))) -
        G.driver (a + Lb).toNNReal (.inr (.inr (.inl (i, b, ()))))| ≤ bvQ)
    (hWK : Kbar + (Δ + P.blankRelationError X K bxB bwB Lb +
      H * P.queryRelationRate X K UQ + bwQ) < K)
    (hVV : Vbar + (Δ + P.blankValueError X K V bxB bvB Lb +
      H * P.queryValueRate X V + bvQ) < V) :
    (∀ t ∈ Icc 0 (Lb+H),∀ c,|slowState (G.state (a+t)) c| < slowCeiling K V c) ∧
    (∀ t ∈ Icc 0 (Lb+H),∀ c,|slowState (G.state (a+t)) c-ref c| ≤
      slowCeiling (Δ+P.blankRelationError X K bxB bwB Lb+H*P.queryRelationRate X K UQ+bwQ)
        (Δ+P.blankValueError X K V bxB bvB Lb+H*P.queryValueRate X V+bvQ) c) := by
  let EB : Slow d → ℝ := slowCeiling (P.blankRelationError X K bxB bwB Lb)
    (P.blankValueError X K V bxB bvB Lb)
  let RQ : Slow d → ℝ := slowCeiling (P.queryRelationRate X K UQ) (P.queryValueRate X V)
  let bQ : Slow d → ℝ := slowCeiling bwQ bvQ
  let δ := fun c : Slow d ↦ Δ+EB c+H*RQ c+bQ c
  have hrate := P.query_rates_nonneg hX.le hK.le hV.le hU
  suffices hclose :
      (∀ t ∈ Icc 0 (Lb+H),∀ c,|slowState (G.state (a+t)) c| < slowCeiling K V c) ∧
      (∀ t ∈ Icc 0 (Lb+H),∀ c,|slowState (G.state (a+t)) c-ref c| ≤ δ c) by
    refine ⟨hclose.1,?_⟩
    intro t ht c
    cases c <;> exact hclose.2 t ht _
  apply coordinate_cap_close_from (add_nonneg hLb hH)
    (slowCeiling K V) (slowCeiling Kbar Vbar) δ
    (fun c ↦ by cases c <;> assumption)
    (fun c ↦ by cases c <;> assumption)
    (fun t ↦ slowState (G.state (a+t))) (fun _ ↦ ref)
    ((slowPath_continuous G).comp (continuous_const.add continuous_id))
    (by simpa only [add_zero] using hstartcap)
    (fun _ _ ↦ href)
  intro t ht hstop c
  have hW (s : ℝ) (hs : s ∈ Ioc a (a+t)) (i j : Port d) :
      |mindRelation (G.state s) i j| ≤ K := by
    have hh := hstop (s-a) ⟨by linarith [hs.1],by linarith [hs.2]⟩ (.inl (i,j))
    simpa only [add_sub_cancel,slowState,slowCeiling] using hh
  have hv (s : ℝ) (hs : s ∈ Ioc a (a+t)) (i : Port d) (b : Fin 2) :
      |mindValue (G.state s) i b ()| ≤ V := by
    have hh := hstop (s-a) ⟨by linarith [hs.1],by linarith [hs.2]⟩ (.inr (i,b))
    simpa only [add_sub_cancel,slowState,slowCeiling] using hh
  have hbd (s : ℝ) (hs : s ∈ Icc 0 Lb) (hst : s ≤ t) :
      ∀ c,|slowState (G.state (a+s)) c-slowState (G.state a) c| ≤ EB c := by
    obtain ⟨hwb,hvb⟩ := P.blank_displacement G hdata ha hs hX hK.le hV.le hbxB hL
      hxstart hrstart
      (fun r hr ↦ hW r ⟨hr.1,by linarith [hr.2]⟩)
      (fun r hr ↦ hv r ⟨hr.1,by linarith [hr.2]⟩)
      (fun r hr ↦ hblank r ⟨hr.1,by linarith [hr.2,hs.2]⟩)
      (fun r hr ↦ hpulse r ⟨hr.1,by linarith [hr.2,hs.2,hH]⟩)
      (fun r hr ↦ hnxB r ⟨hr.1,by linarith [hr.2,hs.2]⟩)
      (hnWB (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩)
      (hnvB (a+s) ⟨by linarith [hs.1],by linarith [hs.2]⟩)
    intro c
    rcases c with ⟨i,j⟩|⟨i,b⟩
    · exact hwb i j
    · exact hvb i b
  by_cases htb : t ≤ Lb
  · have hb := hbd t ⟨ht.1,htb⟩ le_rfl c
    have hq0 : 0 ≤ H*RQ c+bQ c := by
      cases c <;> dsimp only [RQ,bQ,slowCeiling] <;> nlinarith [hrate.1,hrate.2]
    have he := abs_add_le
      (slowState (G.state (a+t)) c-slowState (G.state a) c)
      (slowState (G.state a) c-ref c)
    simp only [sub_add_sub_cancel] at he
    change |slowState (G.state (a+t)) c-ref c| ≤ Δ+EB c+H*RQ c+bQ c
    linarith [hstart c]
  · have hb := hbd Lb ⟨hLb,le_rfl⟩ (le_of_not_ge htb) c
    have hqtime : t-Lb ∈ Icc 0 H := ⟨by linarith,by linarith [ht.2]⟩
    have heq : a+Lb+(t-Lb)=a+t := by ring
    obtain ⟨hwq,hvq⟩ := P.query_displacement G hdata (add_nonneg ha hLb) hqtime
      hX.le hK.le hV.le hU u hu huP
      (fun r hr ↦ hquery r ⟨hr.1,by linarith [hr.2,ht.2]⟩)
      (fun r hr ↦ hpulse r ⟨by linarith [hr.1,hLb],by linarith [hr.2,ht.2]⟩)
      (fun r hr ↦ by
        have hh := hx (r-a) ⟨by linarith [hr.1,hLb],by linarith [hr.2,ht.2]⟩
        simpa only [add_sub_cancel] using hh)
      (fun r hr ↦ by
        have hh := htr (r-a) ⟨by linarith [hr.1,hLb],by linarith [hr.2,ht.2]⟩
        simpa only [add_sub_cancel] using hh)
      (fun r hr ↦ hW r ⟨by linarith [hr.1,hLb],by linarith [hr.2]⟩)
      (fun r hr ↦ hv r ⟨by linarith [hr.1,hLb],by linarith [hr.2]⟩)
      (by rw [heq]; exact hnWQ (a+t) ⟨by linarith,by linarith [ht.2]⟩)
      (by rw [heq]; exact hnvQ (a+t) ⟨by linarith,by linarith [ht.2]⟩)
    rw [heq] at hwq hvq
    have hq : |slowState (G.state (a+t)) c-slowState (G.state (a+Lb)) c| ≤ H*RQ c+bQ c := by
      rcases c with ⟨i,j⟩|⟨i,b⟩
      · exact hwq i j
      · exact hvq i b
    have he1 := abs_add_le
      (slowState (G.state (a+t)) c-slowState (G.state (a+Lb)) c)
      (slowState (G.state (a+Lb)) c-slowState (G.state a) c)
    have he2 := abs_add_le
      (slowState (G.state (a+t)) c-slowState (G.state a) c)
      (slowState (G.state a) c-ref c)
    simp only [sub_add_sub_cancel] at he1 he2
    change |slowState (G.state (a+t)) c-ref c| ≤ Δ+EB c+H*RQ c+bQ c
    linarith [hstart c]

end Parameters
end
end MindFormal.A617Judgment.SupportLearning
