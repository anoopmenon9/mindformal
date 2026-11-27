import MindFormal.Chapters.Ch16.A695LogicPaper.DrawScores
import MindFormal.Run.A695LogicPaper.DrawActivity

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal

/-- Equal foreground drives need no exchangeability of the inherited state.
The discrepancy includes all relations, traces, pulses and live values. -/
theorem target_contrast (n : ℕ) (P : EnvelopeParameters n)
    (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hdata : G.data=P.parameters.mind.drift) (t : ℝ) (i j : Fin (n+4))
    (hu : ∀ k,0 ≤ G.input t k) (hij : G.input t i=G.input t j)
    (hx : ∀ k,G.x t k ≤ 2) (hr : ∀ k,G.r t k () ≤ 2)
    (hW : ∀ k l,|G.W t k l| ≤ 2*P.K) :
    |G.target i t-G.target j t| ≤ 2*(4*(n+4)*P.K+5*P.parameters.χ) := by
  let raw := fun k ↦ rawInput
    (fun l ↦ P.parameters.mind.drive (G.input t l) (G.pulse t l) (mindValue (G.state t) l))
    (fun l ↦ P.parameters.mind.residue (mindTrace (G.state t) l))
    (mindRelation (G.state t)) (mindActivity (G.state t)) k
  have herr (k : Fin (n+4)) : |raw k-sensoryGain (n+4)*G.input t k| ≤
      4*(n+4)*P.K+5*P.parameters.χ := by
    have hh := computational_raw_discrepancy P.parameters (G.input t) (G.pulse t) (G.realPath t)
      P.K_pos.le hu (G.pulse_mem t) hx hr hW k
    change |raw k-sensoryGain (n+4)*G.input t k| ≤ 4*↑(n+4)*P.K+5*P.parameters.χ at hh
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hh
  have hraw : |raw i-raw j| ≤ 2*(4*(n+4)*P.K+5*P.parameters.χ) := by
    have he : raw i-raw j=(raw i-sensoryGain (n+4)*G.input t i)-
        (raw j-sensoryGain (n+4)*G.input t j) := by rw [hij]; ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith [herr i,herr j])
  have hJ (k : Fin (n+4)) : G.J t k=max (raw k) 0 := by
    change G.data.transform.ψ _=_
    rw [hdata]
    rfl
  have hpool : 1 ≤ pool 1 (G.J t) := by
    have hh : 0 ≤ ∑ k,G.J t k := Finset.sum_nonneg fun k _ ↦ by rw [hJ]; positivity
    exact le_add_of_nonneg_right hh
  have hp : 0<pool 1 (G.J t) := lt_of_lt_of_le zero_lt_one hpool
  have hj := (abs_max_sub_max_le_abs (raw i) (raw j) 0).trans hraw
  have ht (k : Fin (n+4)) : G.target k t=
      max (G.J t k/pool 1 (G.J t)-activityFloor (n+4)) 0 := by
    change normalizedTarget G.data.activity.σ G.data.activity.g (G.J t) k=_
    rw [hdata]
    change max (G.J t k/pool 1 (G.J t)-activityFloor (↑(n+4) : ℝ)) 0=_
    simp only [Nat.cast_add,Nat.cast_ofNat]
  rw [ht,ht]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  rw [hJ,hJ]
  have hk := P.K_pos
  have hχ := P.parameters.χ_pos
  exact hj.trans (le_mul_of_one_le_right (by positivity) hpool)

def biasBound (n : ℕ) (P : EnvelopeParameters n) : ℝ :=
  (11/5)*Real.exp (-P.parameters.ν)+2*(4*(n+4)*P.K+5*P.parameters.χ)+4*P.parameters.χ

/-- CRS.1's entire inherited bias is bounded on the same full innovation
certificate that proves the actual winner and re-entry. -/
theorem score_contrast_error (n : ℕ) (P : EnvelopeParameters n)
    (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hdata : G.data=P.parameters.mind.drift) (hreads : G.reads=P.parameters.mind.reads)
    {a : ℝ} (ha : 0 ≤ a) (entry : Entry n P G a) (noise : Innovation n P G a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1,∃ fg : Finset (Fin (n+4)),
      1 ≤ fg.card ∧ fg.card ≤ 2 ∧ G.input (a+t)=sensoryCode n fg)
    (hinput : ∀ t ∈ Ioc (0 : ℝ) 1,
      G.input (a+t)=sensoryCode n ({1,2} : Finset (Fin (n+4)))) :
    |G.reads.scores false (G.realPath (a+1)) 2-G.reads.scores false (G.realPath (a+1)) 1-
      (activityFilter G a 2 1-activityFilter G a 1 1)| ≤ biasBound n P := by
  have hsize : (4 : ℝ) ≤ n+4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := room_bounds hsize
  have hc := joint_clearance n P G hdata ha hcode entry.lower entry.upper
    entry.traces entry.relations noise.activity noise.relations
  have hr := trace_upper_from G ha hsize entry.upper entry.traces noise.activity
  have hk := P.K_pos
  have hχ := P.parameters.χ_pos
  have hd : 0 ≤ 2*(4*(n+4)*P.K+5*P.parameters.χ) := by positivity
  have ht (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
      |G.target 2 (a+s)-G.target 1 (a+s)| ≤ 2*(4*(n+4)*P.K+5*P.parameters.χ) := by
    apply target_contrast n P G hdata (a+s) 2 1
    · intro k
      rw [hinput s hs]
      exact (sensory_code_bounds n {1,2} k).1.le
    · rw [hinput s hs]
      simp [sensoryCode]
    · exact fun k ↦ ((hc s ⟨hs.1.le,hs.2⟩).1 k).2.le
    · exact hr s ⟨hs.1.le,hs.2⟩
    · exact fun k l ↦ ((hc s ⟨hs.1.le,hs.2⟩).2 k l).le
  have he : |G.x a 2-G.x a 1| ≤ (11/5 : ℝ) := by
    have h2 : 0 ≤ G.x a 2 := (G.realPath a).property.1 2
    have h1 : 0 ≤ G.x a 1 := (G.realPath a).property.1 1
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg h2,abs_of_nonneg h1]
      linarith [entry.upper 2,entry.upper 1])
  have hx := activity_contrast_error G 2 1 ha zero_le_one hd
    (fun s hs ↦ ⟨hm.1.trans ((hc s hs).1 2).1,hm.1.trans ((hc s hs).1 1).1⟩) ht he
  have e2 := computational_score_error P.parameters G (a+1) false 2
  have e1 := computational_score_error P.parameters G (a+1) false 1
  rw [← hreads] at e2 e1
  have hec : |(G.reads.scores false (G.realPath (a+1)) 2-G.x (a+1) 2)-
      (G.reads.scores false (G.realPath (a+1)) 1-G.x (a+1) 1)| ≤ 4*P.parameters.χ :=
    (abs_sub _ _).trans (by linarith)
  have hident : G.reads.scores false (G.realPath (a+1)) 2-
      G.reads.scores false (G.realPath (a+1)) 1-
      (activityFilter G a 2 1-activityFilter G a 1 1)=
      (G.x (a+1) 2-G.x (a+1) 1-(activityFilter G a 2 1-activityFilter G a 1 1))+
      ((G.reads.scores false (G.realPath (a+1)) 2-G.x (a+1) 2)-
        (G.reads.scores false (G.realPath (a+1)) 1-G.x (a+1) 1)) := by ring
  rw [hident]
  have hh := (abs_add_le _ _).trans (add_le_add hx hec)
  have hν : G.data.activity.ν=P.parameters.ν := by rw [hdata]; rfl
  simpa only [biasBound,hν,mul_one,mul_comm (11/5 : ℝ)] using hh

end
end MindFormal.A695LogicPaper.PrivatePaper
