import MindFormal.Chapters.Ch16.A695LogicPaper.DrawOrdinary

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.PrivatePaper
noncomputable section
open Set MeasureTheory A595Paper Logic.L82.Paper
open scoped NNReal

theorem foreground_scores (n : ℕ) (P : EnvelopeParameters n)
    (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hdata : G.data=P.parameters.mind.drift) (hreads : G.reads=P.parameters.mind.reads)
    {a : ℝ} (ha : 0 ≤ a) (entry : Entry n P G a) (noise : Innovation n P G a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ fg : Finset (Fin (n+4)),
      1 ≤ fg.card ∧ fg.card ≤ 2 ∧ G.input (a+t)=sensoryCode n fg)
    (fg : Finset (Fin (n+4))) (hl : 1 ≤ fg.card) (hu : fg.card ≤ 2)
    (hinput : ∀ t ∈ Ioc (0 : ℝ) 1, G.input (a+t)=sensoryCode n fg) :
    (∀ i ∈ fg, (40/100 : ℝ)<G.reads.scores false (G.realPath (a+1)) i) ∧
    (∀ i ∉ fg, G.reads.scores false (G.realPath (a+1)) i<13/100) ∧
    (∀ i ∈ fg, (1/5 : ℝ) ≤ G.x (a+1) i) ∧
    (∀ i ∉ fg, ¬ (1/5 : ℝ) ≤ G.x (a+1) i) := by
  have hsize : (4 : ℝ) ≤ n+4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := room_bounds hsize
  have hb : 0 ≤ activityNoiseRoom (n+4) := by
    unfold activityNoiseRoom activityRoom
    positivity
  have hν : 20 ≤ G.data.activity.ν := by rw [hdata]; exact P.parameters.ν_lower
  have hc := joint_clearance n P G hdata ha hcode entry.lower entry.upper
    entry.traces entry.relations noise.activity noise.relations
  have ht (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :=
    targets n P G hdata (a+s) fg hl hu (hinput s hs)
      (fun i ↦ ((hc s ⟨hs.1.le,hs.2⟩).1 i).2.le)
      (trace_upper_from G ha hsize entry.upper entry.traces noise.activity s ⟨hs.1.le,hs.2⟩)
      (fun i j ↦ ((hc s ⟨hs.1.le,hs.2⟩).2 i j).le)
  have hx (i : Fin (n+4)) (hi : i ∈ fg) : (81/200 : ℝ)<G.x (a+1) i := by
    have hh := (activity_window_bracket G ha zero_le_one i (lo := 41/100) (hi := 1)
      (by norm_num) zero_le_one (by norm_num) hb (noise.activity i)
      (fun s hs ↦ ⟨((ht s hs).2.1 i hi).le,by
        linarith [(G.target_bounds i (a+s)).2,G.data.activity.g_pos]⟩)).1
    apply foreground_unit_lower (x0 := G.x a i) hm.2
      ((G.realPath a).property.1 i) hν
    dsimp only [activityNoiseRoom] at hh
    simp only [mul_one] at hh
    convert hh using 1; ring
  have hxback (i : Fin (n+4)) (hi : i ∉ fg) : G.x (a+1) i<129/1000 := by
    have hh := (activity_window_bracket G ha zero_le_one i (lo := 0) (hi := 12/100)
      le_rfl (by norm_num) (by norm_num) hb (noise.activity i)
      (fun s hs ↦ ⟨(G.target_bounds i (a+s)).1,((ht s hs).2.2 i hi).le⟩)).2
    apply background_unit_upper hm.2 (entry.upper i) hν
    dsimp only [activityNoiseRoom] at hh
    simp only [mul_one] at hh
    convert hh using 1; ring
  have hχ : P.parameters.χ ≤ 1/16384 :=
    P.χ_bound.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  refine ⟨?_,?_,fun i hi ↦ by linarith [hx i hi],fun i hi ↦ ?_⟩
  · intro i hi
    have he := (abs_lt.mp (computational_score_error P.parameters G (a+1) false i)).1
    rw [hreads]
    linarith [hx i hi]
  · intro i hi
    have he := (abs_lt.mp (computational_score_error P.parameters G (a+1) false i)).2
    rw [hreads]
    linarith [hxback i hi]
  · exact not_le.mpr (by linarith [hxback i hi])

def drawPort {n : ℕ} (bit : Bool) : Fin (n+4) := if bit then 2 else 1

def actualBit {n : ℕ} (G : PhysicalGlobalData (n+4) 2 Unit Unit) (t : ℝ) : Bool :=
  decide (G.reads.scores false (G.realPath t) 1<G.reads.scores false (G.realPath t) 2)

/-- The bit selects the actual native maximum; ties use the existing
priority order. The previous V act supplies the unit release. -/
theorem draw_command (n : ℕ) (P : EnvelopeParameters n)
    (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hreads : G.reads=P.parameters.mind.reads) (hpause : G.pause=P.parameters.mind.pause)
    (H : ℝ≥0) {a : ℝ} (hH : a+1 ≤ H) (k : ℕ) (previous : Fin (n+4))
    (hevent : ((G.native H false).search k).event=some (a,previous))
    (hf : ∀ i ∈ ({1,2} : Finset (Fin (n+4))),
      (40/100 : ℝ)<G.reads.scores false (G.realPath (a+1)) i)
    (hb : ∀ i ∉ ({1,2} : Finset (Fin (n+4))),
      G.reads.scores false (G.realPath (a+1)) i<13/100) :
    ((G.native H false).search (k+1)).event=
      some (a+1,drawPort (actualBit G (a+1))) := by
  let score := G.reads.scores false (G.realPath (a+1))
  let correct : Fin (n+4) := drawPort (actualBit G (a+1))
  have hc : correct ∈ ({1,2} : Finset (Fin (n+4))) := by
    dsimp [correct,drawPort]
    split_ifs <;> simp
  have hmax : ∀ i,score i ≤ score correct := by
    intro i
    by_cases hi : i=1 ∨ i=2
    · rcases hi with rfl | rfl <;>
        dsimp [correct,drawPort,actualBit] <;> split_ifs <;> simp_all [score]
      linarith
    · have hh := hb i (by simpa using hi)
      have hhc := hf correct hc
      dsimp [score] at *
      linarith
  have h12 : (1 : Fin (n+4)) ≤ 2 := by
    change 1%(n+4) ≤ 2%(n+4)
    rw [Nat.mod_eq_of_lt (by omega : 1<n+4),Nat.mod_eq_of_lt (by omega : 2<n+4)]
    norm_num
  have hpriority : ∀ i,score i=score correct → correct ≤ i := by
    intro i he
    by_cases hi : i=1 ∨ i=2
    · rcases hi with rfl | rfl <;>
        dsimp [correct,drawPort,actualBit] at * <;> split_ifs at * <;>
        simp_all [score]
    · have hh := hb i (by simpa using hi)
      have hhc := hf correct hc
      dsimp [score] at he
      linarith
  have hr := (G.native H false).next_release k a previous hevent
  have hp : G.pause false=1 := by rw [hpause]; rfl
  simp only [hp] at hr
  have hg : 0 ≤ G.reads.guards false (G.realPath (a+1)) correct := by
    rw [hreads]
    change 0 ≤ P.parameters.mind.reads.scores false (G.realPath (a+1)) correct-3/10
    have hh := hf correct hc
    rw [hreads] at hh
    linarith
  apply (native_event_iff ((G.native H false).search (k+1)) correct).2
  refine ⟨by rw [hr],hH,hg,?_,fun i _ ↦ hmax i,fun i _ he ↦ hpriority i he⟩
  intro s hs hs1 _
  rw [hr] at hs
  exact False.elim (not_lt_of_ge hs hs1)

/-- One physical Draw block on the continuing native path. The actual
command and every next-entry coordinate are conclusions of the same
innovation event, for every entering state and every live value vector. -/
theorem draw_block (n : ℕ) (P : EnvelopeParameters n)
    (G : PhysicalGlobalData (n+4) 2 Unit Unit)
    (hdata : G.data=P.parameters.mind.drift) (hreads : G.reads=P.parameters.mind.reads)
    (hpause : G.pause=P.parameters.mind.pause)
    {a : ℝ} (ha : 0 ≤ a) (entry : Entry n P G a) (noise : Innovation n P G a)
    (hcode : ∀ t ∈ Icc (0 : ℝ) 1, ∃ fg : Finset (Fin (n+4)),
      1 ≤ fg.card ∧ fg.card ≤ 2 ∧ G.input (a+t)=sensoryCode n fg)
    (hinput : ∀ t ∈ Ioc (0 : ℝ) 1,
      G.input (a+t)=sensoryCode n ({1,2} : Finset (Fin (n+4))))
    (H : ℝ≥0) (hH : a+1 ≤ H) (k : ℕ) (previous : Fin (n+4))
    (hevent : ((G.native H false).search k).event=some (a,previous)) :
    Entry n P G (a+1) ∧
    ((G.native H false).search (k+1)).event=
      some (a+1,drawPort (actualBit G (a+1))) ∧
    (∀ i ∈ ({1,2} : Finset (Fin (n+4))), (1/5 : ℝ) ≤ G.x (a+1) i) ∧
    (∀ i ∉ ({1,2} : Finset (Fin (n+4))), ¬ (1/5 : ℝ) ≤ G.x (a+1) i) := by
  have hne : (1 : Fin (n+4)) ≠ 2 := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [Nat.mod_eq_of_lt (by omega : 1<n+4),
      Nat.mod_eq_of_lt (by omega : 2<n+4)] at hv
  have hcard : ({1,2} : Finset (Fin (n+4))).card=2 := by simp [hne]
  have hr := block_reentry n P G hdata ha hcode entry.lower entry.upper
    entry.traces entry.relations noise.activity noise.relations
  have hs := foreground_scores n P G hdata hreads ha entry noise hcode {1,2}
    (by omega) (by omega) hinput
  exact ⟨⟨fun i ↦ (hr.1 i).1,fun i ↦ (hr.1 i).2,hr.2.1,
    fun i j ↦ (hr.2.2 i j).le⟩,
    draw_command n P G hreads hpause H hH k previous hevent hs.1 hs.2.1,
    hs.2.2⟩

end
end MindFormal.A695LogicPaper.PrivatePaper
