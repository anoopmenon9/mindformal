import MindFormal.Tools.A695LogicPaper.RandomExecution

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

/-- Markers describe blank input locations and their literal neighboring
syntax. They contain no sampled bit or selected strategy. -/
def Markers (f : ℤ → Cell) : Prop := ∀ z,(f z).candidate=true →
  f z={atom := .blank,candidate := true} ∧
    f (z-1)={atom := .stroke} ∧ f (z+1)={atom := .separator}

def writeBit (f : ℤ → Cell) (z : ℤ) (b : Bool) : ℤ → Cell :=
  Function.update f z {atom := .bit b}

theorem writeBit_at (f : ℤ → Cell) (z : ℤ) (b : Bool) :
    writeBit f z b z={atom := .bit b} := by simp [writeBit]

theorem writeBit_other (f : ℤ → Cell) (z : ℤ) (b : Bool) (w : ℤ) (h : w≠z) :
    writeBit f z b w=f w := Function.update_of_ne h _ _

theorem markers_write (f : ℤ → Cell) (z : ℤ) (b : Bool)
    (hm : Markers f) (hz : (f z).candidate=true) : Markers (writeBit f z b) := by
  intro w hw
  have hne : w≠z := by
    intro he
    subst w
    simp [writeBit] at hw
  rw [writeBit_other f z b w hne] at hw
  have h := hm w hw
  have hz0 := (hm z hz).1
  have hl : w-1≠z := by
    intro he
    rw [he,hz0] at h
    exact Atom.noConfusion (congrArg Cell.atom h.2.1)
  have hr : w+1≠z := by
    intro he
    rw [he,hz0] at h
    exact Atom.noConfusion (congrArg Cell.atom h.2.2)
  rw [writeBit_other f z b w hne,writeBit_other f z b (w-1) hl,
    writeBit_other f z b (w+1) hr]
  exact h

def scanConfig (f : ℤ → Cell) (z : ℤ) : Configuration State Cell := ⟨⟨f,z⟩,.scan⟩

theorem unmarked_not_draw (f : ℤ → Cell) (z : ℤ) (h : (f z).candidate=false) :
    (scanConfig f z).pack.view≠drawView := by
  intro he
  have hh := congrArg (fun v ↦ (v 1).1.candidate) he
  simp [scanConfig,Configuration.pack,Tape.view,drawView,h] at hh

/-- A marked register costs one actual Draw and five subsequent ordinary
commands. Both the written bit and its return to the scanning state are
proved on the same literal tape. -/
theorem execute_marked (u : ℕ → Bool) (offset : ℕ) (f : ℤ → Cell) (z : ℤ)
    (hm : Markers f) (hz : (f z).candidate=true) :
    execute u offset 6 (scanConfig f z).pack=
      (scanConfig (writeBit f z (u offset)) (z+1)).pack := by
  obtain ⟨hc,hl,hr⟩ := hm z hz
  have hd : (scanConfig f z).pack.view=drawView := canonical_draw _ rfl hl hc hr
  rw [show 6=1+5 by rfl,execute_append,execute_draw u offset _ rfl hd]
  have hh := execute_ordinary u (offset+1) (draw_and_resume (scanConfig f z) (u offset))
  rw [hh]
  change ((Configuration.mk (Tape.mk (writeBit f z (u offset)) z) State.scan).step
    State.scan {atom := .bit (u offset)} true).pack=_
  have he : ({atom := .bit (u offset)} : Cell)=writeBit f z (u offset) z :=
    (writeBit_at _ _ _).symm
  rw [he,step_readonly]
  rfl

def scanCost (f : ℤ → Cell) : ℤ → ℕ → ℕ
  | _,0 => 0
  | z,n+1 => (if (f z).candidate then 6 else 5)+scanCost f (z+1) n

def scanData (u : ℕ → Bool) : ℕ → ℕ → (ℤ → Cell) → ℤ → (ℤ → Cell)
  | _,0,f,_ => f
  | offset,n+1,f,z =>
    let marked := (f z).candidate
    let nextData := if marked then writeBit f z (u offset) else f
    scanData u (offset+(if marked then 6 else 5)) n nextData (z+1)

theorem scanCost_future (f g : ℤ → Cell) (z : ℤ) (n : ℕ)
    (h : ∀ w,z≤w → (f w).candidate=(g w).candidate) :
    scanCost f z n=scanCost g z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [scanCost,scanCost,h z le_rfl,ih (z+1) (fun w hw ↦ h w (by omega))]

theorem scanCost_write (f : ℤ → Cell) (z : ℤ) (b : Bool) (n : ℕ) :
    scanCost (writeBit f z b) (z+1) n=scanCost f (z+1) n := by
  apply scanCost_future
  intro w hw
  rw [writeBit_other _ _ _ w (by omega)]

theorem scanCost_bounds (f : ℤ → Cell) (z : ℤ) (n : ℕ) :
    5*n ≤ scanCost f z n ∧ scanCost f z n ≤ 6*n := by
  induction n generalizing z with
  | zero => simp [scanCost]
  | succ n ih =>
    have hh := ih (z+1)
    rw [scanCost]
    split_ifs <;> omega

/-- The complete forward scan consumes its own time-indexed Draw bits.
Every position costs five ordinary commands, with one extra command exactly
at each marker; the cost is independent of the resulting bit values. -/
theorem execute_forward (u : ℕ → Bool) (offset n : ℕ) (f : ℤ → Cell) (z : ℤ)
    (hm : Markers f)
    (hi : ∀ k : ℕ,k<n → (f (z+k)).atom≠.instruction) :
    execute u offset (scanCost f z n) (scanConfig f z).pack=
      (scanConfig (scanData u offset n f z) (z+n)).pack := by
  induction n generalizing offset f z with
  | zero => simp only [scanCost,execute,scanData,Nat.cast_zero,add_zero]
  | succ n ih =>
    have hi0 : (f z).atom≠.instruction := by
      simpa only [Nat.cast_zero,add_zero] using hi 0 (by omega)
    cases hz : (f z).candidate with
    | false =>
      have hn : ∀ k : ℕ,k<n → (f ((z+1)+k)).atom≠.instruction := by
        intro k hk
        have hh := hi (k+1) (by omega)
        simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using hh
      simp only [scanCost,hz,Bool.false_eq_true,ite_false,scanData]
      have hs : execute u offset 5 (scanConfig f z).pack=(scanConfig f (z+1)).pack :=
        execute_scan u offset f z hi0 (unmarked_not_draw f z hz)
      rw [execute_append,hs]
      have hh := ih (offset+5) f (z+1) hm hn
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using hh
    | true =>
      let g := writeBit f z (u offset)
      have hn : ∀ k : ℕ,k<n → (g ((z+1)+k)).atom≠.instruction := by
        intro k hk
        dsimp only [g]
        rw [writeBit_other f z (u offset) _ (by omega)]
        have hh := hi (k+1) (by omega)
        simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using hh
      simp only [scanCost,hz,ite_true,scanData]
      rw [execute_append,execute_marked u offset f z hm hz]
      rw [← scanCost_write f z (u offset) n]
      have hh := ih (offset+6) g (z+1) (markers_write f z (u offset) hm hz) hn
      simpa only [g,Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using hh

end MindFormal.A695LogicPaper.RandomInput
