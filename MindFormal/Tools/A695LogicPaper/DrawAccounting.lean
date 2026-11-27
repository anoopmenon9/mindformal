import MindFormal.Tools.A695LogicPaper.ScanAccounting
import MindFormal.Tools.A695LogicPaper.RandomCompute
import MindFormal.Tools.A695LogicPaper.RandomReturn

set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.A695LogicPaper.RandomInput
open A595Paper

/-- Count actual canonical Draw views along the interpreted command path. -/
def drawVisits (u : ℕ → Bool) : ℕ → ℕ → Tape Symbol → ℕ
  | _,0,_ => 0
  | offset,n+1,s => (decide (s.view=drawView)).toNat+
      drawVisits u (offset+1) n (next (u offset) s)

theorem drawVisits_append (u : ℕ → Bool) (offset n m : ℕ) (s : Tape Symbol) :
    drawVisits u offset (n+m) s=drawVisits u offset n s+
      drawVisits u (offset+n) m (execute u offset n s) := by
  induction n generalizing offset s with
  | zero => simp [drawVisits,execute]
  | succ n ih =>
    simp only [Nat.succ_add,drawVisits,execute]
    rw [ih]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem drawVisits_ordinary (u : ℕ → Bool) (offset : ℕ) {n : ℕ} {s t : Tape Symbol}
    (h : OrdinaryRun s n t) : drawVisits u offset n s=0 := by
  induction h generalizing offset with
  | nil => rfl
  | cons ho he tail ih =>
    simp only [drawVisits,ho,decide_false,Bool.toNat_false,zero_add,next,
      he]
    exact ih _

theorem drawVisits_marked (u : ℕ → Bool) (offset : ℕ) (f : ℤ → Cell) (z : ℤ)
    (hm : Markers f) (hz : (f z).candidate=true) :
    drawVisits u offset 6 (scanConfig f z).pack=1 := by
  obtain ⟨hc,hl,hr⟩ := hm z hz
  have hd : (scanConfig f z).pack.view=drawView := canonical_draw _ rfl hl hc hr
  rw [show 6=1+5 by rfl,drawVisits_append]
  have hfirst := execute_draw u offset (scanConfig f z) rfl hd
  rw [hfirst]
  have hrest := drawVisits_ordinary u (offset+1)
    (draw_and_resume (scanConfig f z) (u offset))
  rw [hrest]
  simp [drawVisits,hd]

theorem drawVisits_scan (u : ℕ → Bool) (offset : ℕ) (f : ℤ → Cell) (z : ℤ)
    (hi : (f z).atom≠.instruction) (hz : (f z).candidate=false) :
    drawVisits u offset 5 (scanConfig f z).pack=0 := by
  exact drawVisits_ordinary u offset (readonly_ordinary (scanConfig f z) .scan true
    (unmarked_not_draw f z hz) (by simp only [scanConfig,transition,ite_eq_right hi]))

theorem markerCount_future (f g : ℤ → Cell) (z : ℤ) (n : ℕ)
    (h : ∀ w,z≤w → (f w).candidate=(g w).candidate) :
    markerCount f z n=markerCount g z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [markerCount,markerCount,h z le_rfl,
      ih (z+1) (fun w hw ↦ h w (by omega))]

theorem markerCount_write (f : ℤ → Cell) (z : ℤ) (b : Bool) (n : ℕ) :
    markerCount (writeBit f z b) (z+1) n=markerCount f (z+1) n := by
  apply markerCount_future
  intro w hw
  rw [writeBit_other _ _ _ w (by omega)]

/-- Exactly one actual Draw is charged per marked input cell. -/
theorem drawVisits_forward (u : ℕ → Bool) (offset n : ℕ) (f : ℤ → Cell) (z : ℤ)
    (hm : Markers f)
    (hi : ∀ k : ℕ,k<n → (f (z+k)).atom≠.instruction) :
    drawVisits u offset (scanCost f z n) (scanConfig f z).pack=markerCount f z n := by
  induction n generalizing offset f z with
  | zero => rfl
  | succ n ih =>
    have hi0 : (f z).atom≠.instruction := by
      simpa only [Nat.cast_zero,add_zero] using hi 0 (by omega)
    have hn : ∀ k : ℕ,k<n → (f ((z+1)+k)).atom≠.instruction := by
      intro k hk
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm]
        using hi (k+1) (by omega)
    cases hz : (f z).candidate with
    | false =>
      simp only [scanCost,hz,Bool.false_eq_true,ite_false,markerCount,Bool.toNat_false]
      have hs : execute u offset 5 (scanConfig f z).pack=(scanConfig f (z+1)).pack :=
        execute_scan u offset f z hi0 (unmarked_not_draw f z hz)
      rw [drawVisits_append,drawVisits_scan u offset f z hi0 hz,hs,ih _ f (z+1) hm hn]
    | true =>
      let g := writeBit f z (u offset)
      have hn' : ∀ k : ℕ,k<n → (g ((z+1)+k)).atom≠.instruction := by
        intro k hk
        dsimp only [g]
        rw [writeBit_other f z (u offset) _ (by omega)]
        exact hn k hk
      simp only [scanCost,hz,ite_true,markerCount,Bool.toNat_true]
      rw [drawVisits_append,drawVisits_marked u offset f z hm hz,
        execute_marked u offset f z hm hz,← scanCost_write f z (u offset) n]
      rw [ih (offset+6) g (z+1) (markers_write f z (u offset) hm hz) hn']
      rw [markerCount_write]

end MindFormal.A695LogicPaper.RandomInput
