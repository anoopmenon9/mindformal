import MindFormal.Example.Overlap.BlockIntegral
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-! Sum the fixed finite prime/pulse program against its partial desired
matrix. The only path condition is the explicit closed first-exit box. -/
namespace MindFormal.OverlapSource
noncomputable section
open Set

def teachingMass (B : Bank) (ks : List (Fin 324)) : ℝ := (ks.map B.weight).sum

theorem teaching_mass_nonnegative (B : Bank) (ks : List (Fin 324)) : 0 ≤ teachingMass B ks := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  exact B.nonnegative k

theorem program_integral_error (X : PhysicalGlobalData 18 1 Unit Unit)
    (hd : X.data = (mind noise).drift) (B : Bank) (ks : List (Fin 324)) (l : Fin 324)
    {T s t : ℝ} (hξ : DriverBound X T) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hbox : ∀ u ∈ Icc s t, teachingBox (X.state u))
    (hin : ∀ u ∈ Ioc s t, X.input u = calendarInput (program B ks) (u-s)) :
    |writingIntegral X l s t-partialBank B ks (t-s) l| ≤
      teachingMass B ks*(d0+h0)/p+m*Q*(t-s) := by
  induction ks generalizing s t with
  | nil =>
    have hh := bounded_input_integral X hd l hst
      (fun u hu ↦ hbox u ⟨hu.1.le,hu.2⟩)
      (fun u hu i ↦ by rw [hin u hu]; exact program_empty_input_bound B _ i)
    simpa [partialBank,teachingMass] using hh
  | cons k ks ih =>
    have hmass : 0 ≤ teachingMass B ks*(d0+h0)/p :=
      div_nonneg (mul_nonneg (teaching_mass_nonnegative B ks) (add_nonneg d0_pos.le h0_pos.le))
        (by norm_num [p])
    have hcons : teachingMass B (k::ks)*(d0+h0)/p =
        B.weight k*(d0+h0)/p+teachingMass B ks*(d0+h0)/p := by
      simp only [teachingMass,List.map_cons,List.sum_cons]
      ring
    by_cases hτ : t-s ≤ L+h0
    · have hh := first_block_integral X hd B k l ks hξ hs
        ⟨hst,by linarith⟩ htT hbox hin
      have he : partialBank B (k::ks) (t-s) l = edgePartial B k (t-s) l := by
        simp only [partialBank,edgePartial]
        split_ifs <;> simp_all
      rw [he,hcons]
      linarith
    · have hcut : s+L+h0 ≤ t := by linarith
      have hsCut : 0 ≤ s+L+h0 := by linarith [L_pos,h0_pos]
      have hstCut : s ≤ s+L+h0 := by linarith [L_pos,h0_pos]
      have hhead := first_block_integral X hd B k l ks hξ hs
        ⟨hstCut,le_rfl⟩ (hcut.trans htT)
        (fun u hu ↦ hbox u ⟨hu.1,hu.2.trans hcut⟩)
        (fun u hu ↦ hin u ⟨hu.1,hu.2.trans hcut⟩)
      have hehead : edgePartial B k (s+L+h0-s) l = edgeWeight B k l := by
        have htime : s+L+h0-s-L = h0 := by ring
        have hn : ¬s+L+h0-s ≤ L := by linarith [h0_pos]
        simp only [edgePartial,ite_eq_right hn,htime,div_self h0_pos.ne',mul_one]
      rw [hehead] at hhead
      have htail := ih hsCut hcut htT
        (fun u hu ↦ hbox u ⟨hstCut.trans hu.1,hu.2⟩)
        (fun u hu ↦ by
          rw [hin u ⟨hstCut.trans_lt hu.1,hu.2⟩,
            program_tail B k ks (by linarith [hu.1])]
          congr 1
          ring)
      have hnotL : ¬t-s ≤ L := by linarith [h0_pos]
      have he : partialBank B (k::ks) (t-s) l =
          edgeWeight B k l+partialBank B ks (t-(s+L+h0)) l := by
        simp only [partialBank,ite_eq_right hnotL,ite_eq_right hτ]
        congr 1
        congr 1
        ring
      rw [he,writing_integral_add X l hs hstCut hcut,hcons]
      have hr : writingIntegral X l s (s+L+h0)+writingIntegral X l (s+L+h0) t-
          (edgeWeight B k l+partialBank B ks (t-(s+L+h0)) l) =
          (writingIntegral X l s (s+L+h0)-edgeWeight B k l)+
          (writingIntegral X l (s+L+h0) t-partialBank B ks (t-(s+L+h0)) l) := by ring
      rw [hr]
      apply (abs_add_le _ _).trans
      exact (add_le_add hhead htail).trans (by ring_nf; rfl)

end
end MindFormal.OverlapSource
