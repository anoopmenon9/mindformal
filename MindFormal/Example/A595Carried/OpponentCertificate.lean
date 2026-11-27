import MindFormal.Example.A595Carried.OpponentReference
import MindFormal.Example.A595Carried.OmissionNoise

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory

structure OpponentConclusion (F : OpponentFamily) (X : ℝ → State 3) : Prop where
  acquired : ∀ t ∈ Icc (1 : ℝ) F.H,∀ i j : Fin 3,i ≠ 2 → j ≠ 2 →
    0 < mindRelation (X t) i j
  negative : mindRelation (X F.H) 1 2 < 0
  sender : 0 < mindActivity (X F.H) 2
  opposing : mindRelation (X F.H) 1 2*mindActivity (X F.H) 2 < 0

namespace OpponentFamily
variable (F : OpponentFamily)

def allowance : ℝ := min (-mindRelation ((reference F.parameters F.display).state F.H) 1 2/2)
  (min (mindActivity ((reference F.parameters F.display).state F.H) 2/2)
    (F.parameters.m*opponentAcquisition/4))

theorem allowance_pos : 0 < F.allowance := by
  apply lt_min
  · exact div_pos (neg_pos.mpr F.reference_negative) (by norm_num)
  · exact lt_min (div_pos F.reference_sender_active (by norm_num))
      (div_pos (mul_pos F.parameters.m_pos opponentAcquisition_pos) (by norm_num))

theorem reference_conclusion : OpponentConclusion F (reference F.parameters F.display).state := by
  refine ⟨fun t ht i j hi hj ↦ ?_,F.reference_negative,F.reference_sender_active,F.reference_opposition⟩
  exact (div_pos (mul_pos F.parameters.m_pos opponentAcquisition_pos) (by norm_num)).trans
    (F.acquired ht i j hi hj)

theorem transfer {X : ℝ → State 3}
    (hx : ∀ t ∈ Icc (0 : ℝ) F.H, ‖X t - (reference F.parameters F.display).state t‖ ≤ F.allowance) :
    OpponentConclusion F X := by
  have hw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) F.H) (i j : Fin 3) :
      |mindRelation (X t) i j-mindRelation ((reference F.parameters F.display).state t) i j| ≤ F.allowance := by
    simpa only [Real.norm_eq_abs,mindRelation,Pi.sub_apply] using
      (norm_le_pi_norm (X t-(reference F.parameters F.display).state t) (.inl (i,j) : Coord 3)).trans (hx t ht)
  have he : (F.H : ℝ) ∈ Icc (0 : ℝ) F.H := ⟨F.H_pos.le,le_rfl⟩
  have hwf := (abs_le.mp (hw F.H he 1 2)).2
  have ha : |mindActivity (X F.H) 2-mindActivity ((reference F.parameters F.display).state F.H) 2| ≤ F.allowance := by
    simpa only [Real.norm_eq_abs,mindActivity,Pi.sub_apply] using
      (norm_le_pi_norm (X F.H-(reference F.parameters F.display).state F.H) (.inr (.inl 2) : Coord 3)).trans (hx F.H he)
  have hn : mindRelation (X F.H) 1 2 < 0 := by
    have hh := min_le_left (-mindRelation ((reference F.parameters F.display).state F.H) 1 2/2)
      (min (mindActivity ((reference F.parameters F.display).state F.H) 2/2) (F.parameters.m*opponentAcquisition/4))
    change F.allowance ≤ _ at hh
    linarith [F.reference_negative]
  have hs : 0 < mindActivity (X F.H) 2 := by
    have hh : F.allowance ≤ mindActivity ((reference F.parameters F.display).state F.H) 2/2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith [(abs_le.mp ha).1,F.reference_sender_active]
  refine ⟨?_,hn,hs,mul_neg_of_neg_of_pos hn hs⟩
  intro t ht i j hi hj
  have hwt := (abs_le.mp (hw t ⟨by linarith [ht.1],ht.2⟩ i j)).1
  have hh : F.allowance ≤ F.parameters.m*opponentAcquisition/4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hm : 0 < F.parameters.m*opponentAcquisition := mul_pos F.parameters.m_pos opponentAcquisition_pos
  linarith [F.acquired ht i j hi hj]

theorem noise {Ω : Type*} [MeasurableSpace Ω] {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ε : ℝ,∃ hε : 0 < ε,
      ∀ (B : EquationGround Ω (Sources 3)) (hB : CompletedEquationGround B),
        ∃ good : Set Ω,MeasurableSet good ∧ 1-ζ ≤ B.μ.real good ∧
          ∀ z ∈ good,CertifiedPath F.parameters F.display B hB hε F.H F.allowance z ∧
            OpponentConclusion F ((experiment F.parameters F.display B hB hε F.H).supportHistory z).state := by
  obtain ⟨ε,hε,h⟩ := exists_corridor (Ω := Ω) F.parameters F.display F.H F.H_pos
    (fun _ ht ↦ F.enclosure ht) F.allowance_pos hζ
  refine ⟨ε,hε,fun B hB ↦ ?_⟩
  obtain ⟨good,hm,hp,hg⟩ := h B hB
  exact ⟨good,hm,hp,fun z hz ↦ ⟨hg z hz,F.transfer (hg z hz).state⟩⟩

end OpponentFamily
end
end MindFormal.A595Carried.Omission
