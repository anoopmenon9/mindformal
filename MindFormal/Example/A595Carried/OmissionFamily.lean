import MindFormal.Example.A595Carried.OmissionIntermediate
import MindFormal.Example.A595Carried.OmissionNoise
import MindFormal.Example.A595Carried.OmissionReadMargins

set_option linter.style.header false
set_option linter.style.longLine false

namespace MindFormal.A595Carried.Omission
noncomputable section
open Set MeasureTheory OmissionLeading
open scoped NNReal

/-- Only finite primitive calendar choices and proved scalar smallness
bounds are stored. No native path, event, margin or acquired state is data. -/
structure Family (N : ℕ) where
  atLeastTwo : 2 ≤ N
  c : ℝ
  R : ℝ
  c_pos : 0 < c
  choice : OmissionScale.SmallChoice N uniformAcquisition c R

theorem exists_family (N : ℕ) (hN : 2 ≤ N) : Nonempty (Family N) := by
  have hn : 0 < N := by omega
  obtain ⟨c,hc,hblocks⟩ := finite_block_margin N hn
  obtain ⟨R,S⟩ := OmissionScale.exists_small_choice N hn uniformAcquisition_pos hc hblocks
  exact ⟨⟨hN,c,R,hc,S⟩⟩

variable {N : ℕ} (F : Family N)

include F in
theorem Family.N_pos : 0 < N := by have := F.atLeastTwo; omega

def Family.calendar : Calendar := selectedCalendar N F.N_pos F.R F.choice

def Family.parameters (β : BindingInterval) : Parameters :=
  selectedParameters F.R β 1 F.choice.m_lt_one β.property (by norm_num)

def Family.horizon : ℝ≥0 := ⟨F.calendar.ceiling,by
  change 0 ≤ 1+4*F.R+11*(N : ℝ)
  positivity [F.choice.R_pos]⟩

theorem Family.horizon_pos : 0 < F.horizon := by
  change 0 < 1+4*F.R+11*(N : ℝ)
  positivity [F.choice.R_pos]

theorem Family.times : F.calendar.enter ∈ Icc (0 : ℝ) F.horizon ∧
    F.calendar.enter+F.calendar.duration ∈ Icc (0 : ℝ) F.horizon :=
  selected_calendar_times F.N_pos F.choice

theorem Family.small (β : BindingInterval) : 3*(4*(F.parameters β).m*F.horizon) ≤ 1 := by
  have hs : 3*OmissionScale.relation (11*N) F.R ≤ 1 := by linarith [F.choice.K_small]
  exact hs

theorem Family.reference_enclosure (β : BindingInterval) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) F.horizon) :
    ‖(reference (F.parameters β) F.calendar.display).state t‖ ≤ 1 := by
  have hw := reference_relation_cap (F.parameters β) F.calendar.display F.horizon
    F.horizon_pos (by norm_num only; exact F.small β) t ht
  have hK : 4*(F.parameters β).m*F.horizon < 1 := by
    change OmissionScale.relation (11*N) F.R < 1
    linarith [F.choice.K_small]
  exact reference_norm _ _ ht.1 (fun i j ↦ (hw i j).le.trans hK.le)

def Family.net (β : BindingInterval) : ℝ :=
  mindRelation ((reference (F.parameters β) F.calendar.display).state
    (F.calendar.enter+F.calendar.duration)) 1 0-
    mindRelation ((reference (F.parameters β) F.calendar.display).state F.calendar.enter) 1 0

theorem Family.net_continuous : Continuous F.net := by
  let low : BindingInterval := ⟨1/2,by norm_num⟩
  exact bindingNet_continuous (F.parameters low) F.calendar.display F.horizon
    F.horizon_pos (by norm_num only; exact F.small low) F.times.1 F.times.2

theorem Family.zero : ∃ b : BindingInterval,(b : ℝ) ∈ Ioo (1/2 : ℝ) (9/10) ∧ F.net b = 0 := by
  exact selected_intermediate F.N_pos F.choice F.c_pos

theorem Family.net_noise {Ω : Type*} [MeasurableSpace Ω] (β : BindingInterval)
    {δ ζ : ℝ} (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ ε : ℝ,∃ hε : 0 < ε,
      ∀ (B : EquationGround Ω (Sources 2)) (hB : CompletedEquationGround B),
        ∃ good : Set Ω,MeasurableSet good ∧ 1-ζ ≤ B.μ.real good ∧
          ∀ z ∈ good,CertifiedPath (F.parameters β) F.calendar.display B hB hε F.horizon δ z ∧
            |mindRelation (((experiment (F.parameters β) F.calendar.display B hB hε F.horizon).supportHistory z).state (F.calendar.enter+F.calendar.duration)) 1 0-
              mindRelation (((experiment (F.parameters β) F.calendar.display B hB hε F.horizon).supportHistory z).state F.calendar.enter) 1 0| ≤ |F.net β|+2*δ := by
  obtain ⟨ε,hε,hc⟩ := exists_corridor (Ω := Ω) (F.parameters β) F.calendar.display
    F.horizon F.horizon_pos (fun _ ht ↦ F.reference_enclosure β ht) hδ hζ
  refine ⟨ε,hε,fun B hB ↦ ?_⟩
  obtain ⟨good,hm,hp,hg⟩ := hc B hB
  refine ⟨good,hm,hp,fun z hz ↦ ⟨hg z hz,?_⟩⟩
  let G := (experiment (F.parameters β) F.calendar.display B hB hε F.horizon).supportHistory z
  let R := reference (F.parameters β) F.calendar.display
  have ha : |mindRelation (G.state F.calendar.enter) 1 0-
      mindRelation (R.state F.calendar.enter) 1 0| ≤ δ := by
    simpa only [Real.norm_eq_abs,mindRelation,Pi.sub_apply,G,R] using
      (norm_le_pi_norm _ (.inl (1,0) : Coord 2)).trans ((hg z hz).state _ F.times.1)
  have hb : |mindRelation (G.state (F.calendar.enter+F.calendar.duration)) 1 0-
      mindRelation (R.state (F.calendar.enter+F.calendar.duration)) 1 0| ≤ δ := by
    simpa only [Real.norm_eq_abs,mindRelation,Pi.sub_apply,G,R] using
      (norm_le_pi_norm _ (.inl (1,0) : Coord 2)).trans ((hg z hz).state _ F.times.2)
  apply abs_le.mpr
  have hab := abs_le.mp ha
  have hbb := abs_le.mp hb
  have hf := abs_le.mp (le_refl |F.net β|)
  dsimp only [G,R,Family.net] at *
  constructor <;> linarith

end
end MindFormal.A595Carried.Omission
