import MindFormal.Example.Coholding.CH1.RowBalance
set_option linter.style.header false
set_option linter.style.whitespace false

namespace MindFormal.CoholdingCH1
noncomputable section
open Set Filter
open scoped BigOperators Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable {C : Type*} [Fintype C] {T Λ : Type*} {n : ℕ} [Fintype Λ]

def linkForcing (d : MindDriftData C n T Λ) (u q : C → ℝ)
    (s : MindState C n T Λ) (i j : C) : ℝ :=
  d.presence (mindTrace s j)*((1-d.β)*
    (d.drive (u i) (q i) (mindValue s i)-
      ∑ k ∈ Finset.univ.erase j, mindRelation s i k*mindActivity s k)+
    d.β*mindActivity s i)

def linkLoss (d : MindDriftData C n T Λ) (s : MindState C n T Λ) (i j : C) : ℝ :=
  (1-d.β)*d.presence (mindTrace s j)*mindActivity s j+d.β*mindActivity s i

def fullGain (d : MindDriftData C n T Λ) (u : C → ℝ) (s : MindState C n T Λ) : ℝ :=
  d.gain (fun a b ↦ |assembledResidual d u s a b|)

theorem moving_cutoff {w χ : ℝ → ℝ} {t gain forcing loss χdot : ℝ}
    (hw : HasDerivAt w (gain*(forcing-loss*w t)) t)
    (hc : HasDerivAt χ χdot t) :
    HasDerivAt (fun s ↦ w s-χ s)
      (-gain*loss*(w t-χ t)+gain*(forcing-loss*χ t)-χdot) t := by
  convert hw.sub hc using 1; ring

theorem moving_cutoff_contact {w χ : ℝ → ℝ} {t gain forcing loss χdot : ℝ}
    (hw : HasDerivAt w (gain*(forcing-loss*w t)) t)
    (hc : HasDerivAt χ χdot t) (he : w t = χ t) :
    HasDerivAt (fun s ↦ w s-χ s) (gain*(forcing-loss*χ t)-χdot) t := by
  have hh := moving_cutoff hw hc
  simpa only [he,sub_self,mul_zero,zero_add] using hh

/-- A positive derivative at equality gives a local upward crossing.
No smoothness, monotonicity or deterministic clock away from this point
is inferred. The cutoff itself may be the complete moving CH1.1 cutoff. -/
theorem local_upward_crossing {w χ : ℝ → ℝ} {t velocity : ℝ}
    (hd : HasDerivAt (fun s ↦ w s-χ s) velocity t)
    (he : w t = χ t) (hv : 0 < velocity) :
    ∀ᶠ s in 𝓝[≠] t, (s < t → w s < χ s) ∧ (t < s → χ s < w s) := by
  have hp : ∀ᶠ s in 𝓝[≠] t, 0 < slope (fun s ↦ w s-χ s) t s :=
    hd.tendsto_slope.eventually (lt_mem_nhds hv)
  filter_upwards [hp] with s hs
  constructor
  · intro hst
    have hh : w s-χ s < w t-χ t :=
      (slope_pos_iff_of_le (f := fun r : ℝ ↦ w r-χ r) hst.le).mp (by rwa [slope_comm])
    rw [he,sub_self] at hh
    linarith
  · intro hts
    have hh := (slope_pos_iff_of_le (f := fun r : ℝ ↦ w r-χ r) hts.le).mp hs
    rw [he,sub_self] at hh
    linarith

theorem cutoff_jump {before after costBefore costAfter : ℝ} (h : after = before) :
    (after-costAfter)-(before-costBefore) = -(costAfter-costBefore) := by
  rw [h]; ring

/-- The full reference's derivative premise is its original II equation;
no contact, native event, successful corridor or crossing is supplied. -/
theorem full_reference_cutoff (d : MindDriftData C n T Λ)
    (u q : ℝ → C → ℝ) (s : ℝ → MindState C n T Λ) (χ : ℝ → ℝ)
    (i j : C) (t χdot : ℝ)
    (hw : HasDerivAt (fun t ↦ mindRelation (s t) i j)
      (assembledDrift d (u t) (q t) (s t) (.inl (i,j))) t)
    (hc : HasDerivAt χ χdot t) :
    HasDerivAt (fun t ↦ mindRelation (s t) i j-χ t)
      (-fullGain d (u t) (s t)*linkLoss d (s t) i j*
        (mindRelation (s t) i j-χ t)+
       fullGain d (u t) (s t)*(linkForcing d (u t) (q t) (s t) i j-
         linkLoss d (s t) i j*χ t)-χdot) t := by
  have hh : assembledDrift d (u t) (q t) (s t) (.inl (i,j)) =
      fullGain d (u t) (s t)*(linkForcing d (u t) (q t) (s t) i j-
        linkLoss d (s t) i j*mindRelation (s t) i j) :=
    relation_forcing_loss d (u t) (q t) (s t) i j
  rw [hh] at hw
  exact moving_cutoff hw hc

/-- The three scopes of CH1.3: the original full-II differential identity,
its contact velocity and local upward crossing, and the switch jump law. -/
def MovingCutoffLaw : Prop :=
  (∀ (C : Type) [Fintype C] (T Λ : Type) (n : ℕ) [Fintype Λ]
    (d : MindDriftData C n T Λ) (u q : ℝ → C → ℝ)
    (s : ℝ → MindState C n T Λ) (χ : ℝ → ℝ) (i j : C) (t χdot : ℝ),
    HasDerivAt (fun t ↦ mindRelation (s t) i j)
      (assembledDrift d (u t) (q t) (s t) (.inl (i,j))) t →
    HasDerivAt χ χdot t →
    HasDerivAt (fun t ↦ mindRelation (s t) i j-χ t)
      (-fullGain d (u t) (s t)*linkLoss d (s t) i j*
        (mindRelation (s t) i j-χ t)+
       fullGain d (u t) (s t)*(linkForcing d (u t) (q t) (s t) i j-
         linkLoss d (s t) i j*χ t)-χdot) t) ∧
  (∀ (w χ : ℝ → ℝ) (t gain forcing loss χdot : ℝ),
    HasDerivAt w (gain*(forcing-loss*w t)) t → HasDerivAt χ χdot t →
    w t = χ t →
      HasDerivAt (fun s ↦ w s-χ s) (gain*(forcing-loss*χ t)-χdot) t ∧
      (0 < gain*(forcing-loss*χ t)-χdot →
        ∀ᶠ s in 𝓝[≠] t, (s < t → w s < χ s) ∧ (t < s → χ s < w s))) ∧
  (∀ (before after costBefore costAfter : ℝ), after = before →
    (after-costAfter)-(before-costBefore) = -(costAfter-costBefore))

theorem movingCutoffLaw : MovingCutoffLaw := by
  refine ⟨?_,?_,?_⟩
  · intro C _ T Λ n _ d u q s χ i j t χdot hw hc
    exact full_reference_cutoff d u q s χ i j t χdot hw hc
  · intro w χ t gain forcing loss χdot hw hc he
    have hd := moving_cutoff_contact hw hc he
    exact ⟨hd,fun hv ↦ local_upward_crossing hd he hv⟩
  · intro before after costBefore costAfter h
    exact cutoff_jump h

end
end MindFormal.CoholdingCH1
