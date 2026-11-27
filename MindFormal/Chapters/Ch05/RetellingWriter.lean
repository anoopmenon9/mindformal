import MindFormal.Run.NativeWriterKernel
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace MindFormal.Retelling
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
variable {N n : ℕ} {T Λ : Type*} [Fintype T] [Fintype Λ]

def detail (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) (t : ℝ) : ℝ :=
  G.W t d c - G.W t b c

def detailNoise (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) (t : ℝ) : ℝ :=
  G.driver t.toNNReal (.inl (d,c)) - G.driver t.toNNReal (.inl (b,c))

def detailMu (G : PhysicalGlobalData N n T Λ) (d c : Fin N) (t : ℝ) : ℝ :=
  (1-G.data.β)*G.p t c*G.x t c + G.data.β*G.x t d

def detailPhi (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) (t : ℝ) : ℝ :=
  (1-G.data.β)*G.p t c *
    (G.data.drive (G.input t d) (G.pulse t d) (mindValue (G.state t) d) -
      G.data.drive (G.input t b) (G.pulse t b) (mindValue (G.state t) b) -
        ∑ j ∈ Finset.univ.erase c, (G.W t d j-G.W t b j)*G.x t j) +
    G.data.β*(G.x t d-G.x t b)*(G.p t c-G.W t b c)

def detailLoss (G : PhysicalGlobalData N n T Λ) (d c : Fin N) (t : ℝ) : ℝ :=
  G.gain t*detailMu G d c t

def detailForcing (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) (t : ℝ) : ℝ :=
  G.gain t*detailPhi G d b c t

/-- F2.1: subtract both complete native II writers. All incoming columns,
actual focus/value/returned-input drive and the changing common gain remain. -/
theorem detail_drift (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) (t : ℝ) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (d,c)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (b,c)) =
    G.gain t*((1-G.data.β)*G.p t c*(actualError G d t-actualError G b t) +
      G.data.β*(G.p t c*(G.x t d-G.x t b)-G.x t d*G.W t d c+G.x t b*G.W t b c)) := by
  simp only [assembledDrift, Sum.elim_inl, actualError, PhysicalGlobalData.gain,
    PhysicalGlobalData.p, PhysicalGlobalData.r, PhysicalGlobalData.x,
    PhysicalGlobalData.W]
  ring

/-- F2.2: isolate one contrast while keeping every other incoming column.
The receiver asymmetry is algebraic, with no suppression of the second writer. -/
theorem detail_drift_loss (G : PhysicalGlobalData N n T Λ) (d b c : Fin N) (t : ℝ) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (d,c)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (b,c)) =
        detailForcing G d b c t-detailLoss G d c t*detail G d b c t := by
  classical
  have hd := Finset.sum_erase_add Finset.univ (fun j ↦ G.W t d j*G.x t j)
    (Finset.mem_univ c)
  have hb := Finset.sum_erase_add Finset.univ (fun j ↦ G.W t b j*G.x t j)
    (Finset.mem_univ c)
  rw [detail_drift]
  unfold detailForcing detailLoss detailPhi detailMu detail actualError
  change G.gain t*((1-G.data.β)*G.p t c*
      ((G.data.drive (G.input t d) (G.pulse t d) (mindValue (G.state t) d)-
        ∑ j, G.W t d j*G.x t j)-
       (G.data.drive (G.input t b) (G.pulse t b) (mindValue (G.state t) b)-
        ∑ j, G.W t b j*G.x t j)) + _) = _
  rw [← hd,← hb]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

def source (G : PhysicalGlobalData N n T Λ) (i j l : Fin N) (t : ℝ) : ℝ :=
  G.W t i j-G.W t i l

def sourceNoise (G : PhysicalGlobalData N n T Λ) (i j l : Fin N) (t : ℝ) : ℝ :=
  G.driver t.toNNReal (.inl (i,j))-G.driver t.toNNReal (.inl (i,l))

def sourceForcing (G : PhysicalGlobalData N n T Λ) (i j l : Fin N) (t : ℝ) : ℝ :=
  G.gain t*(G.p t j-G.p t l)*((1-G.data.β)*actualError G i t+G.data.β*G.x t i)

/-- F2.5: the sender contrast has the receiver's clock β M xᵢ. Equal
source presences cancel forcing only, leaving both writers and own innovations. -/
theorem source_drift (G : PhysicalGlobalData N n T Λ) (i j l : Fin N) (t : ℝ) :
    assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,j)) -
      assembledDrift G.data (G.input t) (G.pulse t) (G.state t) (.inl (i,l)) =
    sourceForcing G i j l t-ProjectedHistory.loss G i t*source G i j l t := by
  simp only [sourceForcing, ProjectedHistory.loss, source, assembledDrift,
    Sum.elim_inl, actualError, PhysicalGlobalData.gain, PhysicalGlobalData.p,
    PhysicalGlobalData.r, PhysicalGlobalData.x, PhysicalGlobalData.W]
  ring

theorem source_equal_presence (G : PhysicalGlobalData N n T Λ) (i j l : Fin N)
    (t : ℝ) (hp : G.p t j = G.p t l) : sourceForcing G i j l t = 0 := by
  simp [sourceForcing,hp]

/-- Fixed-state gain change is the original signed bracket times the
gain difference. This identity asserts no ordering of complete histories. -/
theorem gain_change (hi lo β p x e w : ℝ) :
    hi*writerFactor β p x e w-lo*writerFactor β p x e w =
      (hi-lo)*writerFactor β p x e w := by ring

end
end MindFormal.Retelling
