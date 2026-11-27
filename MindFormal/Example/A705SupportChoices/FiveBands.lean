import MindFormal.Tools.A705SupportChoices.FiveExp

set_option linter.style.header false
set_option linter.style.longLine false

/-! 19.16.9: one phase of a five-mind run, checked by rational interval arithmetic. A phase
carries rational bands on each content's convolution of its own actual target, its trace,
and its compared value less that value's own innovation. With every innovation within `pw`,
every link within `Wmax`, every activity at most one and the received input constant, the
phase's boxes contain the run and its computed bands contain the carried quantities at its
end. A value is carried either by its integral (an Euler band, with the trace-derivative
part of III integrated exactly as `η v d(C²/2)`) or, on a long plateau, by the barrier of its
linear relaxation. The kernel decides every phase; soundness is proved once. -/

namespace MindFormal.A705SupportChoices.FiveBands

/-- Three rationals as a function of the content. -/
def v3 (a b c : ℚ) (i : Fin 3) : ℚ := if i.val = 0 then a else if i.val = 1 then b else c

/-- The mind's constants: activity rate, trace rate, pool floor, threshold, value horizon,
learning rate and delivery of the compared kind. -/
def nuQ : ℚ := 10
def laQ : ℚ := 20
def sgQ : ℚ := 1
def gQ : ℚ := 1 / 10
def etaQ : ℚ := 221 / 5000
def kaQ : ℚ := 4000
/-- The innovation allowance, the link allowance and the drive perturbations. -/
def pw : ℚ := 1 / 10 ^ 8
def Wmax : ℚ := 3 / (2 * 10 ^ 8)
def epV : ℚ := 1 / 10 ^ 9
def epP : ℚ := 1 / 10 ^ 9

/-- Carried bands at a phase boundary: target convolution, trace and compared value less
its innovation, for each content. -/
structure Bands where
  ml : Fin 3 → ℚ
  mh : Fin 3 → ℚ
  rl : Fin 3 → ℚ
  rh : Fin 3 → ℚ
  wl : Fin 3 → ℚ
  wh : Fin 3 → ℚ

/-- One phase: its interval, its constant received input, the content carried by the
relaxation barrier (`3`: none) and the value boxes. -/
structure Phase where
  a : ℚ
  b : ℚ
  u : Fin 3 → ℚ
  relax : ℕ
  Vl : Fin 3 → ℚ
  Vh : Fin 3 → ℚ

namespace Phase
variable (S : Bands) (P : Phase)

def D : ℚ := P.b - P.a
def Enl : ℚ := eLo (nuQ * P.D)
def Enh : ℚ := eHi (nuQ * P.D)
def Ell : ℚ := eLo (laQ * P.D)
def Elh : ℚ := eHi (laQ * P.D)
def Pw : ℚ := 3 * Wmax
def el (i : Fin 3) : ℚ := P.u i
def eh (i : Fin 3) : ℚ := P.u i * (1 + 2 * epV) + epP
def pl (i : Fin 3) : ℚ := max (P.el i - Pw) 0
def ph (i : Fin 3) : ℚ := max (P.eh i + Pw) 0
def Tl (i : Fin 3) : ℚ :=
  max (P.pl i / (sgQ + P.pl i + (P.ph 0 + P.ph 1 + P.ph 2 - P.ph i)) - gQ) 0
def Th (i : Fin 3) : ℚ :=
  max (P.ph i / (sgQ + P.ph i + (P.pl 0 + P.pl 1 + P.pl 2 - P.pl i)) - gQ) 0
/-- End bands of the target convolution. -/
def nml (i : Fin 3) : ℚ := min (mix P.Enl (S.ml i) (P.Tl i)) (mix P.Enh (S.ml i) (P.Tl i))
def nmh (i : Fin 3) : ℚ := max (mix P.Enl (S.mh i) (P.Th i)) (mix P.Enh (S.mh i) (P.Th i))
/-- The activity box through the phase. -/
def XL (i : Fin 3) : ℚ := min (S.ml i) (mix P.Enl (S.ml i) (P.Tl i)) - 2 * pw
def XH (i : Fin 3) : ℚ := max (S.mh i) (mix P.Enl (S.mh i) (P.Th i)) + 2 * pw
def X0 (i : Fin 3) : ℚ := max (P.XL S i) 0
/-- The trace box through the phase. -/
def RL (i : Fin 3) : ℚ := min (S.rl i) (P.X0 S i)
def RH (i : Fin 3) : ℚ := max (S.rh i) (P.XH S i)
/-- End bands of the trace, from the second-order barrier (`λ/(λ-ν) = 2`). -/
def nrh (i : Fin 3) : ℚ :=
  (P.Th i + 2 * pw) + max ((S.rh i - (P.Th i + 2 * pw) - 2 * (S.mh i - P.Th i)) * P.Ell)
    ((S.rh i - (P.Th i + 2 * pw) - 2 * (S.mh i - P.Th i)) * P.Elh) +
    max ((2 * (S.mh i - P.Th i)) * P.Enl) ((2 * (S.mh i - P.Th i)) * P.Enh)
def nrl (i : Fin 3) : ℚ := max 0
  ((P.Tl i - 2 * pw) + min ((S.rl i - (P.Tl i - 2 * pw) - 2 * (S.ml i - P.Tl i)) * P.Ell)
    ((S.rl i - (P.Tl i - 2 * pw) - 2 * (S.ml i - P.Tl i)) * P.Elh) +
    min ((2 * (S.ml i - P.Tl i)) * P.Enl) ((2 * (S.ml i - P.Tl i)) * P.Enh))
/-- The presence-rate box `λ(x - r)`. -/
def CDL (i : Fin 3) : ℚ := laQ * (P.X0 S i - P.RH S i)
def CDH (i : Fin 3) : ℚ := laQ * (P.XH S i - P.RL S i)
def CDM (i : Fin 3) : ℚ := max |P.CDL S i| |P.CDH S i|
/-- The full value box (state coordinate). -/
def VL (i : Fin 3) : ℚ := P.Vl i - pw
def VH (i : Fin 3) : ℚ := P.Vh i + pw
def ka : ℚ := kaQ * P.u 2
/-- Each other content's contribution `(Ċ_j - C_j/τ) v_j` to the surprise. -/
def termLo (j : Fin 3) : ℚ := pmin (P.CDL S j - P.RH S j) (P.CDH S j - P.RL S j) (P.VL j) (P.VH j)
def termHi (j : Fin 3) : ℚ := pmax (P.CDL S j - P.RH S j) (P.CDH S j - P.RL S j) (P.VL j) (P.VH j)
def crossLo (i : Fin 3) : ℚ :=
  (if i.val = 0 then 0 else P.termLo S 0) + (if i.val = 1 then 0 else P.termLo S 1) +
    (if i.val = 2 then 0 else P.termLo S 2)
def crossHi (i : Fin 3) : ℚ :=
  (if i.val = 0 then 0 else P.termHi S 0) + (if i.val = 1 then 0 else P.termHi S 1) +
    (if i.val = 2 then 0 else P.termHi S 2)
/-- The self-damping `-C_i v_i/τ`. -/
def sdLo (i : Fin 3) : ℚ := pmin (-P.RH S i) (-P.RL S i) (P.VL i) (P.VH i)
def sdHi (i : Fin 3) : ℚ := pmax (-P.RH S i) (-P.RL S i) (P.VL i) (P.VH i)
/-- The Euler band of `η C (κ + cross - C v/τ)`. -/
def FL (i : Fin 3) : ℚ :=
  pmin (etaQ * P.RL S i) (etaQ * P.RH S i) (P.ka + P.crossLo S i + P.sdLo S i) (P.ka + P.crossHi S i + P.sdHi S i)
def FH (i : Fin 3) : ℚ :=
  pmax (etaQ * P.RL S i) (etaQ * P.RH S i) (P.ka + P.crossLo S i + P.sdLo S i) (P.ka + P.crossHi S i + P.sdHi S i)
/-- The exact trace-derivative part: center, half-width and error rate. -/
def vc (i : Fin 3) : ℚ := (P.Vl i + P.Vh i) / 2
def hw (i : Fin 3) : ℚ := (P.Vh i - P.Vl i) / 2 + pw
def err (i : Fin 3) : ℚ := etaQ * P.hw i * P.RH S i * P.CDM S i
def q2lo (i : Fin 3) : ℚ := (P.RL S i ^ 2 - S.rh i ^ 2) / 2
def q2hi (i : Fin 3) : ℚ := (P.RH S i ^ 2 - S.rl i ^ 2) / 2
def e2lo (i : Fin 3) : ℚ := (P.nrl S i ^ 2 - S.rh i ^ 2) / 2
def e2hi (i : Fin 3) : ℚ := (P.nrh S i ^ 2 - S.rl i ^ 2) / 2
/-- Euler box and end. -/
def boxLoE (i : Fin 3) : ℚ := S.wl i + min 0 ((P.FL S i - P.err S i) * P.D) +
  etaQ * min (P.vc i * P.q2lo S i) (P.vc i * P.q2hi S i)
def boxHiE (i : Fin 3) : ℚ := S.wh i + max 0 ((P.FH S i + P.err S i) * P.D) +
  etaQ * max (P.vc i * P.q2lo S i) (P.vc i * P.q2hi S i)
def endLoE (i : Fin 3) : ℚ := S.wl i + (P.FL S i - P.err S i) * P.D +
  etaQ * min (P.vc i * P.e2lo S i) (P.vc i * P.e2hi S i)
def endHiE (i : Fin 3) : ℚ := S.wh i + (P.FH S i + P.err S i) * P.D +
  etaQ * max (P.vc i * P.e2lo S i) (P.vc i * P.e2hi S i)
/-- The relaxation barrier: rate and forcing bands. -/
def al (i : Fin 3) : ℚ := etaQ * P.RL S i * (P.RL S i - P.CDH S i)
def ah (i : Fin 3) : ℚ := etaQ * P.RH S i * (P.RH S i - P.CDL S i)
def gl (i : Fin 3) : ℚ :=
  pmin (etaQ * P.RL S i) (etaQ * P.RH S i) (P.ka + P.crossLo S i) (P.ka + P.crossHi S i) - P.ah S i * pw
def gh (i : Fin 3) : ℚ :=
  pmax (etaQ * P.RL S i) (etaQ * P.RH S i) (P.ka + P.crossLo S i) (P.ka + P.crossHi S i) + P.ah S i * pw
def Uinf (i : Fin 3) : ℚ := if 0 ≤ P.gh S i then P.gh S i / P.al S i else P.gh S i / P.ah S i
def Linf (i : Fin 3) : ℚ := if 0 ≤ P.gl S i then P.gl S i / P.ah S i else P.gl S i / P.al S i
def endHiX (i : Fin 3) : ℚ := P.Uinf S i + (S.wh i - P.Uinf S i) *
  (if P.Uinf S i ≤ S.wh i then eHi (P.al S i * P.D) else eLo (P.ah S i * P.D))
def endLoX (i : Fin 3) : ℚ := P.Linf S i + (S.wl i - P.Linf S i) *
  (if P.Linf S i ≤ S.wl i then eLo (P.ah S i * P.D) else eHi (P.al S i * P.D))
def boxLoX (i : Fin 3) : ℚ := min (S.wl i) (P.Linf S i)
def boxHiX (i : Fin 3) : ℚ := max (S.wh i) (P.Uinf S i)

/-- The value checks of content `i`: strict boxes, and for the relaxing content a positive
rate band. -/
def ValueOK (i : Fin 3) : Prop :=
  if P.relax = i.val then
    0 < P.RL S i - P.CDH S i ∧ 0 < P.al S i ∧ P.al S i ≤ P.ah S i ∧
      P.Vl i < P.boxLoX S i ∧ P.boxHiX S i < P.Vh i
  else P.Vl i < P.boxLoE S i ∧ P.boxHiE S i < P.Vh i

def nwl (i : Fin 3) : ℚ := if P.relax = i.val then P.endLoX S i else P.endLoE S i
def nwh (i : Fin 3) : ℚ := if P.relax = i.val then P.endHiX S i else P.endHiE S i

/-- The phase's check from entering bands `S` to leaving bands `S'`. -/
def Check (S' : Bands) : Prop :=
  0 ≤ P.a ∧ P.a ≤ P.b ∧ (∀ i, 0 ≤ P.u i) ∧ (∀ i, 0 ≤ S.rl i) ∧ (∀ i, P.ValueOK S i) ∧
  ∀ i, S'.ml i ≤ P.nml S i ∧ P.nmh S i ≤ S'.mh i ∧ S'.rl i ≤ P.nrl S i ∧ P.nrh S i ≤ S'.rh i ∧
    S'.wl i ≤ P.nwl S i ∧ P.nwh S i ≤ S'.wh i

instance (i : Fin 3) : Decidable (P.ValueOK S i) := by unfold ValueOK; infer_instance
instance (S' : Bands) : Decidable (P.Check S S') := by unfold Check; infer_instance

end Phase

end MindFormal.A705SupportChoices.FiveBands
