import MindFormal.Run.RationalEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-!
02.20: 03.14's (D8) chain: a head (content 0) driven toward the held limit 1/5 and a follower (content 1) fed only through the head's link 15/2 toward the held limit 2/5; the head starts at 1/1000, the follower at rest; action read O = x with bar 3/1000.
Written by `tools/mind_builder.py` from `RouteChainCertificate.json`; regenerate it rather than edit it. The data
with a schedule of 5 pieces, a certificate (input tolerance 0, largest radius 1647/100000000),
and the three facts the kernel decides: the data are admissible, they are well posed, and the certificate
checks.
-/

namespace MindFormal
open RationalMind

/-- 02.20: piece 0 of the schedule. -/
def routeChainSchedulePiece0 : SchedulePiece 2 where
  dur := 1/512
  input := ![[5/6], [0]]
  focus := fun _ ↦ 0

/-- 02.20: piece 1 of the schedule. -/
def routeChainSchedulePiece1 : SchedulePiece 2 where
  dur := 1/512
  input := ![[5/6], [0]]
  focus := fun _ ↦ 0

/-- 02.20: piece 2 of the schedule. -/
def routeChainSchedulePiece2 : SchedulePiece 2 where
  dur := 1/256
  input := ![[5/6], [0]]
  focus := fun _ ↦ 0

/-- 02.20: piece 3 of the schedule. -/
def routeChainSchedulePiece3 : SchedulePiece 2 where
  dur := 1/128
  input := ![[5/6], [0]]
  focus := fun _ ↦ 0

/-- 02.20: piece 4 of the schedule. -/
def routeChainSchedulePiece4 : SchedulePiece 2 where
  dur := 1/128
  input := ![[5/6], [0]]
  focus := fun _ ↦ 0

/-- 02.12, 02.20: 03.14's (D8) chain: a head (content 0) driven toward the held limit 1/5 and a follower (content 1) fed only through the head's link 15/2 toward the held limit 2/5; the head starts at 1/1000, the follower at rest; action read O = x with bar 3/1000. -/
def routeChainRational : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) where
  horizons := [0]
  rates := [0]
  ν := 1
  σ := 1
  g := 1/20
  β := 1/2
  η := fun _ ↦ 1/10
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1
  driveInput := 1
  driveFocus := 1/1000
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 0
  response := fun _ _ ↦ 1
  gainFloor := 1/1000
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := ∅
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 1/20
  attentionBar := 1
  actionBar := 3/1000
  pause := fun _ ↦ 1
  loading := fun v ↦ match v with
    | .inl (i, j) => ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]]] i j
    | .inr (.inl i) => ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]] i
    | .inr (.inr (.inl (i, b, t))) => ![![![![0, 0, 0, 0, 0, 0, 1, 0]]], ![![![0, 0, 0, 0, 0, 0, 0, 1]]]] i b t
    | .inr (.inr (.inr _)) => (fun _ ↦ 0)
  start := fun v ↦ match v with
    | .inl (i, j) => ![![0, 0], ![15/2, 0]] i j
    | .inr (.inl i) => ![1/1000, 0] i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (i, l))) => ![![1/1000], ![0]] i l
  schedule := [routeChainSchedulePiece0, routeChainSchedulePiece1, routeChainSchedulePiece2, routeChainSchedulePiece3, routeChainSchedulePiece4]

/-- 02.20: piece 0 of the certificate (path degree 3). -/
def routeChainCertPiece0 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[0, 7/16777216, 27/268435456, 3727/134217728], [0]], ![[15/2, (-1/268435456), (-813/1073741824), 1/524288], [0]]] i j
    | .inr (.inl i) => ![[1/1000, 431315137/1073741824, (-306701453/536870912), 503555271/536870912], [0]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[1/1000, 0, 215656115/1073741824, (-275100453/1073741824)]], ![[0]]] i l
  r := 1/1000
  ε := 211/1000000
  K := 57/10
  ρ := 829/2000000000
  δ := 0
  M := 16

/-- 02.20: piece 1 of the certificate (path degree 3). -/
def routeChainCertPiece1 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[1/1073741824, 449/1073741824, 283/1073741824, 29677/1073741824], [0]], ![[15/2, (-7/1073741824), (-803/1073741824), (-1/524288)], [0]]] i j
    | .inr (.inl i) => ![[956911/536870912, 428930551/1073741824, (-303751021/536870912), 495243549/536870912], [0]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[537281/536870912, 209815/268435456, 107022107/536870912, (-272614869/1073741824)]], ![[0]]] i l
  r := 1/1000
  ε := 2099/10000000
  K := 5717/1000
  ρ := 13/15625000
  δ := 83/200000000
  M := 16

/-- 02.20: piece 2 of the certificate (path degree 3). -/
def routeChainCertPiece2 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[1/536870912, 225/536870912, 457/1073741824, 29469/1073741824], [0]], ![[15/2, (-5/536870912), (-811/1073741824), (-1/1048576)], [0]]] i j
    | .inr (.inl i) => ![[2749267/1073741824, 213284403/536870912, (-601670937/1073741824), 966316993/1073741824], [0]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[134627/134217728, 836127/536870912, 212442671/1073741824, (-268957073/1073741824)]], ![[0]]] i l
  r := 1/1000
  ε := 2107/5000000
  K := 5751/1000
  ρ := 2517/1000000000
  δ := 2081/2500000000
  M := 16

/-- 02.20: piece 3 of the certificate (path degree 3). -/
def routeChainCertPiece3 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[1/268435456, 455/1073741824, 803/1073741824, 29053/1073741824], [0]], ![[15/2, (-17/1073741824), (-821/1073741824), (-3093/1073741824)], [0]]] i j
    | .inr (.inl i) => ![[1101607/268435456, 421912293/1073741824, (-590244913/1073741824), 920543521/1073741824], [0]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[543387/536870912, 3319681/1073741824, 3269919/16777216, (-261882175/1073741824)]], ![[0]]] i l
  r := 1/1000
  ε := 849/1000000
  K := 5819/1000
  ρ := 4711/500000000
  δ := 1259/500000000
  M := 16

/-- 02.20: piece 4 of the certificate (path degree 3). -/
def routeChainCertPiece4 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[7/1073741824, 473/1073741824, 371/268435456, 3563/134217728], [0]], ![[15/2, (-15/536870912), (-893/1073741824), (-5365/1073741824)], [0]]] i j
    | .inr (.inl i) => ![[7667031/1073741824, 412857951/1073741824, (-568678623/1073741824), 864242341/1073741824], [0]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[1125357/1073741824, 6541699/1073741824, 6348057/33554432, (-15806451/67108864)]], ![[0]]] i l
  r := 1/1000
  ε := 8263/10000000
  K := 291/50
  ρ := 1647/100000000
  δ := 9423/1000000000
  M := 16

/-- 02.20: the certificate. -/
def routeChainCertificate : Certificate 2 1 (Fin 1) (Fin 1) where
  η := 0
  pieces := [routeChainCertPiece0, routeChainCertPiece1, routeChainCertPiece2, routeChainCertPiece3, routeChainCertPiece4]

/-- 02.12: the data are admissible, decided by the kernel. -/
theorem routeChainRational_admissible : routeChainRational.Admissible := by decide +kernel

/-- 02.20: the data are well posed, decided by the kernel. -/
theorem routeChainRational_wellPosed : routeChainRational.WellPosed := by decide +kernel

/-- 02.20: the certificate checks, decided by the kernel. -/
theorem routeChainCertificate_check : routeChainRational.check routeChainCertificate = true := by
  decide +kernel

end MindFormal
