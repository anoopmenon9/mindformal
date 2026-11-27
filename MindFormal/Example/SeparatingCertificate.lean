import MindFormal.Run.RationalEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-!
02.20: 03.7's separating family: content 0 driven for 1/4 then released, content 1 held below the bar until 5/8 then driven above it; both start at 1/20, action read O = x with bar 1/10.
Written by `tools/mind_builder.py` from `SeparatingCertificate.json`; regenerate it rather than edit it. The data
with a schedule of 7 pieces, a certificate (input tolerance 0, largest radius 4847/1000000),
and the three facts the kernel decides: the data are admissible, they are well posed, and the certificate
checks.
-/

namespace MindFormal
open RationalMind

/-- 02.20: piece 0 of the schedule. -/
def separatingSchedulePiece0 : SchedulePiece 2 where
  dur := 1/8
  input := ![[1], [1/3]]
  focus := fun _ ↦ 0

/-- 02.20: piece 1 of the schedule. -/
def separatingSchedulePiece1 : SchedulePiece 2 where
  dur := 1/8
  input := ![[1], [1/3]]
  focus := fun _ ↦ 0

/-- 02.20: piece 2 of the schedule. -/
def separatingSchedulePiece2 : SchedulePiece 2 where
  dur := 1/8
  input := ![[0], [1/7]]
  focus := fun _ ↦ 0

/-- 02.20: piece 3 of the schedule. -/
def separatingSchedulePiece3 : SchedulePiece 2 where
  dur := 1/8
  input := ![[0], [1/7]]
  focus := fun _ ↦ 0

/-- 02.20: piece 4 of the schedule. -/
def separatingSchedulePiece4 : SchedulePiece 2 where
  dur := 1/8
  input := ![[0], [1/7]]
  focus := fun _ ↦ 0

/-- 02.20: piece 5 of the schedule. -/
def separatingSchedulePiece5 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/3]]
  focus := fun _ ↦ 0

/-- 02.20: piece 6 of the schedule. -/
def separatingSchedulePiece6 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/3]]
  focus := fun _ ↦ 0

/-- 02.12, 02.20: 03.7's separating family: content 0 driven for 1/4 then released, content 1 held below the bar until 5/8 then driven above it; both start at 1/20, action read O = x with bar 1/10. -/
def separatingRational : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) where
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
  actionBar := 1/10
  pause := fun _ ↦ 1
  loading := fun v ↦ match v with
    | .inl (i, j) => ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]]] i j
    | .inr (.inl i) => ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]] i
    | .inr (.inr (.inl (i, b, t))) => ![![![![0, 0, 0, 0, 0, 0, 1, 0]]], ![![![0, 0, 0, 0, 0, 0, 0, 1]]]] i b t
    | .inr (.inr (.inr _)) => (fun _ ↦ 0)
  start := fun v ↦ match v with
    | .inl _ => 0
    | .inr (.inl _) => 1/20
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 1/20
  schedule := [separatingSchedulePiece0, separatingSchedulePiece1, separatingSchedulePiece2, separatingSchedulePiece3, separatingSchedulePiece4, separatingSchedulePiece5, separatingSchedulePiece6]

/-- 02.20: piece 0 of the certificate (path degree 4). -/
def separatingCertPiece0 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[0, 14093/536870912, 551/134217728, 14725/536870912, (-8357/1073741824)], [0, 14093/536870912, 4409/1073741824, 641/268435456, (-789/1073741824)]], ![[0, 5145/536870912, 9/16777216, 11051/1073741824, (-4387/1073741824)], [0, 5145/536870912, 575/1073741824, 1275/1073741824, (-533/1073741824)]]] i j
    | .inr (.inl i) => ![[1/20, 176400421/536870912, (-44099109/268435456), 14676849/268435456, (-13812211/1073741824)], [1/20, 46017501/1073741824, (-23008161/1073741824), 7657627/1073741824, (-450413/268435456)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[1/20, 21/134217728, 176385609/1073741824, (-14653895/134217728), 10144639/268435456]], ![[1/20, 11/536870912, 11503409/536870912, (-15290997/1073741824), 5292879/1073741824]]] i l
  r := 1/100
  ε := 71/62500
  K := 2
  ρ := 807/5000000
  δ := 0
  M := 64

/-- 02.20: piece 1 of the certificate (path degree 4). -/
def separatingCertPiece1 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[57/16777216, 30603/1073741824, 7333/536870912, 25241/1073741824, (-4381/536870912)], [3597/1073741824, 14701/536870912, 331/67108864, 2165/1073741824, (-439/536870912)]], ![[329/268435456, 5459/536870912, 4311/1073741824, 8857/1073741824, (-3865/1073741824)], [649/536870912, 10489/1073741824, 251/268435456, 63/67108864, (-235/536870912)]]] i j
    | .inr (.inl i) => ![[95142293/1073741824, 311345739/1073741824, (-155669079/1073741824), 51809111/1073741824, (-3047277/268435456)], [59094293/1073741824, 40610337/1073741824, (-20304545/1073741824), 3378911/536870912, (-794951/536870912)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[56224077/1073741824, 4864795/134217728, 8512569/67108864, (-48489999/536870912), 8571701/268435456]], ![[27009001/536870912, 5076309/1073741824, 17765373/1073741824, (-12649529/1073741824), 4472209/1073741824]]] i l
  r := 1/100
  ε := 77/80000
  K := 2
  ρ := 3441/10000000
  δ := 323/2000000
  M := 64

/-- 02.20: piece 2 of the certificate (path degree 4). -/
def separatingCertPiece2 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[7749/1073741824, 1933/536870912, 43/268435456, (-2761/1073741824), 2283/1073741824], [7359/1073741824, 3367/1073741824, (-1409/1073741824), 227/536870912, (-41/268435456)]], ![[691/268435456, 6377/1073741824, 3719/1073741824, (-819/268435456), 1093/1073741824], [1313/536870912, 5555/1073741824, 333/536870912, 81/1073741824, (-79/1073741824)]]] i j
    | .inr (.inl i) => ![[131726395/1073741824, (-131726379/1073741824), 65861795/1073741824, (-2739945/134217728), 5157069/1073741824], [63866137/1073741824, 16664725/1073741824, (-8331865/1073741824), 2772927/1073741824, (-652461/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[63035971/1073741824, 68690353/1073741824, (-25050535/268435456), 55201241/1073741824, (-8920063/536870912)]], ![[54906511/1073741824, 8959633/1073741824, 3851945/1073741824, (-4046469/1073741824), 48935/33554432]]] i l
  r := 1/100
  ε := 1361/2500000
  K := 2367/1000
  ρ := 5419/10000000
  δ := 1721/5000000
  M := 64

/-- 02.20: piece 3 of the certificate (path degree 4). -/
def separatingCertPiece3 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[4115/536870912, 3797/1073741824, (-653/1073741824), (-1629/1073741824), 773/536870912], [7759/1073741824, 3035/1073741824, (-627/536870912), 373/1073741824, (-59/536870912)]], ![[3613/1073741824, 3581/536870912, 81/33554432, (-1365/536870912), 481/536870912], [3331/1073741824, 1431/268435456, 689/1073741824, 21/536870912, (-65/1073741824)]]] i j
    | .inr (.inl i) => ![[116248135/1073741824, (-116248121/1073741824), 29061415/536870912, (-19343943/1073741824), 2275549/536870912], [65824299/1073741824, 7353321/536870912, (-919107/134217728), 1223533/536870912, (-35985/67108864)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[35080033/536870912, 5761001/134217728, (-20290681/268435456), 11574233/268435456, (-15174969/1073741824)]], ![[56079131/1073741824, 4872587/536870912, 2480223/1073741824, (-3265111/1073741824), 1309947/1073741824]]] i l
  r := 1/100
  ε := 2317/5000000
  K := 47/20
  ρ := 993/1250000
  δ := 271/500000
  M := 64

/-- 02.20: piece 4 of the certificate (path degree 3). -/
def separatingCertPiece4 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[2173/268435456, 1785/536870912, (-285/268435456), (-303/536870912)], [8119/1073741824, 1369/536870912, (-1123/1073741824), 73/268435456]], ![[71/16777216, 3845/536870912, 821/536870912, (-255/134217728)], [2029/536870912, 2949/536870912, 175/268435456, (-1/268435456)]]] i j
    | .inr (.inl i) => ![[102588619/1073741824, (-51293565/536870912), 51218549/1073741824, (-16066103/1073741824)], [16888095/268435456, 6489225/536870912, (-6479447/1073741824), 2032393/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[37369809/536870912, 13922101/536870912, (-32487207/536870912), 17748635/536870912]], ![[28664987/536870912, 5111407/536870912, 1357349/1073741824, (-2338069/1073741824)]]] i l
  r := 1/100
  ε := 983/2500000
  K := 467/200
  ρ := 1121/1000000
  δ := 1589/2000000
  M := 64

/-- 02.20: piece 5 of the certificate (path degree 4). -/
def separatingCertPiece5 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[9119/1073741824, 3257/1073741824, (-677/536870912), (-313/1073741824), 521/1073741824], [8445/1073741824, 2471/1073741824, (-1009/1073741824), 1129/1073741824, (-823/1073741824)]], ![[5527/1073741824, 3841/268435456, 985/268435456, (-4035/1073741824), 479/536870912], [2403/536870912, 1457/134217728, 3025/1073741824, 4081/1073741824, (-157/134217728)]]] i j
    | .inr (.inl i) => ![[90534139/1073741824, (-90533973/1073741824), 45259733/1073741824, (-14997431/1073741824), 1665803/536870912], [34538707/536870912, 145670873/1073741824, (-36411607/536870912), 24131111/1073741824, (-670073/134217728)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[77274249/1073741824, 6629609/536870912, (-51867321/1073741824), 32016391/1073741824, (-1258941/134217728)]], ![[58624467/1073741824, 10453969/1073741824, 8445487/134217728, (-722639/16777216), 15035439/1073741824]]] i l
  r := 1/100
  ε := 609/500000
  K := 97/40
  ρ := 619/250000
  δ := 561/500000
  M := 64

/-- 02.20: piece 6 of the certificate (path degree 4). -/
def separatingCertPiece6 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[4923/536870912, 1277/536870912, (-1399/1073741824), 47/268435456, 83/536870912], [4507/536870912, 2127/1073741824, (-461/1073741824), 21/67108864, (-157/536870912)]], ![[9555/1073741824, 8319/536870912, 1273/1073741824, (-1529/536870912), 961/1073741824], [249/33554432, 433/33554432, 5615/1073741824, 2799/1073741824, (-613/536870912)]]] i j
    | .inr (.inl i) => ![[35254029/536870912, (-70507929/1073741824), 8812079/268435456, (-11680011/1073741824), 2594657/1073741824], [50649895/536870912, 113448861/1073741824, (-28357335/536870912), 9396679/536870912, (-4174795/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[19452065/268435456, (-7300693/1073741824), (-31582231/1073741824), 5503597/268435456, (-7195049/1073741824)]], ![[16199199/268435456, 18251869/536870912, 38440133/1073741824, (-15660171/536870912), 5332955/536870912]]] i l
  r := 1/100
  ε := 1131/1250000
  K := 121/50
  ρ := 4847/1000000
  δ := 2477/1000000
  M := 64

/-- 02.20: the certificate. -/
def separatingCertificate : Certificate 2 1 (Fin 1) (Fin 1) where
  η := 0
  pieces := [separatingCertPiece0, separatingCertPiece1, separatingCertPiece2, separatingCertPiece3, separatingCertPiece4, separatingCertPiece5, separatingCertPiece6]

/-- 02.12: the data are admissible, decided by the kernel. -/
theorem separatingRational_admissible : separatingRational.Admissible := by decide +kernel

/-- 02.20: the data are well posed, decided by the kernel. -/
theorem separatingRational_wellPosed : separatingRational.WellPosed := by decide +kernel

/-- 02.20: the certificate checks, decided by the kernel. -/
theorem separatingCertificate_check : separatingRational.check separatingCertificate = true := by
  decide +kernel

end MindFormal
