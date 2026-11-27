import MindFormal.Run.RationalEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-!
02.20: 11.10 paragraph 6's widening member: two contents (the sought 0 at activity 1/5, the cue 1 at 3/10, natively attended throughout), links written from zero by 3/20 of a unit of training (u = 1, 1), then two units of search (u0 = 0, u1 = 1/20); awareness bar 21/100.
Written by `tools/mind_builder.py` from `SearchWidenCertificate.json`; regenerate it rather than edit it. The data
with a schedule of 10 pieces, a certificate (input tolerance 0, largest radius 319/625000),
and the three facts the kernel decides: the data are admissible, they are well posed, and the certificate
checks.
-/

namespace MindFormal
open RationalMind

/-- 02.20: piece 0 of the schedule. -/
def searchWidenSchedulePiece0 : SchedulePiece 2 where
  dur := 3/40
  input := fun _ ↦ [1]
  focus := ![0, 1]

/-- 02.20: piece 1 of the schedule. -/
def searchWidenSchedulePiece1 : SchedulePiece 2 where
  dur := 3/40
  input := fun _ ↦ [1]
  focus := ![0, 1]

/-- 02.20: piece 2 of the schedule. -/
def searchWidenSchedulePiece2 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/20]]
  focus := ![0, 1]

/-- 02.20: piece 3 of the schedule. -/
def searchWidenSchedulePiece3 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/20]]
  focus := ![0, 1]

/-- 02.20: piece 4 of the schedule. -/
def searchWidenSchedulePiece4 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/20]]
  focus := ![0, 1]

/-- 02.20: piece 5 of the schedule. -/
def searchWidenSchedulePiece5 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/20]]
  focus := ![0, 1]

/-- 02.20: piece 6 of the schedule. -/
def searchWidenSchedulePiece6 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/20]]
  focus := ![0, 1]

/-- 02.20: piece 7 of the schedule. -/
def searchWidenSchedulePiece7 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/20]]
  focus := ![0, 1]

/-- 02.20: piece 8 of the schedule. -/
def searchWidenSchedulePiece8 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/20]]
  focus := ![0, 1]

/-- 02.20: piece 9 of the schedule. -/
def searchWidenSchedulePiece9 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [1/20]]
  focus := ![0, 1]

/-- 02.12, 02.20: 11.10 paragraph 6's widening member: two contents (the sought 0 at activity 1/5, the cue 1 at 3/10, natively attended throughout), links written from zero by 3/20 of a unit of training (u = 1, 1), then two units of search (u0 = 0, u1 = 1/20); awareness bar 21/100. -/
def searchWidenRational : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) where
  horizons := [0]
  rates := [0]
  ν := 1/10000
  σ := 1/100
  g := 1/100
  β := 1/2
  η := fun _ ↦ 1/10
  τ := fun _ ↦ 1
  rate := fun _ ↦ 1/100
  driveInput := 1
  driveFocus := 1/1000
  residue := fun _ ↦ 0
  presence := fun _ ↦ 1
  delivery := fun _ _ ↦ 0
  response := fun _ _ ↦ 1
  gainFloor := 1
  gainWeight := fun _ _ ↦ 0
  gainCap := 0
  sensed := Finset.univ
  primary := ∅
  attentionActivity := 1
  attentionValue := fun _ _ ↦ 0
  outputActivity := 1
  outputValue := fun _ _ ↦ 0
  outputs := fun _ ↦ true
  awarenessBar := 21/100
  attentionBar := 29/100
  actionBar := 1
  pause := fun _ ↦ 1
  loading := fun v ↦ match v with
    | .inl (i, j) => ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]]] i j
    | .inr (.inl i) => ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]] i
    | .inr (.inr (.inl (i, b, t))) => ![![![![0, 0, 0, 0, 0, 0, 1, 0]]], ![![![0, 0, 0, 0, 0, 0, 0, 1]]]] i b t
    | .inr (.inr (.inr _)) => (fun _ ↦ 0)
  start := fun v ↦ match v with
    | .inl _ => 0
    | .inr (.inl i) => ![1/5, 3/10] i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 7/25
  schedule := [searchWidenSchedulePiece0, searchWidenSchedulePiece1, searchWidenSchedulePiece2, searchWidenSchedulePiece3, searchWidenSchedulePiece4, searchWidenSchedulePiece5, searchWidenSchedulePiece6, searchWidenSchedulePiece7, searchWidenSchedulePiece8, searchWidenSchedulePiece9]

/-- 02.20: piece 0 of the certificate (path degree 3). -/
def searchWidenCertPiece0 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[0, 180388623/1073741824, (-7794159/536870912), 884763/1073741824], [0, 11274289/67108864, (-7633103/536870912), 429083/536870912]], ![[0, 195571329/1073741824, (-2723779/134217728), 796387/536870912], [0, 195571329/1073741824, (-2680127/134217728), 194781/134217728]]] i j
    | .inr (.inl i) => ![[1/5, 30845/1073741824, (-83/1073741824), 29/1073741824], [3/10, 20161/1073741824, 13/134217728, (-1/33554432)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[7/25, (-858993/1073741824), 4449/1073741824, (-15/1073741824)]], ![[7/25, 53687/268435456, (-973/1073741824), 1/268435456]]] i l
  r := 1/500
  ε := 101/500000
  K := 1173/1000
  ρ := 99/6250000
  δ := 0
  M := 48

/-- 02.20: piece 1 of the certificate (path degree 3). -/
def searchWidenCertPiece1 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[3360459/268435456, 44516325/268435456, (-240457/16777216), 436711/536870912], [3360909/268435456, 11132073/67108864, (-15073121/1073741824), 847323/1073741824]], ![[454561/33554432, 96164829/536870912, (-21431865/1073741824), 1566511/1073741824], [14547901/1073741824, 192381459/1073741824, (-21090417/1073741824), 1532783/1073741824]]] i j
    | .inr (.inl i) => ![[107375339/536870912, 30833/1073741824, (-77/1073741824), 7/268435456], [80531015/268435456, 1261/67108864, 97/1073741824, (-15/536870912)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[300583311/1073741824, (-429163/536870912), 2223/536870912, (-15/1073741824)]], ![[300663811/1073741824, 107301/536870912, (-243/268435456), 1/268435456]]] i l
  r := 1/500
  ε := 1977/10000000
  K := 583/500
  ρ := 41/1250000
  δ := 317/20000000
  M := 48

/-- 02.20: piece 2 of the certificate (path degree 3). -/
def searchWidenCertPiece2 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[26710537/1073741824, 3189019/134217728, (-1104417/536870912), 15471/134217728], [26717695/1073741824, 12763265/536870912, (-67493/33554432), 119993/1073741824]], ![[28850783/1073741824, 46394739/1073741824, (-5171323/1073741824), 46315/134217728], [7214631/268435456, 5802593/134217728, (-2541855/536870912), 45297/134217728]]] i j
    | .inr (.inl i) => ![[107376495/536870912, (-7173/1073741824), 4351/1073741824, (-283/268435456)], [161062787/536870912, 46353/1073741824, (-1987/1073741824), 481/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[150259481/536870912, (-214415/268435456), 4253/1073741824, (-1/1073741824)]], ![[300679901/1073741824, 214457/1073741824, (-841/1073741824), (-3/1073741824)]]] i l
  r := 1/500
  ε := 1077/10000000
  K := 3411/5000
  ρ := 6827/100000000
  δ := 3281/100000000
  M := 48

/-- 02.20: piece 3 of the certificate (path degree 3). -/
def searchWidenCertPiece3 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[32952457/1073741824, 24430911/1073741824, (-1058011/536870912), 118511/1073741824], [32966217/1073741824, 24469111/1073741824, (-1034897/536870912), 57481/536870912]], ![[40132049/1073741824, 43878433/1073741824, (-4893493/1073741824), 350583/1073741824], [5018955/134217728, 43946721/1073741824, (-2405993/536870912), 171519/536870912]]] i j
    | .inr (.inl i) => ![[214751451/1073741824, (-651/134217728), 3509/1073741824, (-821/1073741824)], [322137045/1073741824, 45449/1073741824, (-815/536870912), 175/536870912]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[300304813/1073741824, (-427767/536870912), 1063/268435456, (-1/268435456)]], ![[300733463/1073741824, 53509/268435456, (-843/1073741824), (-1/536870912)]]] i l
  r := 1/500
  ε := 1013/10000000
  K := 6767/10000
  ρ := 217/2000000
  δ := 1707/25000000
  M := 48

/-- 02.20: piece 4 of the certificate (path degree 3). -/
def searchWidenCertPiece4 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[38929785/1073741824, 23395091/1073741824, (-2027151/1073741824), 113487/1073741824], [38955929/1073741824, 11727871/536870912, (-61987/33554432), 13769/134217728]], ![[12700323/268435456, 20748655/536870912, (-4630613/1073741824), 82929/268435456], [50842931/1073741824, 10401235/268435456, (-2277381/536870912), 324727/1073741824]]] i j
    | .inr (.inl i) => ![[214750355/1073741824, (-1803/536870912), 2897/1073741824, (-615/1073741824)], [322148311/1073741824, 44699/1073741824, (-1369/1073741824), 263/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[300091195/1073741824, (-26669/33554432), 4249/1073741824, (-5/1073741824)]], ![[300786919/1073741824, 106807/536870912, (-845/1073741824), (-1/1073741824)]]] i l
  r := 1/500
  ε := 9529/100000000
  K := 1679/2500
  ρ := 193/1250000
  δ := 543/5000000
  M := 48

/-- 02.20: piece 5 of the certificate (path degree 3). -/
def searchWidenCertPiece5 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[22326817/536870912, 11201383/536870912, (-1942047/1073741824), 27171/268435456], [44697611/1073741824, 702643/33554432, (-1900981/1073741824), 105549/1073741824]], ![[60891389/1073741824, 613189/16777216, (-547735/134217728), 313865/1073741824], [60964567/1073741824, 4923543/134217728, (-4311269/1073741824), 153695/536870912]]] i j
    | .inr (.inl i) => ![[214749625/1073741824, (-71/33554432), 2439/1073741824, (-473/1073741824)], [80539851/268435456, 44063/1073741824, (-1173/1073741824), 203/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[74969527/268435456, (-851285/1073741824), 4245/1073741824, (-7/1073741824)]], ![[150420135/536870912, 213191/1073741824, (-423/536870912), (-1/1073741824)]]] i l
  r := 1/500
  ε := 8971/100000000
  K := 6667/10000
  ρ := 207/1000000
  δ := 309/2000000
  M := 48

/-- 02.20: piece 6 of the certificate (path degree 3). -/
def searchWidenCertPiece6 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[25067323/536870912, 10726047/536870912, (-1860545/1073741824), 104089/1073741824], [50201593/1073741824, 10776925/536870912, (-910915/536870912), 101143/1073741824]], ![[35216725/536870912, 37111907/1073741824, (-4146533/1073741824), 148487/536870912], [35273501/536870912, 37290249/1073741824, (-4080775/1073741824), 290977/1073741824]]] i j
    | .inr (.inl i) => ![[107374601/536870912, (-1141/1073741824), 2085/1073741824, (-93/268435456)], [161085175/536870912, 21757/536870912, (-511/536870912), 5/33554432]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[18729097/67108864, (-212291/268435456), 265/67108864, (-1/134217728)]], ![[300893515/1073741824, 6649/33554432, (-423/536870912)]]] i l
  r := 1/500
  ε := 33/390625
  K := 6621/10000
  ρ := 1337/5000000
  δ := 2071/10000000
  M := 48

/-- 02.20: piece 7 of the certificate (path degree 3). -/
def searchWidenCertPiece7 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[13845753/268435456, 160479/8388608, (-1782489/1073741824), 24923/268435456], [13869443/268435456, 20661875/1073741824, (-1745983/1073741824), 96923/1073741824]], ![[19864227/268435456, 35094229/1073741824, (-1961925/536870912), 140497/536870912], [39809531/536870912, 4413041/134217728, (-3862589/1073741824), 137719/536870912]]] i j
    | .inr (.inl i) => ![[107374521/536870912, (-167/1073741824), 1807/1073741824, (-149/536870912)], [322181167/1073741824, 43033/1073741824, (-451/536870912), 129/1073741824]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[149726763/536870912, (-847045/1073741824), 2117/536870912, (-1/134217728)]], ![[150473327/536870912, 212345/1073741824, (-847/1073741824)]]] i l
  r := 1/500
  ε := 3979/50000000
  K := 6577/10000
  ρ := 337/1000000
  δ := 107/400000
  M := 48

/-- 02.20: piece 8 of the certificate (path degree 3). -/
def searchWidenCertPiece8 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[15102123/268435456, 19668735/1073741824, (-853865/536870912), 23871/268435456], [60535631/1073741824, 19807033/1073741824, (-418325/268435456), 92883/1073741824]], ![[5499351/67108864, 16592451/536870912, (-3713151/1073741824), 132937/536870912], [22052009/268435456, 2089037/67108864, (-3656055/1073741824), 260727/1073741824]]] i j
    | .inr (.inl i) => ![[53687277/268435456, 681/1073741824, 99/67108864, (-243/1073741824)], [161095935/536870912, 21303/536870912, (-403/536870912), 53/536870912]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[149621015/536870912, (-844929/1073741824), 1057/268435456, (-9/1073741824)]], ![[300999687/1073741824, 105961/536870912, (-847/1073741824)]]] i l
  r := 1/500
  ε := 3749/50000000
  K := 817/1250
  ρ := 2087/5000000
  δ := 3371/10000000
  M := 48

/-- 02.20: piece 9 of the certificate (path degree 3). -/
def searchWidenCertPiece9 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[65220435/1073741824, 9416375/536870912, (-1636127/1073741824), 1429/16777216], [65384259/1073741824, 18987775/1073741824, (-1603647/1073741824), 22253/268435456]], ![[96057923/1073741824, 15689047/536870912, (-3513789/1073741824), 251569/1073741824], [48169877/536870912, 31645369/1073741824, (-432569/134217728), 246801/1073741824]]] i j
    | .inr (.inl i) => ![[107374687/536870912, 357/268435456, 1403/1073741824, (-201/1073741824)], [322202473/1073741824, 42223/1073741824, (-727/1073741824), 11/134217728]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[299031061/1073741824, (-842817/1073741824), 4221/1073741824, (-5/536870912)]], ![[301052615/1073741824, 211499/1073741824, (-423/536870912), 1/1073741824]]] i l
  r := 1/500
  ε := 3533/50000000
  K := 6497/10000
  ρ := 319/625000
  δ := 167/400000
  M := 48

/-- 02.20: the certificate. -/
def searchWidenCertificate : Certificate 2 1 (Fin 1) (Fin 1) where
  η := 0
  pieces := [searchWidenCertPiece0, searchWidenCertPiece1, searchWidenCertPiece2, searchWidenCertPiece3, searchWidenCertPiece4, searchWidenCertPiece5, searchWidenCertPiece6, searchWidenCertPiece7, searchWidenCertPiece8, searchWidenCertPiece9]

/-- 02.12: the data are admissible, decided by the kernel. -/
theorem searchWidenRational_admissible : searchWidenRational.Admissible := by decide +kernel

/-- 02.20: the data are well posed, decided by the kernel. -/
theorem searchWidenRational_wellPosed : searchWidenRational.WellPosed := by decide +kernel

/-- 02.20: the certificate checks, decided by the kernel. -/
theorem searchWidenCertificate_check : searchWidenRational.check searchWidenCertificate = true := by
  decide +kernel

end MindFormal
