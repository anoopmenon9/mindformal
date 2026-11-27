import MindFormal.Run.RationalEnclosure
set_option linter.style.header false
set_option linter.style.whitespace false
set_option linter.style.longLine false

/-!
02.20: 11.10 paragraph 6's closing member: two contents (the sought 0 at activity 3/100, the cue 1 at 3/10, natively attended throughout), links written from zero by a quarter unit of training (u = 1, 1), then two units of search (u0 = 0, u1 = 49/1000); awareness bar 29/250.
Written by `tools/mind_builder.py` from `SearchCloseCertificate.json`; regenerate it rather than edit it. The data
with a schedule of 10 pieces, a certificate (input tolerance 0, largest radius 6727/10000000),
and the three facts the kernel decides: the data are admissible, they are well posed, and the certificate
checks.
-/

namespace MindFormal
open RationalMind

/-- 02.20: piece 0 of the schedule. -/
def searchCloseSchedulePiece0 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [1]
  focus := ![0, 1]

/-- 02.20: piece 1 of the schedule. -/
def searchCloseSchedulePiece1 : SchedulePiece 2 where
  dur := 1/8
  input := fun _ ↦ [1]
  focus := ![0, 1]

/-- 02.20: piece 2 of the schedule. -/
def searchCloseSchedulePiece2 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [49/1000]]
  focus := ![0, 1]

/-- 02.20: piece 3 of the schedule. -/
def searchCloseSchedulePiece3 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [49/1000]]
  focus := ![0, 1]

/-- 02.20: piece 4 of the schedule. -/
def searchCloseSchedulePiece4 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [49/1000]]
  focus := ![0, 1]

/-- 02.20: piece 5 of the schedule. -/
def searchCloseSchedulePiece5 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [49/1000]]
  focus := ![0, 1]

/-- 02.20: piece 6 of the schedule. -/
def searchCloseSchedulePiece6 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [49/1000]]
  focus := ![0, 1]

/-- 02.20: piece 7 of the schedule. -/
def searchCloseSchedulePiece7 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [49/1000]]
  focus := ![0, 1]

/-- 02.20: piece 8 of the schedule. -/
def searchCloseSchedulePiece8 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [49/1000]]
  focus := ![0, 1]

/-- 02.20: piece 9 of the schedule. -/
def searchCloseSchedulePiece9 : SchedulePiece 2 where
  dur := 1/4
  input := ![[0], [49/1000]]
  focus := ![0, 1]

/-- 02.12, 02.20: 11.10 paragraph 6's closing member: two contents (the sought 0 at activity 3/100, the cue 1 at 3/10, natively attended throughout), links written from zero by a quarter unit of training (u = 1, 1), then two units of search (u0 = 0, u1 = 49/1000); awareness bar 29/250. -/
def searchCloseRational : RationalMind 2 1 (Fin 1) (Fin 1) (Fin 8) where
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
  awarenessBar := 29/250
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
    | .inr (.inl i) => ![3/100, 3/10] i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => 7/25
  schedule := [searchCloseSchedulePiece0, searchCloseSchedulePiece1, searchCloseSchedulePiece2, searchCloseSchedulePiece3, searchCloseSchedulePiece4, searchCloseSchedulePiece5, searchCloseSchedulePiece6, searchCloseSchedulePiece7, searchCloseSchedulePiece8, searchCloseSchedulePiece9]

/-- 02.20: piece 0 of the certificate (path degree 3). -/
def searchCloseCertPiece0 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[0, 77416785/536870912, (-5425653/1073741824), 60837/536870912], [0, 154833571/1073741824, (-4679147/1073741824), 92637/1073741824]], ![[0, 12223207/67108864, (-20056005/1073741824), 1310745/1073741824], [0, 97785657/536870912, (-19113167/1073741824), 1232685/1073741824]]] i j
    | .inr (.inl i) => ![[3/100, 24549/536870912, (-81/536870912), 11/268435456], [3/10, 20161/1073741824, 43/268435456, (-45/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[7/25, (-2684355/1073741824), 13667/1073741824, (-23/536870912)]], ![[7/25, 53687/268435456, (-973/1073741824), 1/268435456]]] i l
  r := 1/500
  ε := 1657/5000000
  K := 1157/1000
  ρ := 2229/50000000
  δ := 0
  M := 48

/-- 02.20: piece 1 of the certificate (path degree 3). -/
def searchCloseCertPiece1 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[9634829/536870912, 153482859/1073741824, (-2690013/536870912), 60319/536870912], [9640633/536870912, 153668125/1073741824, (-580551/134217728), 11495/134217728]], ![[24135599/1073741824, 11913669/67108864, (-9782249/536870912), 1278433/1073741824], [24150179/1073741824, 23856345/134217728, (-18650931/1073741824), 1202901/1073741824]]] i j
    | .inr (.inl i) => ![[16109195/536870912, 12265/268435456, (-145/1073741824), 21/536870912], [161062535/536870912, 10101/536870912, 39/268435456, (-43/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[75078095/268435456, (-670235/268435456), 6825/536870912, (-23/536870912)]], ![[300674539/1073741824, 214505/1073741824, (-243/268435456), 1/268435456]]] i l
  r := 1/500
  ε := 3207/10000000
  K := 1147/1000
  ρ := 9457/100000000
  δ := 4459/100000000
  M := 48

/-- 02.20: piece 2 of the certificate (path degree 3). -/
def searchCloseCertPiece2 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[9592797/268435456, 2154769/1073741824, (-77653/1073741824), 105/67108864], [2401087/67108864, 270083/134217728, (-4041/67108864), 1263/1073741824]], ![[47659739/1073741824, 43148151/1073741824, (-4453895/1073741824), 143523/536870912], [11929363/268435456, 10815217/268435456, (-4222399/1073741824), 269021/1073741824]]] i j
    | .inr (.inl i) => ![[4028065/134217728, 2591/268435456, (-769/1073741824), 17/134217728], [322127597/1073741824, 23505/536870912, 883/536870912, (-293/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[74994369/268435456, (-1338765/536870912), 13439/1073741824, (-47/1073741824)]], ![[300701337/1073741824, 214263/1073741824, (-209/268435456), 1/134217728]]] i l
  r := 1/500
  ε := 4723/50000000
  K := 3257/5000
  ρ := 137/1000000
  δ := 4729/50000000
  M := 48

/-- 02.20: piece 3 of the certificate (path degree 3). -/
def searchCloseCertPiece3 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[38905053/1073741824, 2116257/1073741824, (-38197/536870912), 1655/1073741824], [38953537/1073741824, 2128573/1073741824, (-63709/1073741824), 39/33554432]], ![[58172893/1073741824, 40974943/1073741824, (-529831/134217728), 136543/536870912], [58272973/1073741824, 20600017/536870912, (-1005167/268435456), 64043/268435456]]] i j
    | .inr (.inl i) => ![[32227065/1073741824, 10005/1073741824, (-667/1073741824), 115/1073741824], [5033429/16777216, 23919/536870912, 1547/1073741824, (-123/536870912)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[74827233/268435456, (-2670819/1073741824), 3351/268435456, (-47/1073741824)]], ![[300754851/1073741824, 106923/536870912, (-415/536870912), 1/134217728]]] i l
  r := 1/500
  ε := 8949/100000000
  K := 809/1250
  ρ := 371/2000000
  δ := 1371/10000000
  M := 48

/-- 02.20: piece 4 of the certificate (path degree 3). -/
def searchCloseCertPiece4 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[39429369/1073741824, 1039185/536870912, (-4697/67108864), 1631/1073741824], [19740859/536870912, 262119/134217728, (-62773/1073741824), 1233/1073741824]], ![[68155981/1073741824, 38906745/1073741824, (-4033871/1073741824), 259811/1073741824], [17081423/268435456, 39237661/1073741824, (-957143/268435456), 121969/536870912]]] i j
    | .inr (.inl i) => ![[16114763/536870912, 9693/1073741824, (-581/1073741824), 97/1073741824], [80537877/268435456, 24283/536870912, 1363/1073741824, (-209/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[298642065/1073741824, (-2664125/1073741824), 13369/1073741824, (-23/536870912)]], ![[75202065/268435456, 26679/134217728, (-103/134217728), 7/1073741824]]] i l
  r := 1/500
  ε := 8483/100000000
  K := 6433/10000
  ρ := 241/1000000
  δ := 29/156250
  M := 48

/-- 02.20: piece 5 of the certificate (path degree 3). -/
def searchCloseCertPiece5 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[19972145/536870912, 510275/268435456, (-73929/1073741824), 803/536870912], [10000513/268435456, 2065797/1073741824, (-61849/1073741824), 1217/1073741824]], ![[77634609/1073741824, 18469225/536870912, (-479881/134217728), 247187/1073741824], [77899633/1073741824, 37369045/1073741824, (-1822825/536870912), 116145/536870912]]] i j
    | .inr (.inl i) => ![[32231915/1073741824, 9421/1073741824, (-127/268435456), 83/1073741824], [80540933/268435456, 6151/134217728, 603/536870912, (-179/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[74494217/268435456, (-1328725/536870912), 6667/536870912, (-23/536870912)]], ![[300861567/1073741824, 106511/536870912, (-819/1073741824), 7/1073741824]]] i l
  r := 1/500
  ε := 8041/100000000
  K := 1279/2000
  ρ := 3047/10000000
  δ := 2411/10000000
  M := 48

/-- 02.20: piece 6 of the certificate (path degree 3). -/
def searchCloseCertPiece6 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[40449969/1073741824, 501109/268435456, (-18181/268435456), 1581/1073741824], [20257327/536870912, 2035101/1073741824, (-7617/134217728), 1201/1073741824]], ![[10829143/134217728, 8766301/268435456, (-1826845/536870912), 117591/536870912], [87017671/1073741824, 35589709/1073741824, (-1735731/536870912), 110599/536870912]]] i j
    | .inr (.inl i) => ![[125915/4194304, 9183/1073741824, (-223/536870912), 9/134217728], [161088053/536870912, 24889/536870912, 67/67108864, (-77/536870912)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[297313339/1073741824, (-2650791/1073741824), 3325/268435456, (-23/536870912)]], ![[300914771/1073741824, 212613/1073741824, (-407/536870912), 3/536870912]]] i l
  r := 1/500
  ε := 953/12500000
  K := 6359/10000
  ρ := 189/500000
  δ := 381/1250000
  M := 48

/-- 02.20: piece 7 of the certificate (path degree 3). -/
def searchCloseCertPiece7 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[20473279/536870912, 1968371/1073741824, (-35769/536870912), 1557/1073741824], [5127455/134217728, 1002429/536870912, (-60035/1073741824), 593/536870912]], ![[23793691/268435456, 8320597/268435456, (-434667/134217728), 55941/268435456], [23925397/268435456, 33895391/1073741824, (-413199/134217728), 210637/1073741824]]] i j
    | .inr (.inl i) => ![[32236509/1073741824, 8973/1073741824, (-49/134217728), 31/536870912], [40273577/134217728, 25143/536870912, 957/1073741824, (-67/536870912)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[296651471/1073741824, (-1322075/536870912), 6633/536870912, (-45/1073741824)]], ![[150483937/536870912, 212207/1073741824, (-405/536870912), 3/536870912]]] i l
  r := 1/500
  ε := 7231/100000000
  K := 253/400
  ρ := 37/80000
  δ := 3781/10000000
  M := 48

/-- 02.20: piece 8 of the certificate (path degree 3). -/
def searchCloseCertPiece8 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[10358551/268435456, 1932893/1073741824, (-70371/1073741824), 383/268435456], [41517121/1073741824, 1975063/1073741824, (-59145/1073741824), 585/536870912]], ![[25820381/268435456, 7896403/268435456, (-1654771/536870912), 106453/536870912], [103972127/1073741824, 32282031/1073741824, (-3147641/1073741824), 50145/268435456]]] i j
    | .inr (.inl i) => ![[4029841/134217728, 8789/1073741824, (-345/1073741824), 27/536870912], [322201245/1073741824, 50739/1073741824, 857/1073741824, (-117/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[147995631/536870912, (-2637525/1073741824), 827/67108864, (-45/1073741824)]], ![[301020875/1073741824, 52951/268435456, (-805/1073741824), 5/1073741824]]] i l
  r := 1/500
  ε := 3429/50000000
  K := 1573/2500
  ρ := 7/12500
  δ := 2313/5000000
  M := 48

/-- 02.20: piece 9 of the certificate (path degree 3). -/
def searchCloseCertPiece9 : RationalMind.CertPiece 2 1 (Fin 1) (Fin 1) where
  path := fun v ↦ match v with
    | .inl (i, j) => ![![[41913053/1073741824, 1897995/1073741824, (-34611/536870912), 377/268435456], [5250901/134217728, 1945709/1073741824, (-14567/268435456), 577/536870912]], ![[110974407/1073741824, 29970701/1073741824, (-3149891/1073741824), 202579/1073741824], [55924521/536870912, 30745763/1073741824, (-2997231/1073741824), 47751/268435456]]] i j
    | .inr (.inl i) => ![[32240905/1073741824, 4313/536870912, (-305/1073741824), 3/67108864], [322213981/1073741824, 25573/536870912, 769/1073741824, (-103/1073741824)]] i
    | .inr (.inr (.inl _)) => [0]
    | .inr (.inr (.inr (i, l))) => ![![[295332707/1073741824, (-1315459/536870912), 6599/536870912, (-45/1073741824)]], ![[18817111/67108864, 105701/536870912, (-801/1073741824), 5/1073741824]]] i l
  r := 1/500
  ε := 3253/50000000
  K := 6261/10000
  ρ := 6727/10000000
  δ := 5601/10000000
  M := 48

/-- 02.20: the certificate. -/
def searchCloseCertificate : Certificate 2 1 (Fin 1) (Fin 1) where
  η := 0
  pieces := [searchCloseCertPiece0, searchCloseCertPiece1, searchCloseCertPiece2, searchCloseCertPiece3, searchCloseCertPiece4, searchCloseCertPiece5, searchCloseCertPiece6, searchCloseCertPiece7, searchCloseCertPiece8, searchCloseCertPiece9]

/-- 02.12: the data are admissible, decided by the kernel. -/
theorem searchCloseRational_admissible : searchCloseRational.Admissible := by decide +kernel

/-- 02.20: the data are well posed, decided by the kernel. -/
theorem searchCloseRational_wellPosed : searchCloseRational.WellPosed := by decide +kernel

/-- 02.20: the certificate checks, decided by the kernel. -/
theorem searchCloseCertificate_check : searchCloseRational.check searchCloseCertificate = true := by
  decide +kernel

end MindFormal
