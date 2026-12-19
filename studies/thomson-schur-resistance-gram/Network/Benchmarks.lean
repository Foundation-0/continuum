import Network.Integer
namespace Network

-- H = 6L. All matrix tests are entrywise.
abbrev Rows := List (List Int)
def entry : Rows → Mat
  | [], _, _ => 0
  | a :: _, 0, j => get a j
  | _ :: t, i+1, j => entry t i j
where
  get : List Int → Nat → Int
    | [], _ => 0
    | a :: _, 0 => a
    | _ :: t, j+1 => get t j

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => every n f && f n

-- Each row in V is a flattened n-by-n array indexed by the two terminals.
def potential (n : Nat) (V : Rows) (s t i : Nat) := entry V i (s*n+t)

def boundaryTest (n : Nat) (H V : Rows) (D : Int) : Bool :=
  decide (0 < D) && every n fun s => every n fun t =>
    if s = t then true else
    let v := potential n V s t
    let r := v s
    decide (0 < r) && decide (v t = 0) && every n fun i =>
      let b := if i = s then D else if i = t then -D else 0
      decide (dot n (entry H i) v = b) &&
      decide (dot n (entry H i) (fun j => r - v j) = -b)

def fosterTest (n : Nat) (H V : Rows) (D : Int) : Prop :=
  finSum n (fun s => finSum s (fun t =>
    -entry H s t * potential n V s t s)) = (Int.ofNat n - 1)*D

def recurrence (n : Nat) (H A B : Rows) (m c : Int) : Bool :=
  let P := matMul n (entry H) (entry A)
  decide (finSum n (fun i => P i i) = m*c) &&
  every n fun i => every n fun j =>
    decide (P i j + entry B i j = c * eyeMat i j)

def skipIndex (i k : Nat) := if k < i then k else k+1

def determinant : Nat → Mat → Int
  | 0, _ => 1
  | n+1, A => finSum (n+1) fun j =>
    let v := A 0 j * determinant n (fun i k => A (i+1) (skipIndex j k))
    if j%2 = 0 then v else -v

def coeffAt : List Rows → Nat → Rows
  | [], _ => []
  | a :: _, 0 => a
  | _ :: t, m+1 => coeffAt t m

-- The probe p/q for L becomes p/(6q) for H.
def probe (n : Nat) (H : Rows) (B : List Rows) (p q : Int) : Bool :=
  let Q := 6*q
  let A := fun i j => Q*eyeMat i j+p*entry H i j
  let C := fun i j => finSum n fun m =>
    p^m * Q^(n-1-m) * entry (coeffAt B m) i j
  let d := determinant n A
  every n fun i => every n fun j =>
    decide (matMul n A C i j = d*eyeMat i j)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- wheatstone_bridge
def bridgeH : Rows := [
  [120, -12, -66, -42],
  [-12, 30, -18, 0],
  [-66, -18, 114, -30],
  [-42, 0, -30, 72]]
def bridgeV : Rows := [
  [0, 7308, 2160, 3096, 0, 0, 864, 2556, 0, 6012, 0, 2196, 0, 6768, 1260, 0],
  [0, 0, 864, 2556, 7308, 0, 6876, 9324, 1296, 0, 0, 2952, 540, 0, 504, 0],
  [0, 6012, 0, 2196, 1296, 0, 0, 2952, 2160, 6876, 0, 3456, 900, 6372, 0, 0],
  [0, 6768, 1260, 0, 540, 0, 504, 0, 900, 6372, 0, 0, 3096, 9324, 3456, 0]]
theorem bridgeKron : boundaryTest 4 bridgeH bridgeV 195912 = true := by decide +kernel
theorem bridgeFoster : fosterTest 4 bridgeH bridgeV 195912 := by unfold fosterTest; decide +kernel
def bridgeCoeff0 : Rows := [
  [1, 0, 0, 0],
  [0, 1, 0, 0],
  [0, 0, 1, 0],
  [0, 0, 0, 1]]
def bridgeCoeff1 : Rows := [
  [216, 12, 66, 42],
  [12, 306, 18, 0],
  [66, 18, 222, 30],
  [42, 0, 30, 264]]
def bridgeCoeff2 : Rows := [
  [12564, 3420, 8208, 8028],
  [3420, 23508, 4248, 1044],
  [8208, 4248, 12492, 7272],
  [8028, 1044, 7272, 15876]]
def bridgeCoeff3 : Rows := [
  [195912, 195912, 195912, 195912],
  [195912, 195912, 195912, 195912],
  [195912, 195912, 195912, 195912],
  [195912, 195912, 195912, 195912]]
theorem bridgeRecurrence :
    (recurrence 4 bridgeH bridgeCoeff0 bridgeCoeff1 1 336 &&
     recurrence 4 bridgeH bridgeCoeff1 bridgeCoeff2 2 32220 &&
     recurrence 4 bridgeH bridgeCoeff2 bridgeCoeff3 3 783648 &&
     recurrence 4 bridgeH bridgeCoeff3 [] 4 0) = true := by decide +kernel
def bridgeSeries := [bridgeCoeff0, bridgeCoeff1, bridgeCoeff2, bridgeCoeff3]
theorem bridgeProbe1_7 : probe 4 bridgeH bridgeSeries 1 7 = true := by decide +kernel
theorem bridgeProbe1_2 : probe 4 bridgeH bridgeSeries 1 2 = true := by decide +kernel
theorem bridgeProbe2_1 : probe 4 bridgeH bridgeSeries 2 1 = true := by decide +kernel
theorem bridgeProbe5_3 : probe 4 bridgeH bridgeSeries 5 3 = true := by decide +kernel

-- complete_K4
def completeH : Rows := [
  [24, -3, -9, -12],
  [-3, 36, -15, -18],
  [-9, -15, 45, -21],
  [-12, -18, -21, 51]]
def completeV : Rows := [
  [0, 1854, 1512, 1395, 0, 0, 369, 270, 0, 711, 0, 369, 0, 729, 486, 0],
  [0, 0, 369, 270, 1854, 0, 1080, 999, 1143, 0, 0, 387, 1125, 0, 468, 0],
  [0, 711, 0, 369, 1143, 0, 0, 387, 1512, 1080, 0, 855, 1026, 612, 0, 0],
  [0, 729, 486, 0, 1125, 0, 468, 0, 1026, 612, 0, 0, 1395, 999, 855, 0]]
theorem completeKron : boundaryTest 4 completeH completeV 29349 = true := by decide +kernel
theorem completeFoster : fosterTest 4 completeH completeV 29349 := by unfold fosterTest; decide +kernel
def completeCoeff0 : Rows := [
  [1, 0, 0, 0],
  [0, 1, 0, 0],
  [0, 0, 1, 0],
  [0, 0, 0, 1]]
def completeCoeff1 : Rows := [
  [132, 3, 9, 12],
  [3, 120, 15, 18],
  [9, 15, 111, 21],
  [12, 18, 21, 105]]
def completeCoeff2 : Rows := [
  [4761, 639, 1080, 1215],
  [639, 3933, 1530, 1593],
  [1080, 1530, 3447, 1638],
  [1215, 1593, 1638, 3249]]
def completeCoeff3 : Rows := [
  [29349, 29349, 29349, 29349],
  [29349, 29349, 29349, 29349],
  [29349, 29349, 29349, 29349],
  [29349, 29349, 29349, 29349]]
theorem completeRecurrence :
    (recurrence 4 completeH completeCoeff0 completeCoeff1 1 156 &&
     recurrence 4 completeH completeCoeff1 completeCoeff2 2 7695 &&
     recurrence 4 completeH completeCoeff2 completeCoeff3 3 117396 &&
     recurrence 4 completeH completeCoeff3 [] 4 0) = true := by decide +kernel
def completeSeries := [completeCoeff0, completeCoeff1, completeCoeff2, completeCoeff3]
theorem completeProbe1_7 : probe 4 completeH completeSeries 1 7 = true := by decide +kernel
theorem completeProbe1_2 : probe 4 completeH completeSeries 1 2 = true := by decide +kernel
theorem completeProbe2_1 : probe 4 completeH completeSeries 2 1 = true := by decide +kernel
theorem completeProbe5_3 : probe 4 completeH completeSeries 5 3 = true := by decide +kernel

-- wheel_W5
def wheelH : Rows := [
  [102, -12, -18, -30, -42],
  [-12, 87, -66, 0, -9],
  [-18, -66, 162, -78, 0],
  [-30, 0, -78, 111, -3],
  [-42, -9, 0, -3, 54]]
def wheelV : Rows := [
  [0, 641034, 511704, 512730, 551610, 0, 0, 114588, 230364, 429084, 0, 243918, 0, 150822, 465318, 0, 358668, 149796, 0, 476064, 0, 518508, 425412, 437184, 0],
  [0, 0, 114588, 230364, 429084, 641034, 0, 358506, 589032, 947592, 397116, 0, 0, 265572, 739908, 282366, 0, 35046, 0, 635904, 122526, 0, 150822, 277344, 0],
  [0, 243918, 0, 150822, 465318, 397116, 0, 0, 265572, 739908, 511704, 358506, 0, 300618, 890730, 361908, 323460, 0, 0, 751680, 86292, 207684, 0, 161568, 0],
  [0, 358668, 149796, 0, 476064, 282366, 0, 35046, 0, 635904, 361908, 323460, 0, 0, 751680, 512730, 589032, 300618, 0, 913248, 75546, 311688, 139050, 0, 0],
  [0, 518508, 425412, 437184, 0, 122526, 0, 150822, 277344, 0, 86292, 207684, 0, 161568, 0, 75546, 311688, 139050, 0, 0, 551610, 947592, 890730, 913248, 0]]
theorem wheelKron : boundaryTest 5 wheelH wheelV 28457568 = true := by decide +kernel
theorem wheelFoster : fosterTest 5 wheelH wheelV 28457568 := by unfold fosterTest; decide +kernel
def wheelCoeff0 : Rows := [
  [1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0],
  [0, 0, 0, 0, 1]]
def wheelCoeff1 : Rows := [
  [414, 12, 18, 30, 42],
  [12, 429, 66, 0, 9],
  [18, 66, 354, 78, 0],
  [30, 0, 78, 405, 3],
  [42, 9, 0, 3, 462]]
def wheelCoeff2 : Rows := [
  [50643, 5490, 7668, 10620, 15318],
  [5490, 56997, 17838, 5535, 3879],
  [7668, 17838, 43155, 19494, 1584],
  [10620, 5535, 19494, 51777, 2313],
  [15318, 3879, 1584, 2313, 66645]]
def wheelCoeff3 : Rows := [
  [2217078, 774036, 860058, 984528, 1381104],
  [774036, 2536164, 1402596, 953316, 550692],
  [860058, 1402596, 2061558, 1437048, 455544],
  [984528, 953316, 1437048, 2315628, 526284],
  [1381104, 550692, 455544, 526284, 3303180]]
def wheelCoeff4 : Rows := [
  [28457568, 28457568, 28457568, 28457568, 28457568],
  [28457568, 28457568, 28457568, 28457568, 28457568],
  [28457568, 28457568, 28457568, 28457568, 28457568],
  [28457568, 28457568, 28457568, 28457568, 28457568],
  [28457568, 28457568, 28457568, 28457568, 28457568]]
theorem wheelRecurrence :
    (recurrence 5 wheelH wheelCoeff0 wheelCoeff1 1 516 &&
     recurrence 5 wheelH wheelCoeff1 wheelCoeff2 2 89739 &&
     recurrence 5 wheelH wheelCoeff2 wheelCoeff3 3 6216804 &&
     recurrence 5 wheelH wheelCoeff3 wheelCoeff4 4 142287840 &&
     recurrence 5 wheelH wheelCoeff4 [] 5 0) = true := by decide +kernel
def wheelSeries := [wheelCoeff0, wheelCoeff1, wheelCoeff2, wheelCoeff3, wheelCoeff4]
theorem wheelProbe1_7 : probe 5 wheelH wheelSeries 1 7 = true := by decide +kernel
theorem wheelProbe1_2 : probe 5 wheelH wheelSeries 1 2 = true := by decide +kernel
theorem wheelProbe2_1 : probe 5 wheelH wheelSeries 2 1 = true := by decide +kernel
theorem wheelProbe5_3 : probe 5 wheelH wheelSeries 5 3 = true := by decide +kernel

-- triangular_prism
def prismH : Rows := [
  [45, -12, -30, -3, 0, 0],
  [-12, 39, -18, 0, -9, 0],
  [-30, -18, 63, 0, 0, -15],
  [-3, 0, 0, 123, -42, -78],
  [0, -9, 0, -42, 117, -66],
  [0, 0, -15, -78, -66, 159]]
def prismV : Rows := [
  [0, 17800560, 11686842, 28248264, 27658584, 26305722, 0, 0, 4251042, 18415512, 17192088, 16436034, 0, 10364760, 0, 19466892, 18810468, 17222544, 0, 7967808, 2905470, 0, 2612736, 1223262, 0, 7334064, 2838726, 3202416, 0, 1703430, 0, 7930872, 2603664, 3165804, 3056292, 0],
  [0, 0, 4251042, 18415512, 17192088, 16436034, 17800560, 0, 14615802, 26383320, 24526152, 24366906, 7435800, 0, 0, 17069940, 15779772, 14788656, 9832752, 0, 5302422, 0, 1978992, 1186326, 10466496, 0, 5869422, 3836160, 0, 2300238, 9869688, 0, 5037552, 3202740, 2459484, 0],
  [0, 10364760, 0, 19466892, 18810468, 17222544, 7435800, 0, 0, 17069940, 15779772, 14788656, 11686842, 14615802, 0, 22372362, 21649194, 19826208, 8781372, 9313380, 0, 0, 2545992, 921456, 8848116, 8746380, 0, 3269160, 0, 1468368, 9083178, 9578250, 0, 3467610, 3291354, 0],
  [0, 7967808, 2905470, 0, 2612736, 1223262, 9832752, 0, 5302422, 0, 1978992, 1186326, 8781372, 9313380, 0, 0, 2545992, 921456, 28248264, 26383320, 22372362, 0, 5815152, 4389066, 25045848, 22547160, 19103202, 0, 0, 1666818, 25082460, 23180580, 18904752, 0, 3092904, 0],
  [0, 7334064, 2838726, 3202416, 0, 1703430, 10466496, 0, 5869422, 3836160, 0, 2300238, 8848116, 8746380, 0, 3269160, 0, 1468368, 25045848, 22547160, 19103202, 0, 0, 1666818, 27658584, 24526152, 21649194, 5815152, 0, 4759722, 24602292, 22066668, 18357840, 2722248, 0, 0],
  [0, 7930872, 2603664, 3165804, 3056292, 0, 9869688, 0, 5037552, 3202740, 2459484, 0, 9083178, 9578250, 0, 3467610, 3291354, 0, 25082460, 23180580, 18904752, 0, 3092904, 0, 24602292, 22066668, 18357840, 2722248, 0, 0, 26305722, 24366906, 19826208, 4389066, 4759722, 0]]
theorem prismKron : boundaryTest 6 prismH prismV 466178976 = true := by decide +kernel
theorem prismFoster : fosterTest 6 prismH prismV 466178976 := by unfold fosterTest; decide +kernel
def prismCoeff0 : Rows := [
  [1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1]]
def prismCoeff1 : Rows := [
  [501, 12, 30, 3, 0, 0],
  [12, 507, 18, 0, 9, 0],
  [30, 18, 483, 0, 0, 15],
  [3, 0, 0, 423, 42, 78],
  [0, 9, 0, 42, 429, 66],
  [0, 0, 15, 78, 66, 387]]
def prismCoeff2 : Rows := [
  [82872, 6084, 13356, 1134, 234, 684],
  [6084, 85140, 8352, 414, 3510, 864],
  [13356, 8352, 75384, 1260, 1152, 4860],
  [1134, 414, 1260, 60192, 18000, 23364],
  [234, 3510, 1152, 18000, 60372, 21096],
  [684, 864, 4860, 23364, 21096, 53496]]
def prismCoeff3 : Rows := [
  [5203386, 999702, 1764504, 172314, 120150, 195480],
  [999702, 5390010, 1201824, 182142, 430002, 251856],
  [1764504, 1201824, 4330260, 312552, 314064, 532332],
  [172314, 182142, 312552, 3633714, 1967814, 2187000],
  [120150, 430002, 314064, 1967814, 3571938, 2051568],
  [195480, 251856, 532332, 2187000, 2051568, 3237300]]
def prismCoeff4 : Rows := [
  [111699972, 56294676, 65864664, 14709276, 15078636, 16756632],
  [56294676, 107692740, 55074168, 18300492, 22472316, 20569464],
  [65864664, 55074168, 90150408, 21562200, 22332024, 25420392],
  [14709276, 18300492, 21562200, 87208164, 68363028, 70260696],
  [15078636, 22472316, 22332024, 68363028, 84408804, 67749048],
  [16756632, 20569464, 25420392, 70260696, 67749048, 79647624]]
def prismCoeff5 : Rows := [
  [466178976, 466178976, 466178976, 466178976, 466178976, 466178976],
  [466178976, 466178976, 466178976, 466178976, 466178976, 466178976],
  [466178976, 466178976, 466178976, 466178976, 466178976, 466178976],
  [466178976, 466178976, 466178976, 466178976, 466178976, 466178976],
  [466178976, 466178976, 466178976, 466178976, 466178976, 466178976],
  [466178976, 466178976, 466178976, 466178976, 466178976, 466178976]]
theorem prismRecurrence :
    (recurrence 6 prismH prismCoeff0 prismCoeff1 1 546 &&
     recurrence 6 prismH prismCoeff1 prismCoeff2 2 104364 &&
     recurrence 6 prismH prismCoeff2 prismCoeff3 3 8455536 &&
     recurrence 6 prismH prismCoeff3 prismCoeff4 4 280403856 &&
     recurrence 6 prismH prismCoeff4 prismCoeff5 5 2797073856 &&
     recurrence 6 prismH prismCoeff5 [] 6 0) = true := by decide +kernel
def prismSeries := [prismCoeff0, prismCoeff1, prismCoeff2, prismCoeff3, prismCoeff4, prismCoeff5]
theorem prismProbe1_7 : probe 6 prismH prismSeries 1 7 = true := by decide +kernel
theorem prismProbe1_2 : probe 6 prismH prismSeries 1 2 = true := by decide +kernel
theorem prismProbe2_1 : probe 6 prismH prismSeries 2 1 = true := by decide +kernel
theorem prismProbe5_3 : probe 6 prismH prismSeries 5 3 = true := by decide +kernel

-- two_shell_ladder
def ladderH : Rows := [
  [120, -12, 0, -42, -66, 0],
  [-12, 34, -18, 0, -4, 0],
  [0, -18, 126, -30, 0, -78],
  [-42, 0, -30, 72, 0, 0],
  [-66, -4, 0, 0, 73, -3],
  [0, 0, -78, 0, -3, 81]]
def ladderV : Rows := [
  [0, 16269984, 14359680, 8179704, 5722488, 18449208, 0, 0, 6640704, 4963464, 4523688, 10971720, 0, 8551008, 0, 2196504, 4729752, 4584600, 0, 13053744, 8376480, 0, 5308848, 12672288, 0, 15071184, 13366944, 7766064, 0, 17281296, 0, 8792496, 495072, 2402784, 4554576, 0],
  [0, 0, 6640704, 4963464, 4523688, 10971720, 16269984, 0, 15191712, 18017208, 19594872, 19764216, 7718976, 0, 0, 6699240, 11249928, 4826088, 3216240, 0, 3873744, 0, 7326288, 8411040, 1198800, 0, 6846768, 5748624, 0, 11002608, 7477488, 0, 253584, 6664032, 10833264, 0],
  [0, 8551008, 0, 2196504, 4729752, 4584600, 7718976, 0, 0, 6699240, 11249928, 4826088, 14359680, 15191712, 0, 10572984, 18096696, 5079672, 5983200, 11317968, 0, 0, 10299312, 4790880, 992736, 8344944, 0, 2775600, 0, 4409424, 13864608, 14938128, 0, 10284192, 17426448, 0],
  [0, 13053744, 8376480, 0, 5308848, 12672288, 3216240, 0, 3873744, 0, 7326288, 8411040, 5983200, 11317968, 0, 0, 10299312, 4790880, 8179704, 18017208, 10572984, 0, 13074912, 15075072, 413640, 12268584, 7797384, 0, 0, 11918016, 5776920, 11353176, 288792, 0, 9917856, 0],
  [0, 15071184, 13366944, 7766064, 0, 17281296, 1198800, 0, 6846768, 5748624, 0, 11002608, 992736, 8344944, 0, 2775600, 0, 4409424, 413640, 12268584, 7797384, 0, 0, 11918016, 5722488, 19594872, 18096696, 13074912, 0, 21835872, 1167912, 8761608, 670248, 3157056, 0, 0],
  [0, 8792496, 495072, 2402784, 4554576, 0, 7477488, 0, 253584, 6664032, 10833264, 0, 13864608, 14938128, 0, 10284192, 17426448, 0, 5776920, 11353176, 288792, 0, 9917856, 0, 1167912, 8761608, 670248, 3157056, 0, 0, 18449208, 19764216, 5079672, 15075072, 21835872, 0]]
theorem ladderKron : boundaryTest 6 ladderH ladderV 409442688 = true := by decide +kernel
theorem ladderFoster : fosterTest 6 ladderH ladderV 409442688 := by unfold fosterTest; decide +kernel
def ladderCoeff0 : Rows := [
  [1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1]]
def ladderCoeff1 : Rows := [
  [386, 12, 0, 42, 66, 0],
  [12, 472, 18, 0, 4, 0],
  [0, 18, 380, 30, 0, 78],
  [42, 0, 30, 434, 0, 0],
  [66, 4, 0, 0, 433, 3],
  [0, 0, 78, 0, 3, 425]]
def ladderCoeff2 : Rows := [
  [50112, 4488, 1476, 13188, 20706, 198],
  [4488, 74604, 6228, 1044, 2388, 1416],
  [1476, 6228, 49596, 9240, 306, 23322],
  [13188, 1044, 9240, 61584, 2772, 2340],
  [20706, 2388, 306, 2772, 62940, 1056],
  [198, 1416, 23322, 2340, 1056, 61836]]
def ladderCoeff3 : Rows := [
  [2776068, 558144, 305892, 1199448, 1814400, 161208],
  [558144, 4454136, 699912, 300168, 424548, 378252],
  [305892, 699912, 2774484, 884592, 169956, 1980324],
  [1199448, 300168, 884592, 3212208, 679248, 539496],
  [1814400, 424548, 169956, 679248, 3599856, 127152],
  [161208, 378252, 1980324, 539496, 127152, 3628728]]
def ladderCoeff4 : Rows := [
  [62981064, 27099576, 20061864, 39411360, 53485488, 16244928],
  [27099576, 88837992, 30494232, 22827312, 24796800, 25228368],
  [20061864, 30494232, 63300744, 32391360, 16522704, 56513376],
  [39411360, 22827312, 32391360, 64919880, 32397624, 27336744],
  [53485488, 24796800, 16522704, 32397624, 78324840, 13756824],
  [16244928, 25228368, 56513376, 27336744, 13756824, 80204040]]
def ladderCoeff5 : Rows := [
  [409442688, 409442688, 409442688, 409442688, 409442688, 409442688],
  [409442688, 409442688, 409442688, 409442688, 409442688, 409442688],
  [409442688, 409442688, 409442688, 409442688, 409442688, 409442688],
  [409442688, 409442688, 409442688, 409442688, 409442688, 409442688],
  [409442688, 409442688, 409442688, 409442688, 409442688, 409442688],
  [409442688, 409442688, 409442688, 409442688, 409442688, 409442688]]
theorem ladderRecurrence :
    (recurrence 6 ladderH ladderCoeff0 ladderCoeff1 1 506 &&
     recurrence 6 ladderH ladderCoeff1 ladderCoeff2 2 90168 &&
     recurrence 6 ladderH ladderCoeff2 ladderCoeff3 3 6815160 &&
     recurrence 6 ladderH ladderCoeff3 ladderCoeff4 4 219284280 &&
     recurrence 6 ladderH ladderCoeff4 ladderCoeff5 5 2456656128 &&
     recurrence 6 ladderH ladderCoeff5 [] 6 0) = true := by decide +kernel
def ladderSeries := [ladderCoeff0, ladderCoeff1, ladderCoeff2, ladderCoeff3, ladderCoeff4, ladderCoeff5]
theorem ladderProbe1_7 : probe 6 ladderH ladderSeries 1 7 = true := by decide +kernel
theorem ladderProbe1_2 : probe 6 ladderH ladderSeries 1 2 = true := by decide +kernel
theorem ladderProbe2_1 : probe 6 ladderH ladderSeries 2 1 = true := by decide +kernel
theorem ladderProbe5_3 : probe 6 ladderH ladderSeries 5 3 = true := by decide +kernel
end Network
