/-!
# The twelve-day patterns and the finite check

A pattern is a set of residues modulo 12, written as the number whose binary digits are the residues.
`table c` lists the patterns of class `c`, that is, all rotations of the lists in Section 5 of the
paper. The classes 2, ..., 7 stand for the periods with the same number, class 8 for the periods 8 to
12 and class 13 for all larger periods.
-/
namespace PolyDensity

def table : Nat → List Nat
  | 2 => [1371, 1389, 1461, 1707, 1749, 2733, 2742, 2778, 2901, 2922, 3414, 3498, 1365, 2730]
  | 3 => [585, 1170, 2340, 613, 659, 809, 1177, 1226, 1318, 1618, 2354, 2377, 2452, 2636, 3236]
  | 4 => [329, 553, 581, 658, 1106, 1162, 1169, 1316, 2212, 2324, 2338, 2632, 293, 586, 593, 649,
    1097, 1172, 1186, 1298, 2194, 2344, 2372, 2596, 273, 546, 1092, 2184]
  | 5 => [137, 274, 289, 529, 548, 578, 1058, 1096, 1156, 2116, 2192, 2312, 133, 161, 266, 322,
    532, 644, 1057, 1064, 1288, 2114, 2128, 2576, 273, 546, 1092, 2184]
  | 6 => [65, 130, 260, 520, 1040, 2080, 133, 161, 266, 322, 532, 644, 1057, 1064, 1288, 2114,
    2128, 2576]
  | 7 => [65, 130, 260, 520, 1040, 2080, 33, 66, 129, 132, 258, 264, 516, 528, 1032, 1056, 2064,
    2112]
  | 8 => [65, 130, 260, 520, 1040, 2080, 17, 34, 68, 136, 257, 272, 514, 544, 1028, 1088, 2056,
    2176]
  | _ => [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]

/-- 420 times a lower bound for the reciprocals of the periods in the class. -/
def weight : Nat → Nat
  | 2 => 210 | 3 => 140 | 4 => 105 | 5 => 84 | 6 => 70 | 7 => 60 | 8 => 35 | _ => 0

/-- Every pattern of the first class extends to disjoint patterns of the other two. -/
def ext (p q r : Nat) : Bool :=
  (table p).all fun x => (table q).any fun y =>
    x &&& y == 0 && (table r).any fun z => x &&& z == 0 && y &&& z == 0

def classes : List Nat := [2, 3, 4, 5, 6, 7, 8, 13]

/-- The check for the first class `p`, all second classes `q` and all third classes `r ≥ q`. -/
def extAll (p : Nat) : Bool :=
  classes.all fun q => classes.all fun r =>
    decide (r < q) || !(decide (weight p + weight q + weight r < 350)) || ext p q r

theorem extAll_true : ∀ p, p ∈ classes → extAll p = true := by decide +kernel

theorem windows_true : (classes.all fun p => (table p).all fun x => (List.range 12).all fun t =>
    (List.range (min p 12)).any fun i => x.testBit ((t + i) % 12)) = true := by decide +kernel

end PolyDensity
