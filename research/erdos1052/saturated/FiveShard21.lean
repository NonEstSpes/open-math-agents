import FiveShard20
namespace Five
open Search243
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def piece2100 : Cert := (.jump 9343 [5] (.split (.jump 15583 [3,5,11,13,37,73] (.split (.jump 16381 [5] piece2081) (.jump 16381 [5] (.split (.jump 18371 [3] (.split .cap (.jump 19751 [5] piece2083))) piece2085)))) (.jump 15583 [3,5,11,13,37,73] (.split piece2092 (.jump 16381 [5] piece2099)))))
theorem checked2100 : check [8191,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 8192 piece2100 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2081) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2083))) checked2085)))) (checkJump (by decide +kernel) (checkSplit checked2092 (checkJump (by decide +kernel) checked2099)))))

def piece2101 : Cert := (.jump 39503 [3,5,7,37] (.split (.jump 48991 [] (.split .cap (.jump 97983 [3,7,41] .under))) (.jump 48767 [] (.split (.jump 48991 [] (.split .cap (.jump 97983 [3,41] .under))) (.jump 48991 [] (.split .cap (.jump 93497 [3,7,23,29,41,43] .under)))))))
theorem checked2101 : check [15583,9343,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 19752 piece2101 = true :=
  (by decide +kernel)

def piece2102 : Cert := (.split (.jump 18371 [3,5] (.split .cap (.jump 19751 [5] (.split (.jump 39503 [3,5,7] (.jump 48991 [] (.split .cap (.jump 97983 [3,7,41,199] .under)))) piece2101)))) (.jump 18371 [3,5] (.split .cap (.jump 19751 [5] (.split (.jump 39503 [3,7] (.jump 48991 [] .under)) (.jump 39503 [3,5,7,37] (.split (.jump 48991 [] .under) (.jump 46751 [] .under))))))))
theorem checked2102 : check [9343,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece2102 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked2101)))) (by decide +kernel))

def piece2103 : Cert := (.split (.jump 19751 [] (.split (.jump 39503 [3,5,7,11] (.jump 48991 [] .under)) (.jump 39503 [3,5,7,11] (.split .under (.jump 48991 [] .under))))) (.jump 19751 [3] (.split (.jump 39503 [3,5,7] (.jump 48991 [] .under)) (.jump 28031 [3,5,37] (.split (.jump 48991 [3,5,7] .under) (.jump 39503 [3,5,7] (.split .under (.jump 48767 [] .under))))))))
theorem checked2103 : check [15583,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 18541 piece2103 = true :=
  (by decide +kernel)

def piece2104 : Cert := (.split .cap (.jump 18541 [] (.split (.jump 19751 [] (.split (.jump 39503 [3,7,11] .under) (.jump 39503 [3,5,7,11] .under))) (.jump 19751 [3] (.split (.jump 39503 [3,5,7] .under) (.jump 28031 [3,5,37] (.split (.jump 48991 [3,7] .under) (.jump 39503 [3,5,7] .under))))))))
theorem checked2104 : check [1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 18371 piece2104 = true :=
  (by decide +kernel)

def piece2105 : Cert := (.split (.jump 8191 [3,29] piece2075) (.jump 8191 [3,7,29] (.split piece2100 (.jump 9343 [5] (.split (.jump 15583 [3,5,11,13,37,73] piece2102) (.jump 15583 [3,5,11,13,37,73] (.split (.jump 18371 [3,5] (.split .cap (.jump 18541 [] piece2103))) (.jump 18371 [3,5] piece2104))))))))
theorem checked2105 : check [1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 6143 piece2105 = true :=
  (checkSplit (checkJump (by decide +kernel) checked2075) (checkJump (by decide +kernel) (checkSplit checked2100 (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2102) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2103))) (checkJump (by decide +kernel) checked2104))))))))

def piece2106 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split piece1871 (.jump 15583 [3,37] piece1924))) (.jump 9343 [] (.split (.jump 15583 [3,37] piece1925) (.jump 15583 [3,37] piece1926))))) (.jump 5843 [] (.split (.jump 8191 [3,29] (.split (.jump 9343 [] (.split (.jump 16381 [3,5,37] piece1954) (.jump 16381 [3,5,37] (.split (.jump 18541 [3] piece1962) (.jump 18541 [3] piece1966))))) (.jump 9343 [] piece1968))) (.jump 6143 [3,5] piece2105))))
theorem checked2106 : check [1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4937 piece2106 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit checked1871 (checkJump (by decide +kernel) checked1924))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1925) (checkJump (by decide +kernel) checked1926))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1954) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1962) (checkJump (by decide +kernel) checked1966))))) (checkJump (by decide +kernel) checked1968))) (checkJump (by decide +kernel) checked2105))))

def piece2107 : Cert := (.split (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 37083 [5,7,11,127,181] .under) (.jump 37083 [3,5,7,127,181] .under))) (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11,127] .under) (.jump 37083 [3,5,7,127] .under))))) (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 37083 [3,7,11,127,181] .under) (.jump 37083 [3,7,127,181] .under))) (.jump 18541 [3] (.split (.jump 37083 [3,7,11,127] .under) (.jump 37083 [3,7,127] .under))))))
theorem checked2107 : check [8191,4937,823,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece2107 = true :=
  (by decide +kernel)

def piece2108 : Cert := (.split (.jump 9343 [] (.split (.jump 15583 [3] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,127,181] .under) (.jump 32763 [3,5,7,127] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,7,127,181] .under) (.jump 32763 [3,5,7,127] .under))))) (.jump 15583 [3] piece2107))) (.jump 9343 [] (.split (.jump 15583 [3] (.split (.jump 31167 [3,5,7,127] .under) (.jump 31167 [3,5,7,127] .under))) (.jump 15583 [3] .under))))
theorem checked2108 : check [4937,823,487,383,127,103,73,61,37,31,19,13,7,5] 8191 piece2108 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2107))) (by decide +kernel))

def piece2109 : Cert := (.split (.jump 16381 [3,5] (.split (.jump 23371 [3,5] (.split (.jump 46743 [3,5,7,43,127,181] .under) (.jump 46743 [3,5,7,127,181] .under))) (.jump 23371 [3,5] .under))) (.jump 16381 [3,5] (.split (.jump 18541 [3] (.split (.jump 23371 [] .under) (.jump 23371 [3] .under))) (.jump 18541 [3] (.split .under (.jump 23371 [3] .under))))))
theorem checked2109 : check [8191,5843,823,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece2109 = true :=
  (by decide +kernel)

def piece2110 : Cert := (.split (.jump 16381 [5] (.split (.jump 24571 [3,5,127] (.split (.jump 49143 [3,5,7,157,181] .under) (.jump 49143 [3,5,7,181] .under))) (.jump 24571 [3,5,127] (.split (.jump 49143 [3,5,7,157] .under) (.jump 49143 [3,5,7] .under))))) (.jump 16381 [5] (.split (.jump 24571 [3,5,127] (.split (.jump 49143 [3,5,7,157,181] .under) (.jump 49143 [3,5,7,181] .under))) (.jump 24571 [3,5,127] (.split (.jump 49143 [3,5,7,157] .under) (.jump 49143 [3,5,7] .under))))))
theorem checked2110 : check [9343,8191,6143,823,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece2110 = true :=
  (by decide +kernel)

def piece2111 : Cert := (.split (.jump 18541 [3] (.split (.jump 24571 [127] (.split (.jump 49143 [3,5,7,11,157,181] .under) (.jump 49143 [3,5,7,11,181] .under))) (.jump 24571 [3,127] (.split (.jump 49143 [3,5,7,157,181] .under) (.jump 49143 [3,5,7,181] .under))))) (.jump 18541 [3] (.split (.jump 24571 [127] .under) (.jump 24571 [3,127] .under))))
theorem checked2111 : check [15583,8191,6143,823,487,383,127,103,73,61,37,31,19,13,7,5] 16381 piece2111 = true :=
  (by decide +kernel)

def piece2112 : Cert := (.split (.jump 15583 [3] piece2110) (.jump 15583 [3] (.split (.jump 16381 [5] piece2111) (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 24571 [127] .under) (.jump 24571 [3,127] .under))) (.jump 18541 [3] (.split (.jump 24571 [127] .under) (.jump 24571 [3,127] .under))))))))
theorem checked2112 : check [8191,6143,823,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece2112 = true :=
  (checkSplit (checkJump (by decide +kernel) checked2110) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2111) (by decide +kernel))))

def piece2113 : Cert := (.split (.jump 16381 [5] (.split (.jump 19751 [3,5,31] (.split (.jump 39503 [3,5,7,127,181] .under) (.jump 36767 [3,5,7,37,127,181] .under))) (.jump 19751 [3,5,31] (.split (.jump 39503 [3,5,7,127] .under) (.jump 36767 [3,5,7,37,127] .under))))) (.jump 16381 [5] (.split (.jump 19751 [3,5,31] (.split (.jump 39503 [3,7,127,181] .under) (.jump 36767 [3,5,7,37,127,181] .under))) (.jump 19751 [3,5,31] (.split .under (.jump 36767 [3,5,7,37,127] .under))))))
theorem checked2113 : check [9343,8191,823,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece2113 = true :=
  (by decide +kernel)

def piece2114 : Cert := (.split (.jump 18541 [3,31] (.split (.jump 19751 [] (.split .under (.jump 36767 [5,7,127,181] .under))) (.jump 19751 [3] (.split (.jump 39503 [3,5,7,127,181] .under) (.jump 28031 [5,37,127] .under))))) (.jump 18541 [3,31] (.split .under (.jump 19751 [3] .under))))
theorem checked2114 : check [15583,8191,823,487,383,127,103,73,61,37,31,19,13,7,5] 16381 piece2114 = true :=
  (by decide +kernel)

def piece2115 : Cert := (.split (.jump 9343 [7] (.split (.jump 15583 [3,5,11,13,73] piece2113) (.jump 15583 [3,5,11,13,73] (.split (.jump 16381 [5] piece2114) (.jump 16381 [5] (.split (.jump 18541 [3,31] (.split .under (.jump 19751 [3] .under))) (.jump 18541 [3,31] .under))))))) (.jump 9343 [7] (.split (.jump 15583 [3,5,11,13,73] (.split (.jump 19751 [3,5,31] .under) (.jump 19751 [3,5,31] .under))) (.jump 15583 [3,5,11,13,73] .under))))
theorem checked2115 : check [823,487,383,127,103,73,61,37,31,19,13,7,5] 8191 piece2115 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2113) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2114) (by decide +kernel))))) (by decide +kernel))

def piece2116 : Cert := (.split (.jump 8191 [3,29] (.split (.jump 9343 [] piece2112) (.jump 9343 [] (.split (.jump 15583 [3] (.split (.jump 24571 [3,5,127] .under) (.jump 24571 [3,5,127] .under))) (.jump 15583 [3] (.split (.jump 18541 [3,5] .under) (.jump 18541 [3,5] .under))))))) (.jump 8191 [3,7,29] piece2115))
theorem checked2116 : check [823,487,383,127,103,73,61,37,31,19,13,7,5] 6143 piece2116 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2112) (by decide +kernel))) (checkJump (by decide +kernel) checked2115))

def piece2117 : Cert := (.jump 4595 [3,5,11,17,23,31,37] (.jump 4937 [3,5] (.split (.jump 8191 [3,11] piece2108) (.jump 5843 [] (.split (.jump 8191 [3,11,29] (.split (.jump 9343 [] piece2109) (.jump 9343 [] (.split (.jump 18687 [3,5] .under) (.jump 18541 [3,5] .under))))) (.jump 6143 [5,11] piece2116))))))
theorem checked2117 : check [823,487,383,127,103,73,61,37,31,19,13,7,5] 2298 piece2117 = true :=
  (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2108) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2109) (by decide +kernel))) (checkJump (by decide +kernel) checked2116))))))

def piece2118 : Cert := (.split (.jump 1531 [] (.split .over (.jump 3063 [3,5,23] (.jump 6091 [3,5] (.split (.jump 8191 [3,11,29] piece1860) (.jump 8191 [3,11,29] piece1864)))))) (.jump 1531 [] (.split (.jump 3061 [3,5,11,17,23] (.split .cap (.jump 4937 [3,5,17,31,37] piece2106))) (.jump 2297 [3,5,17,23] (.split .cap piece2117)))))
theorem checked2118 : check [823,487,383,127,103,73,61,37,31,19,13,7,5] 1523 piece2118 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1860) (checkJump (by decide +kernel) checked1864)))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2106))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked2117)))))

def piece2119 : Cert := (.split (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,181] (.jump 48991 [3,7] .under)) (.jump 32763 [3,5] (.jump 48991 [3,7] .under)))) (.jump 16381 [] (.split (.jump 32763 [3,5,181] (.jump 48991 [3,7] .under)) (.jump 32763 [3,5] .under))))) (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))))))
theorem checked2119 : check [9343,8191,6091,1531,1523,487,383,127,103,73,61,37,31,19,13,7,5] 13183 piece2119 = true :=
  (by decide +kernel)

def piece2120 : Cert := (.split (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))))) (.jump 15583 [11] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [] (.split (.jump 32763 [3,181] .under) (.jump 32763 [3] .under))))))
theorem checked2120 : check [8191,6091,1531,1523,487,383,127,103,73,61,37,31,19,13,7,5] 13183 piece2120 = true :=
  (by decide +kernel)

def piece2121 : Cert := (.split (.jump 13183 [13,37] (.split (.jump 15583 [] (.split (.jump 31167 [3,5] .under) (.jump 31167 [3,5] .under))) (.jump 15583 [] (.split (.jump 31167 [3,5] .under) (.jump 31167 [3,5] .under))))) (.jump 13183 [13,37] (.split (.jump 15583 [] (.split (.jump 31167 [3,5] .under) (.jump 31167 [3,5] .under))) (.jump 15583 [11] (.split (.jump 31167 [3,5] .under) (.jump 31167 [3] .under))))))
theorem checked2121 : check [6091,1531,1523,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece2121 = true :=
  (by decide +kernel)

def piece2122 : Cert := (.split (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))))) (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))))))
theorem checked2122 : check [9343,8191,1531,1523,487,383,127,103,73,61,37,31,19,13,7,5] 13183 piece2122 = true :=
  (by decide +kernel)

def piece2123 : Cert := (.split (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))))) (.jump 15583 [11] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [] (.split (.jump 32763 [3,7,181] .under) (.jump 32763 [3,7] .under))))))
theorem checked2123 : check [8191,1531,1523,487,383,127,103,73,61,37,31,19,13,7,5] 13183 piece2123 = true :=
  (by decide +kernel)

def piece2124 : Cert := (.split (.jump 9343 [] (.split (.jump 13183 [3,37] piece2122) (.jump 13183 [3,37] piece2123))) (.jump 9343 [] (.split (.jump 13183 [3,37] (.split (.jump 15583 [] (.split (.jump 31167 [3,5,7] .under) (.jump 31167 [3,5,7] .under))) (.jump 15583 [] .under))) (.jump 13183 [3,37] (.split (.jump 15583 [] .under) (.jump 15583 [11] .under))))))
theorem checked2124 : check [1531,1523,487,383,127,103,73,61,37,31,19,13,7,5] 8191 piece2124 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2122) (checkJump (by decide +kernel) checked2123))) (by decide +kernel))

def piece2125 : Cert := (.split (.jump 8191 [3,11] (.split (.jump 9343 [] (.split (.jump 13183 [3,13] .under) (.jump 13183 [3,13] .under))) (.jump 9343 [] (.split (.jump 13183 [3,13] .under) (.jump 13183 [3,13] .under))))) (.jump 8191 [3,11] (.split (.jump 9343 [] (.split (.jump 13183 [3] .under) (.jump 13183 [3] .under))) (.jump 9343 [] .under))))
theorem checked2125 : check [1523,487,383,127,103,73,61,37,31,19,13,7,5] 6091 piece2125 = true :=
  (by decide +kernel)

def piece2126 : Cert := (.split (.jump 3061 [3,5,23] (.split .cap (.jump 6091 [3,5] (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [13,37] piece2119) (.jump 13183 [13,37] piece2120))) (.jump 9343 [] piece2121))) (.jump 8191 [3] piece2124))))) (.jump 3063 [3,5,23] (.jump 6091 [3,5] piece2125)))
theorem checked2126 : check [1523,487,383,127,103,73,61,37,31,19,13,7,5] 1531 piece2126 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2119) (checkJump (by decide +kernel) checked2120))) (checkJump (by decide +kernel) checked2121))) (checkJump (by decide +kernel) checked2124))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked2125)))

def piece2127 : Cert := (.split (.jump 9343 [5] (.split (.jump 9887 [] (.split (.jump 15583 [37] .under) (.jump 13183 [11,13,37,73] .under))) (.jump 9887 [] (.split (.jump 15583 [37] .under) (.jump 13183 [11,13,37,73] .under))))) (.jump 9343 [5] (.split (.jump 9887 [] (.split .under (.jump 13183 [11,13,37,73] .under))) (.jump 9887 [] .under))))
theorem checked2127 : check [1531,487,383,127,103,73,61,37,31,19,13,7,5] 8191 piece2127 = true :=
  (by decide +kernel)

def piece2128 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,37] (.split (.jump 15583 [] .under) (.jump 15583 [] .under))) (.jump 13183 [3,37] .under))) (.jump 9343 [] (.split (.jump 13183 [3,37] .under) (.jump 13183 [3,37] .under))))) (.jump 8191 [3,7] piece2127))
theorem checked2128 : check [1531,487,383,127,103,73,61,37,31,19,13,7,5] 6143 piece2128 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2127))

def piece2129 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 15583 [3,37] .under) (.jump 15583 [3,37] .under))) (.jump 9343 [] (.split (.jump 15583 [3,37] .under) (.jump 15583 [3,37] .under))))) (.jump 5843 [] (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,37] .under) (.jump 13183 [3,37] .under))) (.jump 9343 [] (.split (.jump 13183 [3,37] .under) (.jump 13183 [3,37] .under))))) (.jump 6143 [3,5] piece2128))))
theorem checked2129 : check [1531,487,383,127,103,73,61,37,31,19,13,7,5] 4943 piece2129 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2128))))

def piece2130 : Cert := (.split (.jump 3061 [3,5,7,11,17,23] (.split .cap (.jump 4943 [3,5,17,31,37] piece2129))) (.jump 2297 [3,5,17,23] (.split .cap (.jump 4595 [3,5,7,11,17,23,31,37] (.jump 4943 [3,5] (.split (.jump 8191 [3,11] .under) (.jump 5843 [] (.split (.jump 8191 [3,11] .under) (.jump 6143 [5,11] (.split (.jump 8191 [3] .under) (.jump 8191 [3,7] .under)))))))))))
theorem checked2130 : check [487,383,127,103,73,61,37,31,19,13,7,5] 1531 piece2130 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2129))) (by decide +kernel))

def piece2131 : Cert := (.split (.jump 1235 [3,5,7] (.jump 1531 [] piece1830)) (.jump 761 [] (.split (.jump 823 [3] (.split .over (.jump 1531 [3,7] piece1850))) (.jump 823 [3,13] (.split (.jump 1523 [3,5,7] piece2118) (.jump 1523 [3,5,7] (.split (.jump 1531 [] piece2126) (.jump 1531 [] piece2130))))))))
theorem checked2131 : check [487,383,127,103,73,61,37,31,19,13,7,5] 617 piece2131 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1830)) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1850))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2118) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2126) (checkJump (by decide +kernel) checked2130))))))))

def piece2132 : Cert := (.split (.jump 9343 [] (.split (.jump 15607 [3,37] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))))) (.jump 15607 [3,37] .under))) (.jump 9343 [] (.split (.jump 15607 [3,37] .under) (.jump 15607 [3,37] .under))))
theorem checked2132 : check [2467,1951,1531,617,383,127,103,73,61,37,31,19,13,7,5] 8191 piece2132 = true :=
  (by decide +kernel)

def piece2133 : Cert := (.split .cap (.jump 6123 [3,17,47] (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 9871 [] (.split .cap (.jump 15607 [37] .under))) (.jump 9871 [] (.split .cap (.jump 15607 [37] .under))))) (.jump 9343 [] .under)))))
theorem checked2133 : check [1951,1531,617,383,127,103,73,61,37,31,19,13,7,5] 3061 piece2133 = true :=
  (by decide +kernel)

def piece2134 : Cert := (.split (.jump 3061 [] (.split .cap (.jump 4933 [3,17] (.split .cap (.jump 8191 [3,37] (.split (.jump 9343 [5] (.split (.jump 15493 [3,37] .under) (.jump 15493 [3,37] .under))) (.jump 9343 [5] .under))))))) (.jump 3061 [] (.split .cap (.jump 6123 [3,17] (.jump 8191 [3,37] .under)))))
theorem checked2134 : check [1531,617,383,127,103,73,61,37,31,19,13,7,5] 2467 piece2134 = true :=
  (by decide +kernel)

def piece2135 : Cert := (.split (.jump 2467 [3,5,23] (.split (.jump 4933 [3,17,47] (.split .cap (.jump 8191 [3,11] .under))) (.jump 4935 [3,17,47] (.jump 8191 [3,11] .under)))) (.jump 2467 [3,5,23] (.split (.jump 4933 [3,17] (.split .cap (.jump 8191 [3,11,37] .under))) (.jump 4935 [3,17] (.jump 8191 [3,11,37] .under)))))
theorem checked2135 : check [617,383,127,103,73,61,37,31,19,13,7,5] 1951 piece2135 = true :=
  (by decide +kernel)

def piece2136 : Cert := (.split (.jump 1951 [] (.split (.jump 2467 [3,5,23] (.split (.jump 3061 [] (.split .cap (.jump 4933 [3,17,47] (.split .cap (.jump 8191 [3] piece2132))))) (.jump 3061 [] piece2133))) (.jump 2467 [3,5,23] piece2134))) (.jump 1951 [] piece2135))
theorem checked2136 : check [617,383,127,103,73,61,37,31,19,13,7,5] 1531 piece2136 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2132))))) (checkJump (by decide +kernel) checked2133))) (checkJump (by decide +kernel) checked2134))) (checkJump (by decide +kernel) checked2135))

def piece2137 : Cert := (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 48991 [3,7,113] (.split .cap (.jump 97983 [3,41] .under)))) (.jump 32763 [3,5,7] (.jump 48991 [3,7,113] .under)))) (.jump 16381 [] (.split (.jump 32763 [3,5,181] (.jump 48991 [3,7,113] .under)) (.jump 32763 [3,5] (.jump 48991 [3,7,113] .under)))))
theorem checked2137 : check [9343,8191,1951,1531,823,761,383,127,103,73,61,37,31,19,13,7,5] 15607 piece2137 = true :=
  (by decide +kernel)

def piece2138 : Cert := (.jump 9343 [] (.split (.jump 15607 [3,5,37] piece2137) (.jump 15607 [3,5,37] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 48991 [5,7,113] .under)) (.jump 32763 [3,5,7] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under)))))))
theorem checked2138 : check [8191,1951,1531,823,761,383,127,103,73,61,37,31,19,13,7,5] 8192 piece2138 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2137) (by decide +kernel)))

def piece2139 : Cert := (.split .cap (.jump 6123 [3,47] (.jump 8191 [3,29] (.split piece2138 (.jump 9343 [] (.split (.jump 15607 [3,5,37] (.split (.jump 31215 [3,5,7] .under) (.jump 31215 [3,5] .under))) (.jump 15607 [3,5,37] (.split (.jump 31215 [3,5,7] .under) (.jump 31215 [3,5] .under)))))))))
theorem checked2139 : check [1951,1531,823,761,383,127,103,73,61,37,31,19,13,7,5] 3061 piece2139 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit checked2138 (by decide +kernel)))))

def piece2140 : Cert := (.jump 6123 [3] (.jump 8191 [3,29,37] (.split (.jump 9343 [5] (.split (.jump 16381 [3,5,37] (.split (.jump 31231 [3,5] .under) (.jump 31231 [3,5] .under))) (.jump 16381 [3,5,37] .under))) (.jump 9343 [5] (.split (.jump 18687 [3,5,37] .under) (.jump 18687 [3,5,37] .under))))))
theorem checked2140 : check [1531,823,761,383,127,103,73,61,37,31,19,13,7,5] 3062 piece2140 = true :=
  (by decide +kernel)

def piece2141 : Cert := (.split (.jump 3903 [3,5,17,23,47] (.jump 7805 [3,11,29] (.jump 8191 [] (.split (.jump 9343 [] (.split (.jump 15607 [3,5] .under) (.jump 15607 [3,5] .under))) (.jump 9343 [] (.split (.jump 15607 [3,5] .under) (.jump 15607 [3,5] .under))))))) (.jump 3903 [3,5,17,23] (.jump 7805 [3,11,29] .under)))
theorem checked2141 : check [823,761,383,127,103,73,61,37,31,19,13,7,5] 1951 piece2141 = true :=
  (by decide +kernel)

def piece2142 : Cert := (.split (.jump 1951 [3] (.split (.jump 3061 [5,17,23] (.split .cap (.jump 6123 [3,5,47] (.jump 8191 [3] .under)))) (.jump 3061 [5,17,23] (.split .cap (.jump 6123 [3,5] .under))))) (.jump 1951 [3] (.split (.jump 3903 [3,5,17,23,47] (.jump 7805 [3,11] .under)) (.jump 3903 [3,5,17,23] (.jump 7805 [3,11] .under)))))
theorem checked2142 : check [761,383,127,103,73,61,37,31,19,13,7,5] 1531 piece2142 = true :=
  (by decide +kernel)

def piece2143 : Cert := (.split (.jump 9343 [] (.split (.jump 15607 [3,13,37] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))))) (.jump 15607 [3,13,37] .under))) (.jump 9343 [] (.split (.jump 15607 [3,13,37] .under) (.jump 15607 [3,13,37] .under))))
theorem checked2143 : check [6091,1951,1531,1523,823,383,127,103,73,61,37,31,19,13,7,5] 8191 piece2143 = true :=
  (by decide +kernel)

def piece2144 : Cert := (.split .cap (.jump 6091 [3,47] (.split (.jump 8191 [3,29] piece2143) (.jump 8191 [3,29] (.split (.jump 9343 [] (.split (.jump 15607 [3,37] .under) (.jump 15607 [3,37] .under))) (.jump 9343 [] (.split (.jump 15607 [3,37] .under) (.jump 15607 [3,37] .under))))))))
theorem checked2144 : check [1951,1531,1523,823,383,127,103,73,61,37,31,19,13,7,5] 3061 piece2144 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2143) (by decide +kernel))))

def piece2145 : Cert := (.split (.jump 3061 [3,5,23] piece2144) (.jump 3061 [3,5,23] (.split .cap (.jump 6091 [3] (.split (.jump 8191 [3,29,37] (.split (.jump 9343 [5] (.split (.jump 16381 [3,13,37] .under) (.jump 16381 [3,13,37] .under))) (.jump 9343 [5] .under))) (.jump 8191 [3,29,37] .under))))))
theorem checked2145 : check [1531,1523,823,383,127,103,73,61,37,31,19,13,7,5] 1951 piece2145 = true :=
  (checkSplit (checkJump (by decide +kernel) checked2144) (by decide +kernel))

def piece2146 : Cert := (.split .cap (.jump 4937 [3,17,31,37,47] (.split (.jump 8191 [3] .under) (.jump 6143 [3,5] (.split (.jump 8191 [3,29] (.split (.jump 9343 [] (.split (.jump 15607 [3,37] .under) (.jump 15607 [3,37] .under))) (.jump 9343 [] .under))) (.jump 8191 [3,7,29] .under))))))
theorem checked2146 : check [1951,1531,823,383,127,103,73,61,37,31,19,13,7,5] 3061 piece2146 = true :=
  (by decide +kernel)

def piece2147 : Cert := (.split (.jump 3061 [] (.split .cap (.jump 6123 [3,17] (.jump 8191 [3,29] .under)))) (.jump 3061 [11] (.split .cap (.jump 4937 [3,17,31,37] (.split (.jump 8191 [3,37] .under) (.jump 6143 [3,5] (.split (.jump 8191 [3,29,37] .under) (.jump 8191 [3,7,29,37] .under))))))))
theorem checked2147 : check [1531,823,383,127,103,73,61,37,31,19,13,7,5] 2927 piece2147 = true :=
  (by decide +kernel)

def piece2148 : Cert := (.split (.jump 2297 [3,23] (.split .cap (.jump 4595 [3,5,11,17,31,37,47] (.jump 4937 [3,5] (.split (.jump 8191 [3,11] .under) (.jump 6143 [5,11] .under)))))) (.jump 2297 [3,23] (.split .cap (.jump 2927 [5] (.split (.jump 5855 [3,17] .under) (.jump 4937 [3,5,11,17,31,37] (.split .under (.jump 6143 [5,11] .under))))))))
theorem checked2148 : check [823,383,127,103,73,61,37,31,19,13,7,5] 1951 piece2148 = true :=
  (by decide +kernel)

def piece2149 : Cert := (.split (.jump 1531 [] (.split (.jump 1951 [5] piece2145) (.jump 1951 [5] (.split (.jump 3903 [3,5,23,47] (.jump 6091 [3] (.split (.jump 8191 [3,11,29] .under) (.jump 8191 [3,11,29] .under)))) (.jump 3903 [3,5,23] (.jump 6091 [3] .under)))))) (.jump 1531 [] (.split (.jump 1951 [5,17] (.split (.jump 3061 [3,5,11,23] piece2146) (.jump 2927 [3,5,23] piece2147))) (.jump 1951 [5,17] piece2148))))
theorem checked2149 : check [823,383,127,103,73,61,37,31,19,13,7,5] 1523 piece2149 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2145) (by decide +kernel))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2146) (checkJump (by decide +kernel) checked2147))) (checkJump (by decide +kernel) checked2148))))

def piece2150 : Cert := (.split (.jump 1951 [3] (.split (.jump 3061 [3,5,23] (.split .cap (.jump 6091 [3,5,47] .under))) (.jump 3061 [3,5,23] (.split .cap (.jump 6091 [3,5] .under))))) (.jump 1951 [3] (.split (.jump 3903 [3,5,23,47] (.jump 6091 [3] .under)) (.jump 3903 [3,5,23] .under))))
theorem checked2150 : check [1523,383,127,103,73,61,37,31,19,13,7,5] 1531 piece2150 = true :=
  (by decide +kernel)

def piece2151 : Cert := (.split (.jump 3061 [3,5,7,11,23] (.split .cap (.jump 4943 [3,5,17,31,37,47] (.split .under (.jump 6143 [3,5] .under))))) (.jump 2927 [3,5,7,23] (.split (.jump 3061 [] (.split .cap (.jump 6123 [3,5,17] .under))) (.jump 3061 [11] (.split .cap (.jump 4943 [3,5,17,31,37] .under))))))
theorem checked2151 : check [1531,383,127,103,73,61,37,31,19,13,7,5] 1951 piece2151 = true :=
  (by decide +kernel)

def piece2152 : Cert := (.split (.jump 1951 [3,5,17] piece2151) (.jump 1951 [3,5,17] (.split (.jump 2297 [3,23] (.split .cap (.jump 4595 [3,5,7,11,17,31,37,47] .under))) (.jump 2297 [3,23] (.split .cap (.jump 2927 [5,7] (.split (.jump 5855 [3,5,17] .under) (.jump 4943 [3,5,11,17,31,37] .under))))))))
theorem checked2152 : check [383,127,103,73,61,37,31,19,13,7,5] 1531 piece2152 = true :=
  (checkSplit (checkJump (by decide +kernel) checked2151) (by decide +kernel))

def piece2153 : Cert := (.split (.jump 823 [3] (.split (.jump 1531 [3] (.split (.jump 1951 [5] (.split (.jump 3061 [5,17,23] piece2139) (.jump 3061 [5,17,23] (.split .cap piece2140)))) (.jump 1951 [5] piece2141))) (.jump 1531 [3] piece2142))) (.jump 823 [3,13] (.split (.jump 1523 [3,5,7] piece2149) (.jump 1523 [3,5,7] (.split (.jump 1531 [] piece2150) (.jump 1531 [] piece2152))))))
theorem checked2153 : check [383,127,103,73,61,37,31,19,13,7,5] 761 piece2153 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2139) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked2140)))) (checkJump (by decide +kernel) checked2141))) (checkJump (by decide +kernel) checked2142))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2149) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2150) (checkJump (by decide +kernel) checked2152))))))

def piece2154 : Cert := (.split (.jump 2467 [3,5,23] (.split (.jump 4933 [3,5] (.split .cap (.jump 6091 [] .under))) (.jump 4935 [3,5] .under))) (.jump 2467 [3,5,17,23] (.split (.jump 4933 [3,5,11,17,23,31,37] .under) (.jump 3701 [11,23,31,37] (.split .cap (.jump 5843 [3,5,17] .under))))))
theorem checked2154 : check [617,487,127,103,73,61,37,31,19,13,7,5] 1523 piece2154 = true :=
  (by decide +kernel)

def piece2155 : Cert := (.split (.jump 1151 [3,5,7] (.split .cap (.jump 1523 [3,13] (.split (.jump 3047 [3,5,17,23] (.jump 4937 [3,5,31,37] .under)) (.jump 3047 [3,5,7,17,23,37] (.jump 4937 [3,5,7,11,17,31,37] .under)))))) (.jump 1151 [3,5,7] (.split .cap (.jump 1523 [3,5,13] (.split (.jump 3047 [3,5,7,17,23] (.jump 4943 [3,5,31,37] .under)) (.jump 3047 [3,5,7,17,23,37] (.jump 4943 [3,5,7,11,17,31,37] .under)))))))
theorem checked2155 : check [487,127,103,73,61,37,31,19,13,7,5] 823 piece2155 = true :=
  (by decide +kernel)

def piece2156 : Cert := (.split (.jump 761 [] (.split (.jump 1523 [3,7] (.jump 2467 [3,5,23] (.split (.jump 4933 [3,5,17] (.split .cap (.jump 8191 [3] .under))) (.jump 4935 [3,5,17] (.jump 8191 [3] .under))))) (.jump 1523 [3,5,7,13] piece2154))) (.jump 761 [] (.split (.jump 823 [13] (.split (.jump 1647 [3,5,7] (.jump 3293 [3,5,17,23,37] (.jump 4937 [3,5,31] (.split (.jump 8191 [3] .under) (.jump 5843 [] .under))))) (.jump 1647 [3,5,7] (.jump 3293 [3,5,7,17,23,37] (.jump 4943 [3,5,31] .under))))) (.jump 823 [13] piece2155))))
theorem checked2156 : check [487,127,103,73,61,37,31,19,13,7,5] 617 piece2156 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2154))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2155))))

def piece2157 : Cert := (.split (.jump 1951 [] (.split (.jump 2467 [5,23] (.split (.jump 4933 [3,47] .under) (.jump 4935 [3,47] .under))) (.jump 2467 [5,23] (.split (.jump 4933 [3] .under) (.jump 4935 [3] .under))))) (.jump 1951 [5,17] (.split (.jump 2467 [3,5,23] (.split (.jump 4933 [3,11,17,31,37,47] .under) (.jump 3701 [11,31,37] .under))) (.jump 2467 [3,5,23] (.split (.jump 2927 [] .under) (.jump 2927 [] .under))))))
theorem checked2157 : check [617,127,103,73,61,37,31,19,13,7,5] 1523 piece2157 = true :=
  (by decide +kernel)

def piece2158 : Cert := (.jump 761 [17] (.split (.jump 1523 [3] (.jump 1951 [] (.split (.jump 2467 [5,23] (.split (.jump 4933 [3,17,47] .under) (.jump 4935 [3,17,47] .under))) (.jump 2467 [5,23] (.split (.jump 4933 [3,17] .under) (.jump 4935 [3,17] .under)))))) (.jump 1523 [3,5,7,13] piece2157)))
theorem checked2158 : check [617,127,103,73,61,37,31,19,13,7,5] 618 piece2158 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2157)))

def piece2159 : Cert := (.jump 823 [13] (.split (.jump 1647 [3,5,7] (.jump 1951 [17] (.split (.jump 3903 [3,5,17,23,31,37,47] .under) (.jump 2927 [5,23] (.split .under (.jump 4937 [3,5,17,31,37] .under)))))) (.jump 1647 [3,5,7] (.jump 1951 [3,17] (.split (.jump 3903 [5,7,17,23,31,37,47] .under) (.jump 2927 [5,7,23] .under))))))
theorem checked2159 : check [761,127,103,73,61,37,31,19,13,7,5] 762 piece2159 = true :=
  (by decide +kernel)

def piece2160 : Cert := (.split .cap (.jump 1151 [] (.split .cap (.jump 1523 [3,7,13] (.split (.jump 1951 [5,17] (.split (.jump 3903 [3,5,23,31,37,47] .under) (.jump 2927 [5,23] .under))) (.jump 1951 [5,17] (.split (.jump 3903 [3,5,7,11,23,31,37,47] .under) (.jump 2927 [3,5,7,23,37] .under))))))))
theorem checked2160 : check [823,127,103,73,61,37,31,19,13,7,5] 1097 piece2160 = true :=
  (by decide +kernel)

def piece2161 : Cert := (.split .cap (.jump 1151 [] (.split .cap (.jump 1523 [3,5,7,13] (.split (.jump 1951 [3,5,17] (.split (.jump 3903 [3,5,7,23,31,37,47] .under) (.jump 2927 [5,7,23] .under))) (.jump 1951 [3,5,17] (.split (.jump 3903 [3,5,7,11,23,31,37,47] .under) (.jump 2927 [3,5,7,23,37] .under))))))))
theorem checked2161 : check [127,103,73,61,37,31,19,13,7,5] 1097 piece2161 = true :=
  (by decide +kernel)

def piece2162 : Cert := (.split (.jump 487 [3,19] (.split (.jump 617 [3,7,11] piece2131) (.jump 617 [3,7,11] (.split (.jump 1235 [3,5] (.jump 1531 [] piece2136)) (.jump 761 [17] piece2153))))) (.jump 487 [3,19] (.split (.jump 617 [3,5,7,11] piece2156) (.jump 617 [3,5,7,11] (.split piece2158 (.jump 761 [17] (.split piece2159 (.jump 823 [13] (.split (.jump 1097 [3,5] piece2160) (.jump 1097 [3,5] piece2161))))))))))
theorem checked2162 : check [127,103,73,61,37,31,19,13,7,5] 383 piece2162 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2131) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked2136)) (checkJump (by decide +kernel) checked2153))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2156) (checkJump (by decide +kernel) (checkSplit checked2158 (checkJump (by decide +kernel) (checkSplit checked2159 (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2160) (checkJump (by decide +kernel) checked2161))))))))))

def piece2163 : Cert := (.split (.jump 1531 [3,7] (.split (.jump 3061 [3,5,23] (.split .cap (.jump 6123 [3,5] .under))) (.jump 3063 [3,5,23] (.jump 6125 [3,5] .under)))) (.jump 1531 [3,7] (.split (.jump 3061 [3,5,23] (.split .cap (.jump 6123 [3,5] .under))) (.jump 3063 [3,5,23] .under))))
theorem checked2163 : check [487,383,191,103,73,61,37,31,19,13,7,5] 823 piece2163 = true :=
  (by decide +kernel)

def piece2164 : Cert := (.split (.jump 1531 [3] (.split (.jump 1951 [5] (.split (.jump 3061 [5,23] .under) (.jump 3061 [5,23] .under))) (.jump 1951 [5] (.split (.jump 3903 [3,5,23,47] .under) (.jump 3903 [3,5,23] .under))))) (.jump 1531 [3] (.split (.jump 1951 [3] (.split (.jump 3061 [5,23] .under) (.jump 3061 [5,23] .under))) (.jump 1951 [3] (.split (.jump 3903 [3,5,23,47] .under) (.jump 3903 [3,5,23] .under))))))
theorem checked2164 : check [383,191,103,73,61,37,31,19,13,7,5] 823 piece2164 = true :=
  (by decide +kernel)

def piece2165 : Cert := (.split (.jump 617 [7,11] (.split (.jump 1235 [3,7] (.jump 2467 [3,5,23] .under)) (.jump 823 [7,13] (.split (.jump 1647 [3,5,7] (.jump 3293 [3,5,17,23,29,37] .under)) (.jump 1647 [3,5,7] (.jump 3293 [3,5,7,17,23,29,37] .under)))))) (.jump 617 [7,11] (.split (.jump 1235 [3,7] (.jump 1951 [3] .under)) (.jump 823 [7,13,17] (.split (.jump 1647 [3,5,7] (.jump 1951 [17] .under)) (.jump 1647 [3,5,7] .under))))))
theorem checked2165 : check [191,103,73,61,37,31,19,13,7,5] 487 piece2165 = true :=
  (by decide +kernel)

def piece2166 : Cert := (.split (.jump 617 [7,11] (.split (.jump 1235 [3,7] (.jump 1531 [] .under)) (.jump 823 [3,13] (.split (.jump 1531 [3,5,7] (.split (.jump 3061 [3,5,17,23] .under) (.jump 2297 [3,5,17,23] .under))) (.jump 1531 [3,5,7] .under))))) (.jump 617 [7,11] (.split (.jump 1235 [3] .under) (.jump 823 [3,13,17] (.split (.jump 1531 [3,5,7] .under) (.jump 1531 [3,5,7] .under))))))
theorem checked2166 : check [383,103,73,61,37,31,19,13,7,5] 487 piece2166 = true :=
  (by decide +kernel)

def piece2167 : Cert := (.split (.jump 617 [5,7,11] (.split (.jump 1235 [3,5,7,13] .under) (.jump 823 [13] (.split (.jump 1151 [3,5,7] (.split .cap (.jump 2303 [3,5,13,17,23] .under))) (.jump 1151 [3,5,7] .under))))) (.jump 617 [5,7,11] (.split (.jump 1235 [3,5,13,17] .under) (.jump 823 [13,17] (.split (.jump 1097 [3,5] .under) (.jump 1097 [3,5] .under))))))
theorem checked2167 : check [103,73,61,37,31,19,13,7,5] 487 piece2167 = true :=
  (by decide +kernel)

def piece2168 : Cert := (.split (.jump 191 [5,11] (.split (.jump 383 [3,5,11] (.split .over (.jump 487 [3,19] (.split .over (.jump 617 [3,7,11] piece1806))))) (.jump 383 [3,5,7,11] piece2162))) (.jump 191 [5,11] (.split (.jump 383 [3,5] (.split (.jump 487 [3] (.split (.jump 823 [3,7,11] piece2163) (.jump 823 [3,7,11] piece2164))) (.jump 487 [3,19] piece2165))) (.jump 383 [3,5,7] (.split (.jump 487 [3,19] piece2166) (.jump 487 [3,19] piece2167))))))
theorem checked2168 : check [103,73,61,37,31,19,13,7,5] 127 piece2168 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1806))))) (checkJump (by decide +kernel) checked2162))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2163) (checkJump (by decide +kernel) checked2164))) (checkJump (by decide +kernel) checked2165))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2166) (checkJump (by decide +kernel) checked2167))))))

def piece2169 : Cert := (.split (.jump 1663 [5] (.split (.jump 1951 [] (.split (.jump 3061 [3,5,23] .under) (.jump 3061 [3,5,23] .under))) (.jump 1951 [7] (.split (.jump 3061 [3,5,23] .under) (.jump 3061 [3,5,23] .under))))) (.jump 1663 [5] (.split (.jump 1951 [] .under) (.jump 1951 [7] .under))))
theorem checked2169 : check [383,191,127,73,61,37,31,19,13,7,5] 1531 piece2169 = true :=
  (by decide +kernel)

def piece2170 : Cert := (.split (.jump 975 [3,7,11] (.jump 1531 [3,5] (.split (.jump 1663 [] (.split (.jump 3061 [3,5,23] .under) (.jump 3061 [3,5,7,23] .under))) (.jump 1663 [] (.split (.jump 3327 [3,5,23] .under) (.jump 3301 [3,5,7,23] .under)))))) (.jump 975 [3,7,11] (.jump 1531 [3,5] piece2169)))
theorem checked2170 : check [383,191,127,73,61,37,31,19,13,7,5] 487 piece2170 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked2169)))

def piece2171 : Cert := (.jump 761 [3,7,11] (.split (.jump 1523 [3,7] (.jump 1663 [3] (.split (.jump 3327 [3,5,17,23] .under) (.jump 3327 [3,5,7,17,23] .under)))) (.jump 1523 [3,5,7,13,29] (.split (.jump 1663 [3] .under) (.jump 1663 [3,5] (.split (.jump 3327 [3,5,11,17,23,29,37] .under) (.jump 3301 [3,5,7,11,17,23,29,37] .under)))))))
theorem checked2171 : check [487,191,127,73,61,37,31,19,13,7,5] 488 piece2171 = true :=
  (by decide +kernel)

def piece2172 : Cert := (.split (.jump 487 [3] (.split (.jump 975 [3,7,11] (.jump 1949 [3,5,11] (.jump 3897 [3,5,23] .under))) (.jump 975 [3,7,11] (.jump 1949 [3,5,11] .under)))) (.jump 383 [3,5] (.split (.jump 487 [5] piece2170) (.jump 487 [5,19] (.split piece2171 (.jump 761 [3,7,11,17] (.split (.jump 1523 [3,7] .under) (.jump 1523 [3,5,7,13,29] .under))))))))
theorem checked2172 : check [191,127,73,61,37,31,19,13,7,5] 311 piece2172 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2170) (checkJump (by decide +kernel) (checkSplit checked2171 (by decide +kernel))))))

def piece2173 : Cert := (.split (.jump 487 [] (.split (.jump 975 [3,7,11] (.jump 1531 [3,5,11] (.split (.jump 3061 [3,5,23] .under) (.jump 3063 [3,5,23] .under)))) (.jump 975 [3,7,11] (.jump 1531 [3,5,11] .under)))) (.jump 487 [19] (.split (.jump 761 [3,7,11] (.split (.jump 1523 [3,7,11] .under) (.jump 1523 [3,5,7,11,13] .under))) (.jump 761 [3,7,11,17] (.split (.jump 1523 [3,11] .under) (.jump 1523 [3,5,7,11,13] .under))))))
theorem checked2173 : check [311,127,73,61,37,31,19,13,7,5] 383 piece2173 = true :=
  (by decide +kernel)

def piece2174 : Cert := (.split (.jump 487 [5,19] (.split (.jump 761 [3,7,11] (.split (.jump 1523 [3,7] .under) (.jump 1523 [3,5,7,13,29] .under))) (.jump 761 [3,7,11,17] (.split (.jump 1523 [3] .under) (.jump 1523 [3,5,7,13,29] .under))))) (.jump 467 [5,19] (.split .cap (.jump 487 [] (.split (.jump 761 [3,5,7,11] (.split (.jump 1523 [3,5,7,13,29] .under) (.jump 1151 [3,5,7,13] .under))) (.jump 761 [3,5,7,11,17] (.split (.jump 1523 [3,5,7,13,29] .under) (.jump 1097 [3,5,13] .under))))))))
theorem checked2174 : check [127,73,61,37,31,19,13,7,5] 383 piece2174 = true :=
  (by decide +kernel)

def piece2175 : Cert := (.split (.jump 487 [3] (.split (.jump 975 [3,7,11] .under) (.jump 975 [3,7,11] .under))) (.jump 383 [3,5] (.split (.jump 487 [5] (.split (.jump 975 [3,7,11] .under) (.jump 975 [3,7,11] .under))) (.jump 487 [5,19] (.split (.jump 975 [3,5,7,11,13] .under) (.jump 975 [3,5,7,11,13,17] .under))))))
theorem checked2175 : check [191,73,61,37,31,19,13,7,5] 311 piece2175 = true :=
  (by decide +kernel)

def piece2176 : Cert := (.split (.jump 383 [5] (.split (.jump 487 [] (.split (.jump 975 [3,7,11] .under) (.jump 975 [3,7,11] .under))) (.jump 487 [19] (.split (.jump 975 [3,5,7,11,13] .under) (.jump 975 [3,5,7,11,13,17] .under))))) (.jump 383 [5] (.split (.jump 487 [5,19] (.split (.jump 975 [3,5,7,11,13] .under) (.jump 975 [3,5,7,11,13,17] .under))) (.jump 467 [5,19] (.split .cap (.jump 487 [] (.split (.jump 975 [3,5,7,11,13] .under) (.jump 975 [3,5,7,11,13,17] .under))))))))
theorem checked2176 : check [73,61,37,31,19,13,7,5] 311 piece2176 = true :=
  (by decide +kernel)

def piece2177 : Cert := (.split (.jump 191 [5,11] (.split (.jump 311 [3,11] piece2172) (.jump 233 [3] (.split .cap (.jump 311 [3,7,11] (.split (.jump 383 [5] piece2173) (.jump 383 [5] piece2174))))))) (.jump 191 [5,11] (.split (.jump 311 [3] piece2175) (.jump 233 [3] (.split .cap (.jump 311 [3,7] piece2176))))))
theorem checked2177 : check [73,61,37,31,19,13,7,5] 127 piece2177 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2172) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2173) (checkJump (by decide +kernel) checked2174))))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2175) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2176))))))

def piece2178 : Cert := (.split (.jump 823 [7] (.split (.jump 1647 [3,5,7] .under) (.jump 1647 [3,7] .under))) (.jump 823 [7,13] (.split (.jump 887 [] (.split (.jump 1775 [3,5,7] .under) (.jump 1523 [3,5,7] .under))) (.jump 887 [] (.split (.jump 1775 [3,5,7] .under) (.jump 1523 [3,5,7] .under))))))
theorem checked2178 : check [487,191,127,103,61,37,31,19,13,7,5] 761 piece2178 = true :=
  (by decide +kernel)

def piece2179 : Cert := (.split (.jump 823 [7] (.split (.jump 1647 [3,5,7] .under) (.jump 1647 [3,7] .under))) (.jump 823 [7,13] (.split (.jump 887 [] (.split (.jump 1775 [3,5] .under) (.jump 1523 [3,5,7] .under))) (.jump 887 [] (.split (.jump 1775 [3,5] .under) (.jump 1523 [3,5,7] .under))))))
theorem checked2179 : check [191,127,103,61,37,31,19,13,7,5] 761 piece2179 = true :=
  (by decide +kernel)

def piece2180 : Cert := (.split (.jump 487 [] (.split (.jump 823 [3,7] (.split (.jump 1647 [3,5,7] .under) (.jump 1647 [3,5,7] .under))) (.jump 823 [3,7] (.split (.jump 1647 [3,5] .under) (.jump 1647 [3,5] .under))))) (.jump 487 [] (.split (.jump 617 [3,7] (.split (.jump 1235 [3,5,7] .under) (.jump 761 [] piece2178))) (.jump 617 [3,7] (.split (.jump 1235 [3,5,7] .under) (.jump 761 [17] piece2179))))))
theorem checked2180 : check [191,127,103,61,37,31,19,13,7,5] 443 piece2180 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2178))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2179))))))

def piece2181 : Cert := (.split (.jump 487 [3] (.split (.jump 823 [3,7] (.split (.jump 1531 [3,5,7] (.split (.jump 3061 [3,5,23] .under) (.jump 3063 [3,5,23] .under))) (.jump 1531 [3,5,7] .under))) (.jump 823 [3,7] (.split (.jump 1531 [3,5,7] .under) (.jump 1531 [3,5,7] .under))))) (.jump 443 [3] piece2180))
theorem checked2181 : check [191,127,103,61,37,31,19,13,7,5] 383 piece2181 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2180))

def piece2182 : Cert := (.split (.jump 823 [3] (.split (.jump 1531 [3,7] .under) (.jump 1531 [3,7] .under))) (.jump 823 [3,13] (.split (.jump 887 [] (.split (.jump 1531 [3,5,7] .under) (.jump 1523 [3,5,7] .under))) (.jump 887 [] (.split (.jump 1531 [3,5,7] .under) (.jump 1523 [3,5,7] .under))))))
theorem checked2182 : check [487,383,127,103,61,37,31,19,13,7,5] 761 piece2182 = true :=
  (by decide +kernel)

def piece2183 : Cert := (.split (.jump 823 [3] (.split (.jump 1531 [3,7] .under) (.jump 1531 [3,7] .under))) (.jump 823 [3,13] (.split (.jump 887 [] (.split (.jump 1531 [3,5] .under) (.jump 1523 [3,5,7] .under))) (.jump 887 [] (.split .under (.jump 1523 [3,5,7] .under))))))
theorem checked2183 : check [383,127,103,61,37,31,19,13,7,5] 761 piece2183 = true :=
  (by decide +kernel)

def piece2184 : Cert := (.split (.jump 487 [] (.split (.jump 823 [3,7] (.split (.jump 1531 [3,5,7] .under) (.jump 1531 [3,5,7] .under))) (.jump 823 [3,7] (.split (.jump 1531 [3,5] .under) (.jump 1531 [3,5] .under))))) (.jump 487 [] (.split (.jump 617 [3,7] (.split (.jump 1235 [3,5,7] .under) (.jump 761 [] piece2182))) (.jump 617 [3,7] (.split (.jump 1235 [3,5,7] .under) (.jump 761 [17] piece2183))))))
theorem checked2184 : check [383,127,103,61,37,31,19,13,7,5] 443 piece2184 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2182))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2183))))))

def piece2185 : Cert := (.split (.jump 617 [3,7] (.split (.jump 1235 [3,5,7] .under) (.jump 761 [] (.split (.jump 823 [] .under) (.jump 823 [13] (.split (.jump 1523 [3,5,7] .under) (.jump 1523 [3,5,7] .under))))))) (.jump 617 [3,7] (.split (.jump 1235 [3,5] .under) (.jump 761 [17] (.split .under (.jump 823 [13] .under))))))
theorem checked2185 : check [443,127,103,61,37,31,19,13,7,5] 487 piece2185 = true :=
  (by decide +kernel)

def piece2186 : Cert := (.split (.jump 761 [] (.split (.jump 1523 [3,7] .under) (.jump 887 [13] .under))) (.jump 761 [5] (.split (.jump 823 [13] .under) (.jump 823 [13] (.split (.jump 887 [] (.split .under (.jump 1151 [3,5,7] .under))) (.jump 887 [] .under))))))
theorem checked2186 : check [487,127,103,61,37,31,19,13,7,5] 617 piece2186 = true :=
  (by decide +kernel)

def piece2187 : Cert := (.split (.jump 443 [3] piece2184) (.jump 443 [3] (.split (.jump 487 [] piece2185) (.jump 487 [] (.split (.jump 617 [3,5,7] piece2186) (.jump 617 [3,5,7] (.split (.jump 761 [17] .under) (.jump 761 [5,17] (.split .under (.jump 823 [13] .under))))))))))
theorem checked2187 : check [127,103,61,37,31,19,13,7,5] 383 piece2187 = true :=
  (checkSplit (checkJump (by decide +kernel) checked2184) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2185) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2186) (by decide +kernel))))))

def piece2188 : Cert := (.split (.jump 487 [3] (.split (.jump 823 [3,7] .under) (.jump 823 [3,7] .under))) (.jump 443 [3] (.split (.jump 487 [] (.split (.jump 823 [7] .under) (.jump 823 [7] .under))) (.jump 487 [] (.split (.jump 617 [3,7] (.split .under (.jump 823 [7,13] .under))) (.jump 617 [3,7] .under))))))
theorem checked2188 : check [191,103,61,37,31,19,13,7,5] 383 piece2188 = true :=
  (by decide +kernel)

def piece2189 : Cert := (.split (.jump 443 [3] (.split (.jump 487 [] (.split (.jump 823 [3,7] .under) (.jump 823 [3,7] .under))) (.jump 487 [] (.split (.jump 617 [3,7] .under) (.jump 617 [3,7] .under))))) (.jump 443 [3] (.split (.jump 487 [] .under) (.jump 487 [] (.split (.jump 617 [3,5,7] .under) (.jump 617 [3,5,7] .under))))))
theorem checked2189 : check [103,61,37,31,19,13,7,5] 383 piece2189 = true :=
  (by decide +kernel)

def piece2190 : Cert := (.split (.jump 487 [5] (.split (.jump 975 [3,7,31] .under) (.jump 975 [3,7,31] .under))) (.jump 443 [5] (.split (.jump 487 [] (.split (.jump 975 [3,7] .under) (.jump 975 [3,7] .under))) (.jump 487 [] (.split (.jump 761 [3,7] .under) (.jump 761 [3,7,17] .under))))))
theorem checked2190 : check [191,127,61,37,31,19,13,7,5] 383 piece2190 = true :=
  (by decide +kernel)

def piece2191 : Cert := (.split (.jump 443 [5] (.split (.jump 487 [] (.split (.jump 975 [3,7] .under) (.jump 975 [3,7] .under))) (.jump 487 [] (.split (.jump 761 [3,7] .under) (.jump 761 [3,7,17] .under))))) (.jump 443 [5] (.split (.jump 487 [] (.split (.jump 761 [3,7] .under) (.jump 761 [3,7,17] .under))) (.jump 467 [] (.split .cap (.jump 487 [] (.split (.jump 761 [3,5,7] .under) (.jump 761 [3,5,7,17] .under))))))))
theorem checked2191 : check [127,61,37,31,19,13,7,5] 383 piece2191 = true :=
  (by decide +kernel)

def piece2192 : Cert := (.split (.jump 383 [5] (.split (.jump 487 [] (.split (.jump 975 [3,7] .under) (.jump 975 [3,7] .under))) (.jump 443 [] (.split (.jump 487 [] .under) (.jump 487 [] (.split (.jump 761 [3,7] .under) (.jump 761 [3,7,17] .under))))))) (.jump 383 [5] piece2191))
theorem checked2192 : check [127,61,37,31,19,13,7,5] 311 piece2192 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2191))

def piece2193 : Cert := (.split (.jump 311 [3,5,13] (.split (.jump 487 [3] .under) (.jump 383 [3,5] (.split (.jump 487 [5] .under) (.jump 443 [5] .under))))) (.jump 233 [3,13] (.split .cap (.jump 311 [3,5,7] (.split (.jump 383 [5] .under) (.jump 383 [5] .under))))))
theorem checked2193 : check [61,37,31,19,13,7,5] 191 piece2193 = true :=
  (by decide +kernel)

def piece2194 : Cert := (.split (.jump 191 [3,5,11] (.split (.jump 311 [3,5,11,13] (.split (.jump 487 [3] (.split (.jump 975 [3,7] .under) (.jump 975 [3,7] .under))) (.jump 383 [3,5] piece2190))) (.jump 233 [3,13] (.split .cap (.jump 311 [3,5,7,11] piece2192))))) (.jump 191 [3,5,11] piece2193))
theorem checked2194 : check [61,37,31,19,13,7,5] 127 piece2194 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2190))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2192))))) (checkJump (by decide +kernel) checked2193))

def piece2195 : Cert := (.split (.jump 103 [5,7] (.split (.jump 127 [11] piece2168) (.jump 127 [11] piece2177))) (.jump 103 [5,7] (.split (.jump 127 [11] (.split (.jump 191 [3,11] (.split (.jump 383 [3,5,11,13] piece2181) (.jump 383 [3,5,7,11,13] piece2187))) (.jump 191 [3,11] (.split (.jump 383 [3,5,13] piece2188) (.jump 383 [3,5,7,13] piece2189))))) (.jump 127 [11] piece2194))))
theorem checked2195 : check [61,37,31,19,13,7,5] 73 piece2195 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2168) (checkJump (by decide +kernel) checked2177))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2181) (checkJump (by decide +kernel) checked2187))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2188) (checkJump (by decide +kernel) checked2189))))) (checkJump (by decide +kernel) checked2194))))

def piece2196 : Cert := (.split (.jump 823 [7] (.split (.jump 1647 [3,5] .under) (.jump 1647 [3,5] .under))) (.jump 761 [] (.split (.jump 823 [7] (.split (.jump 991 [] .under) (.jump 991 [] .under))) (.jump 823 [7,13] (.split (.jump 991 [5] .under) (.jump 991 [5] .under))))))
theorem checked2196 : check [191,127,103,73,37,31,19,13,7,5] 743 piece2196 = true :=
  (by decide +kernel)

def piece2197 : Cert := (.split (.jump 767 [3,7,11] (.jump 823 [] (.split (.jump 991 [] (.split (.jump 1531 [3,5] .under) (.jump 1531 [3,5] .under))) (.jump 991 [] (.split (.jump 1531 [3,5] .under) (.jump 1531 [3,5] .under)))))) (.jump 617 [3,7,11,19] (.split (.jump 991 [7] .under) (.jump 743 [] piece2196))))
theorem checked2197 : check [191,127,103,73,37,31,19,13,7,5] 383 piece2197 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked2196))))

def piece2198 : Cert := (.split (.jump 617 [3,7,11,19] (.split (.jump 991 [3] .under) (.jump 743 [] (.split .under (.jump 761 [] (.split .under (.jump 823 [3,13] .under))))))) (.jump 557 [3,7,19] (.split .cap (.jump 617 [5,11] (.split (.jump 743 [] .under) (.jump 743 [] .under))))))
theorem checked2198 : check [127,103,73,37,31,19,13,7,5] 383 piece2198 = true :=
  (by decide +kernel)

def piece2199 : Cert := (.split (.jump 191 [5,11] (.split (.jump 383 [3,5,7,11,13] piece2197) (.jump 383 [3,5,7,11,13] piece2198))) (.jump 191 [5,11] (.split (.jump 383 [3,5,7,13] (.split (.jump 767 [3,7,11] .under) (.jump 617 [3,7,11,19] .under))) (.jump 383 [3,5,7,13] (.split (.jump 617 [3,7,11,19] .under) (.jump 557 [3,7,19] .under))))))
theorem checked2199 : check [103,73,37,31,19,13,7,5] 127 piece2199 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked2197) (checkJump (by decide +kernel) checked2198))) (by decide +kernel))

end Five
