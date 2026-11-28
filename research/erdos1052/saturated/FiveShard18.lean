import FiveShard17
namespace Five
open Search243
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def piece1800 : Cert := (.split (.jump 9343 [89] piece1799) (.jump 9343 [89] (.split (.jump 9887 [] (.split (.jump 15607 [17] .under) (.jump 13183 [5,11,17,73] (.split (.jump 15607 [] .under) (.jump 15607 [] .under))))) (.jump 9887 [] (.split (.jump 15607 [17] .under) (.jump 13183 [5,11,17,73] .under))))))
theorem checked1800 : check [1951,191,127,103,73,61,37,31,19,13,7,5] 8191 piece1800 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1799) (by decide +kernel))

def piece1801 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,17] (.split (.jump 15607 [] piece1792) (.jump 15607 [] piece1793))) (.jump 13183 [3,17] (.split (.jump 15607 [] piece1794) (.jump 15607 [11] piece1795))))) (.jump 9343 [] piece1796))) (.jump 8191 [3,7] piece1800))
theorem checked1801 : check [1951,191,127,103,73,61,37,31,19,13,7,5] 6143 piece1801 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1792) (checkJump (by decide +kernel) checked1793))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1794) (checkJump (by decide +kernel) checked1795))))) (checkJump (by decide +kernel) checked1796))) (checkJump (by decide +kernel) checked1800))

def piece1802 : Cert := (.jump 5855 [3,5,17] (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [17,23] (.split (.jump 16381 [5] .under) (.jump 16381 [5] .under))) (.jump 13183 [17,23] .under))) (.jump 9343 [] (.split (.jump 13183 [17,23] .under) (.jump 13183 [17,23] .under))))))
theorem checked1802 : check [2927,191,127,103,73,61,37,31,19,13,7,5] 2928 piece1802 = true :=
  (by decide +kernel)

def piece1803 : Cert := (.split (.jump 8191 [3,37] (.split (.jump 9343 [5] (.split (.jump 13183 [3,5,17] (.split (.jump 15493 [] .under) (.jump 15493 [] .under))) (.jump 13183 [3,5,17] .under))) (.jump 9343 [5] (.split (.jump 13183 [3,5,17] .under) (.jump 13183 [3,5,17] .under))))) (.jump 8191 [3,7,37] (.split (.jump 9343 [5,89] (.split (.jump 9887 [] (.split (.jump 15493 [17] .under) (.jump 13183 [5,7,11,17,73] .under))) (.jump 9887 [] (.split (.jump 15493 [17] .under) (.jump 13183 [5,7,11,17,73] .under))))) (.jump 9343 [5,89] .under))))
theorem checked1803 : check [191,127,103,73,61,37,31,19,13,7,5] 6143 piece1803 = true :=
  (by decide +kernel)

def piece1804 : Cert := (.split piece1802 (.jump 4583 [3,5,11,17,31,37] (.split .cap (.jump 4943 [3] (.split (.jump 8191 [3,37] (.split (.jump 9343 [5] (.split (.jump 15493 [3,17] .under) (.jump 15493 [3,17] .under))) (.jump 9343 [5] .under))) (.jump 6143 [3,5] piece1803))))))
theorem checked1804 : check [191,127,103,73,61,37,31,19,13,7,5] 2927 piece1804 = true :=
  (checkSplit checked1802 (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1803))))))

def piece1805 : Cert := (.split (.jump 1951 [3] (.split (.jump 3903 [3,5,23,47] (.jump 6091 [3] piece1786)) (.jump 3903 [3,5,23] (.jump 6091 [3] piece1789)))) (.jump 1951 [3,5,17] (.split (.jump 3903 [3,5,7,11,23,29,31,37,47] (.jump 4583 [3,17] (.split .cap (.jump 4943 [3] (.split (.jump 8191 [3] piece1791) (.jump 6143 [3,5] piece1801)))))) (.jump 2927 [3,5,7,23,29] piece1804))))
theorem checked1805 : check [191,127,103,73,61,37,31,19,13,7,5] 1523 piece1805 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1786)) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1789)))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1791) (checkJump (by decide +kernel) checked1801)))))) (checkJump (by decide +kernel) checked1804))))

def piece1806 : Cert := (.split (.jump 1235 [3,5,7] (.jump 1951 [3] (.split .over (.jump 2467 [3,5,23] (.split .over (.jump 4935 [3,5,17] (.jump 8191 [3,37] piece1513))))))) (.jump 761 [17] (.split piece1521 (.jump 823 [7,13] (.split piece1770 (.jump 1523 [3,5,7] piece1805))))))
theorem checked1806 : check [191,127,103,73,61,37,31,19,13,7,5] 617 piece1806 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1513))))))) (checkJump (by decide +kernel) (checkSplit checked1521 (checkJump (by decide +kernel) (checkSplit checked1770 (checkJump (by decide +kernel) checked1805))))))

def piece1807 : Cert := (.split (.jump 157951 [19] (.split .cap (.jump 195967 [] (.split .cap (.jump 391935 [3,11,23] (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13] .under) (.jump 1048575 [3,5,11,13] .under)))))))) (.jump 157951 [19] (.split .cap (.jump 195967 [] (.split .cap (.jump 391935 [3,23] .under))))))
theorem checked1807 : check [74167,1531,617,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1807 = true :=
  (by decide +kernel)

def piece1808 : Cert := (.split (.jump 157951 [3] (.split .cap (.jump 195967 [] (.split .cap (.jump 391935 [3,5,11,19,23] (.jump 524287 [3,11] .under)))))) (.jump 157951 [3] (.split .cap (.jump 195967 [67] (.split .cap (.jump 284407 [3,5,11,23] (.split (.jump 524287 [3,5,19] .under) (.jump 524287 [3,5,11,19,241] .under))))))))
theorem checked1808 : check [131071,1531,617,487,383,127,103,73,61,37,31,19,13,7,5] 149503 piece1808 = true :=
  (by decide +kernel)

def piece1809 : Cert := (.split (.jump 157951 [3] (.split .cap (.jump 195967 [] (.split .cap (.jump 391935 [3,5,19,23] .under))))) (.jump 157951 [3] (.split .cap (.jump 195967 [67] (.split .cap (.jump 284407 [3,5,23] (.split .under (.jump 524287 [3,5,11,19,241] .under))))))))
theorem checked1809 : check [1531,617,487,383,127,103,73,61,37,31,19,13,7,5] 149503 piece1809 = true :=
  (by decide +kernel)

def piece1810 : Cert := (.split .over (.jump 18541 [3,5] (.split .over (.jump 37083 [3,7] (.jump 48991 [3,5,7] (.split .cap (.jump 74167 [3,5,7,97] (.split (.jump 131071 [3] piece1807) (.jump 131071 [3,7] (.split (.jump 149503 [3] piece1808) (.jump 149503 [3] piece1809)))))))))))
theorem checked1810 : check [1531,617,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1810 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1807) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1808) (checkJump (by decide +kernel) checked1809)))))))))))

def piece1811 : Cert := (.split .cap (.jump 40103551 [3,31,257,887] (.split .cap (.jump 80207103 [3,5,7,11,19,83,193,3001] (.jump 160414205 [3,5,7,131,313] (.jump 200777791 [3,5,7,19] (.split .cap (.jump 255311743 [3,5] (.split (.jump 306151423 [3,7] (.split (.jump 612302847 [3,5,7,127,233,739,1171] .under) (.jump 612228103 [3,5,7,11,127,233,739,1171] .under))) (.jump 306151423 [3,7] .under))))))))))
theorem checked1811 : check [1994623,15583,9343,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 25100287 piece1811 = true :=
  (by decide +kernel)

def piece1812 : Cert := (.split (.jump 3779443 [3,7,11,17,41,71] (.split .cap (.jump 7558887 [3,5,7,11] (.jump 10025887 [3,5,47,71] (.split .cap (.jump 20051775 [3,5,7,19,71,113,1531] (.jump 25100287 [3,23] piece1811))))))) (.jump 3779443 [3,7,11,17,41,71] (.split .cap (.jump 7558887 [3,5,7,11,1249] (.jump 10025887 [3,5,47,71] (.split .cap (.jump 20051775 [3,5,7,19,71,113,1531] (.jump 25100287 [3,5,23] (.split .cap (.jump 40103551 [3,31,139,257,887] .under))))))))))
theorem checked1812 : check [15583,9343,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 1994623 piece1812 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1811))))))) (by decide +kernel))

def piece1813 : Cert := (.split .over (.jump 524223 [3,5,173] (.jump 524287 [3] (.split .over (.jump 626617 [3] (.split .cap (.jump 1048447 [3,5,17] (.split .over (.jump 1263103 [3,331] (.split .cap (.jump 1568767 [3] (.split .cap (.jump 1994623 [3] piece1812)))))))))))))
theorem checked1813 : check [15583,9343,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 262111 piece1813 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1812)))))))))))))

def piece1814 : Cert := (.jump 1568767 [3] (.split .cap (.jump 2402857 [3,5,7,37,41,233] (.split .cap (.jump 3779443 [3,5,11,17] (.split .cap (.jump 7558887 [3,5,7,11,113] (.jump 9611431 [3,7,31,47,71] (.split .cap (.jump 10025887 [] (.split .cap (.jump 20051775 [3,5,7,11,19,113] (.jump 25100287 [3,23] .under)))))))))))))
theorem checked1814 : check [1048573,524287,16381,9343,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 1263104 piece1814 = true :=
  (by decide +kernel)

def piece1815 : Cert := (.split .cap (.jump 1568767 [3] (.split .cap (.jump 2402857 [3,7,37,41,233] (.split .cap (.jump 3779443 [3,5,11,17] (.split .cap (.jump 7558887 [3,5,7,11,113] (.jump 9611431 [3,7,31,47,71] (.split .cap (.jump 10025887 [] (.split .cap (.jump 16777183 [3,5,7,11,113] .under)))))))))))))
theorem checked1815 : check [524287,16381,9343,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 1263103 piece1815 = true :=
  (by decide +kernel)

def piece1816 : Cert := (.split (.jump 626617 [3] (.split .cap (.jump 1048573 [3,5,13,17] (.split (.jump 1263103 [3,331] (.split .cap piece1814)) (.jump 1263103 [3,331] piece1815))))) (.jump 626617 [3] (.split .cap (.jump 1253235 [3,5,13,17,331] (.jump 1263103 [3] (.split .cap (.jump 1568767 [3] (.split .cap (.jump 2402857 [3,7,37,41,233] (.split .cap (.jump 3779443 [3,5,11,17] (.split .cap (.jump 7558887 [3,5,7,11,113] .under)))))))))))))
theorem checked1816 : check [16381,9343,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 524287 piece1816 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1814)) (checkJump (by decide +kernel) checked1815))))) (by decide +kernel))

def piece1817 : Cert := (.split (.jump 32763 [3,5,127,181] (.jump 65525 [3,5,7] (.jump 98047 [3,41,89] (.split .cap (.jump 131071 [3,7] (.split .over (.jump 262143 [3,5,23,53] (.jump 524285 [3,5,11,19,173] (.jump 524287 [] piece1816))))))))) (.jump 32763 [3,5,127] (.jump 65525 [3,5,7] (.jump 98047 [3,7,41,89] (.split .cap (.jump 131071 [3,7] (.split (.jump 262111 [3,5,23,53] (.split (.jump 524221 [3,5,11,173] .under) (.jump 524223 [3,5,11,173] .under))) (.jump 262111 [3,5,23,53] .under))))))))
theorem checked1817 : check [9343,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 16381 piece1817 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1816))))))))) (by decide +kernel))

def piece1818 : Cert := (.split (.jump 149503 [3] (.split (.jump 299007 [3,5,11,53] (.jump 524287 [3,5,19,173] (.split (.jump 626617 [3] (.split .cap (.jump 1048573 [3,5,13,17] .under))) (.jump 626617 [3] .under)))) (.jump 299007 [3,5,11,53,241] (.jump 360181 [3,5] (.split .cap (.jump 524287 [3,5,13,19,173] .under)))))) (.jump 149503 [3] (.split (.jump 299007 [3,5,53] (.jump 524287 [3,5,19,173] .under)) (.jump 299007 [3,5,53,241] (.jump 360181 [3,5] .under)))))
theorem checked1818 : check [16381,15583,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1818 = true :=
  (by decide +kernel)

def piece1819 : Cert := (.split (.jump 98047 [89] (.split .cap (.jump 131071 [7] (.split (.jump 262143 [3,11,19] (.jump 524285 [3,5,19,173] (.jump 524287 [] (.split (.jump 1048573 [3,5,13] .under) (.jump 1048575 [3,5,13] .under))))) (.jump 262143 [3,19] (.jump 524285 [3,5,19,173] .under)))))) (.jump 98047 [3,89] (.split .cap (.jump 131071 [3,5,7] piece1818))))
theorem checked1819 : check [16381,15583,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 74167 piece1819 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1818))))

def piece1820 : Cert := (.split (.jump 98047 [89] (.split .cap (.jump 131071 [3,7] (.split (.jump 262111 [3,19] .under) (.jump 262111 [3,19] .under))))) (.jump 98047 [3,89] (.split .cap (.jump 131071 [3,5,7] (.split (.jump 149503 [3] (.split (.jump 262111 [3,5,53] .under) (.jump 262111 [3,5,53] .under))) (.jump 149503 [3] .under))))))
theorem checked1820 : check [15583,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 74167 piece1820 = true :=
  (by decide +kernel)

def piece1821 : Cert := (.split (.jump 37083 [3,5,7,11,127] (.jump 74165 [3,7] (.jump 98047 [89] (.split .cap (.jump 131071 [3,7] (.split (.jump 262111 [3,23] (.split (.jump 524221 [3,5,11,173] .under) (.jump 524223 [3,5,11,173] .under))) (.jump 262111 [3,23] .under))))))) (.jump 37083 [3,5,7,127] (.jump 74165 [3,5,7] (.jump 74167 [] piece1820))))
theorem checked1821 : check [15583,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 18541 piece1821 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1820))))

def piece1822 : Cert := (.split (.jump 98047 [89] (.split .cap (.jump 131071 [3,7] (.split (.jump 262143 [3,11,19,23] .under) (.jump 262143 [3,19,23] .under))))) (.jump 98047 [3,89] (.split .cap (.jump 131071 [3,5,7] (.split (.jump 149503 [3] (.split (.jump 299007 [3,5,11,23,53] .under) (.jump 284407 [3,5,11,23,53] .under))) (.jump 149503 [3] .under))))))
theorem checked1822 : check [16381,8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 74167 piece1822 = true :=
  (by decide +kernel)

def piece1823 : Cert := (.split (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11,127,181] (.jump 74165 [3,5] (.jump 98047 [89] (.split .cap (.jump 131071 [3,7] (.split (.jump 262143 [3,11,23] (.jump 524285 [3,5,19,173] .under)) (.jump 262143 [3,23] .under))))))) (.jump 37083 [3,5,7,127,181] (.jump 74165 [3,5,7,97] (.jump 74167 [] piece1822))))) (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11,127] (.jump 74165 [3,5,7] (.jump 98047 [89] (.split .cap (.jump 131071 [3] .under))))) (.jump 37083 [3,5,7,127] (.jump 74165 [3,5,7,97] (.jump 74167 [] (.split (.jump 98047 [89] .under) (.jump 98047 [3,89] .under))))))))
theorem checked1823 : check [8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 16381 piece1823 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1822))))) (by decide +kernel))

def piece1824 : Cert := (.split (.jump 15583 [3] (.split (.jump 16381 [5] (.split .over (.jump 32763 [3,5,127] (.jump 65525 [3,7] (.jump 98047 [3,7,41,89] (.split .cap (.jump 131071 [3,7] (.split .over (.jump 262111 [3,5,53] piece1813))))))))) (.jump 16381 [5] piece1817))) (.jump 15583 [3] (.split (.jump 16381 [5] (.split (.jump 18541 [3] (.split .over (.jump 37083 [3,5,7,127,181] (.jump 74165 [3,5,7] (.jump 74167 [] piece1819))))) (.jump 18541 [3] piece1821))) (.jump 16381 [5] piece1823))))
theorem checked1824 : check [8191,2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece1824 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1813))))))))) (checkJump (by decide +kernel) checked1817))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1819))))) (checkJump (by decide +kernel) checked1821))) (checkJump (by decide +kernel) checked1823))))

def piece1825 : Cert := (.split (.jump 15583 [3] (.split (.jump 31167 [3,5,127] (.jump 62333 [3,7] (.jump 98047 [3,7,41,89] (.split .cap (.jump 131071 [3,7] .under))))) (.jump 31167 [3,5,127] (.jump 62333 [3,7] (.jump 98047 [3,5,7,41,89] .under))))) (.jump 15583 [3] (.split (.jump 18541 [3,5] (.split (.jump 37083 [5,7,11,127] (.jump 74165 [3] .under)) (.jump 37083 [3,5,7,127] (.jump 74165 [3,5,7] .under)))) (.jump 18541 [3,5] (.split (.jump 37083 [3,5,7,11,127] (.jump 74165 [3,5] .under)) (.jump 37083 [3,5,7,127] (.jump 74165 [3,5,7,97] .under)))))))
theorem checked1825 : check [2467,617,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece1825 = true :=
  (by decide +kernel)

def piece1826 : Cert := (.split .cap (.jump 15583 [3] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,127,181] (.jump 65525 [3,7] .under)) (.jump 32763 [3,5,127] (.jump 65525 [3,7] .under)))) (.jump 16381 [5] (.split (.jump 32763 [3,5,127,181] (.jump 65525 [3,5,7] .under)) (.jump 32763 [3,5,127] (.jump 65525 [3,5,7] .under)))))))
theorem checked1826 : check [9343,8191,617,487,383,127,103,73,61,37,31,19,13,7,5] 9871 piece1826 = true :=
  (by decide +kernel)

def piece1827 : Cert := (.split (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11,127,181] .under) (.jump 37083 [3,5,7,127,181] .under))) (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11,127] .under) (.jump 37083 [3,5,7,127] .under))))) (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 37083 [3,7,11,127,181] .under) (.jump 37083 [3,7,127,181] .under))) (.jump 18541 [3] (.split (.jump 37083 [3,7,11,127] .under) (.jump 37083 [3,7,127] .under))))))
theorem checked1827 : check [8191,617,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1827 = true :=
  (by decide +kernel)

def piece1828 : Cert := (.split (.jump 9871 [] (.split .cap (.jump 15583 [3] (.split (.jump 31167 [3,5,127] .under) (.jump 31167 [3,5,127] .under))))) (.jump 9871 [] (.split .cap (.jump 15583 [3] (.split (.jump 18541 [3,5] (.split (.jump 37083 [3,5,7,11,127] .under) (.jump 37083 [3,5,7,127] .under))) (.jump 18541 [3,5] (.split (.jump 37083 [3,7,11,127] .under) (.jump 37083 [3,7,127] .under))))))))
theorem checked1828 : check [617,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece1828 = true :=
  (by decide +kernel)

def piece1829 : Cert := (.split (.jump 4933 [3,5,17] (.split .cap (.jump 8191 [3,11] (.split (.jump 9343 [] piece1824) (.jump 9343 [] piece1825))))) (.jump 4935 [3,5,17] (.jump 8191 [3,11] (.split (.jump 9343 [] (.split (.jump 9871 [] piece1826) (.jump 9871 [] (.split .cap (.jump 15583 [3] piece1827))))) (.jump 9343 [] piece1828)))))
theorem checked1829 : check [617,487,383,127,103,73,61,37,31,19,13,7,5] 2467 piece1829 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1824) (checkJump (by decide +kernel) checked1825))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1826) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1827))))) (checkJump (by decide +kernel) checked1828)))))

def piece1830 : Cert := (.split (.jump 2467 [3,5,23] (.split .over (.jump 3061 [] (.split .cap (.jump 6123 [3,5,17] (.jump 8191 [3] (.split .over (.jump 9343 [] (.split .over (.jump 9871 [] (.split .cap (.jump 15583 [37] piece1810)))))))))))) (.jump 2467 [3,5,23] piece1829))
theorem checked1830 : check [617,487,383,127,103,73,61,37,31,19,13,7,5] 1531 piece1830 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1810)))))))))))) (checkJump (by decide +kernel) checked1829))

def piece1831 : Cert := (.split (.jump 195967 [3,5] (.split .cap (.jump 262111 [3,23] (.split (.jump 524221 [3,5,11] .under) (.jump 524223 [3,5,11] .under))))) (.jump 195967 [3,5] (.split .cap (.jump 262111 [3,23] (.split (.jump 524221 [3,5] .under) (.jump 524223 [3,5] .under))))))
theorem checked1831 : check [13183,9343,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1831 = true :=
  (by decide +kernel)

def piece1832 : Cert := (.split (.jump 195967 [3,5] (.split .cap (.jump 210943 [] (.split (.jump 262111 [3] (.split (.jump 524221 [3,5,11] .under) (.jump 524223 [3,5,11] .under))) (.jump 262111 [3] (.split (.jump 524221 [3,5,11,17] .under) (.jump 524223 [3,5,11,17] .under))))))) (.jump 195967 [3,5] (.split .cap (.jump 210943 [] (.split (.jump 262111 [3] (.split (.jump 524221 [3,5] .under) (.jump 524223 [3,5] .under))) (.jump 262111 [3] (.split (.jump 524221 [3,5,17] .under) (.jump 524223 [3,5,17] .under))))))))
theorem checked1832 : check [15583,9343,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1832 = true :=
  (by decide +kernel)

def piece1833 : Cert := (.split (.jump 195967 [3,5] (.split .cap (.jump 210943 [3] (.split (.jump 421887 [3,5,11,23] .under) (.jump 401287 [3,5,11,17,23] .under))))) (.jump 195967 [3,5] (.split .cap (.jump 210943 [3] (.split (.jump 421887 [3,5,23] .under) (.jump 401287 [3,5,17,23] .under))))))
theorem checked1833 : check [16381,9343,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1833 = true :=
  (by decide +kernel)

def piece1834 : Cert := (.split (.jump 16381 [] (.split .over (.jump 32763 [3,5] (.jump 48991 [3,7,113] (.split .cap (.jump 97983 [3,5,7,41] (.jump 131071 [3,7] piece1832))))))) (.jump 16381 [] (.split (.jump 32763 [3,5,181] (.jump 48991 [3,7,113] (.split .cap (.jump 97983 [3,5,41] (.jump 131071 [3,7,13] piece1833))))) (.jump 32763 [3,5] (.jump 48991 [3,7,113] (.split .cap (.jump 97983 [3,5,7,41] (.jump 131071 [3,13] .under))))))))
theorem checked1834 : check [9343,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1834 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1832))))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1833))))) (by decide +kernel))))

def piece1835 : Cert := (.split (.jump 195967 [5] (.split .cap (.jump 391935 [3,5,11] (.jump 524287 [3,5,19] (.split (.jump 1048573 [3,11,13,17] (.split (.jump 1994623 [3,23,29] .under) (.jump 1994623 [3,23,29] .under))) (.jump 1048575 [3,11,13,17] (.jump 1994623 [3,23,29] .under))))))) (.jump 195967 [5] (.split .cap (.jump 391935 [3,5,11] (.jump 524287 [3,5,19] (.split (.jump 1048573 [3,5,7,11,13,17,83] .under) (.jump 1048575 [3,5,7,11,13,17,83] .under)))))))
theorem checked1835 : check [131071,16381,15583,13183,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 149503 piece1835 = true :=
  (by decide +kernel)

def piece1836 : Cert := (.split (.jump 195967 [5] (.split .cap (.jump 391935 [3,5] (.jump 524287 [3,5,19] (.split (.jump 1048573 [3,11,17] .under) (.jump 1048575 [3,11,17] .under)))))) (.jump 195967 [5] (.split .cap (.jump 391935 [3,5,11] (.jump 524287 [3,5,19] (.split (.jump 1048573 [3,5,7,11,17,83] .under) (.jump 1048575 [3,5,7,11,17,83] .under)))))))
theorem checked1836 : check [16381,15583,13183,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 149503 piece1836 = true :=
  (by decide +kernel)

def piece1837 : Cert := (.split (.jump 149503 [] (.split (.jump 195967 [5] (.split .cap (.jump 262111 [3] .under))) (.jump 195967 [5] (.split .cap (.jump 262111 [3,5,11] .under))))) (.jump 149503 [] (.split (.jump 195967 [5] .under) (.jump 195967 [5] .under))))
theorem checked1837 : check [15583,13183,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1837 = true :=
  (by decide +kernel)

def piece1838 : Cert := (.split (.jump 32763 [3,5,181] (.jump 48991 [5,7,113] (.split .cap (.jump 97983 [3] (.jump 131071 [3,7,263] (.split (.jump 149503 [] piece1835) (.jump 149503 [] piece1836))))))) (.jump 32763 [3,5] (.jump 48991 [3,5,7,113] (.split .cap (.jump 97983 [3,7] (.jump 131071 [3,7,263] piece1837))))))
theorem checked1838 : check [15583,13183,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 16381 piece1838 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1835) (checkJump (by decide +kernel) checked1836))))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1837))))))

def piece1839 : Cert := (.split (.jump 149503 [3] (.split (.jump 195967 [5] (.split .cap (.jump 391935 [3,5,11,23] .under))) (.jump 195967 [5] (.split .cap (.jump 284407 [3,5,11,23] .under))))) (.jump 149503 [3] (.split (.jump 195967 [5] .under) (.jump 195967 [5] .under))))
theorem checked1839 : check [16381,13183,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1839 = true :=
  (by decide +kernel)

def piece1840 : Cert := (.split (.jump 16381 [] piece1838) (.jump 16381 [] (.split (.jump 32763 [3,5,181] (.jump 48991 [5,7,113] (.split .cap (.jump 97983 [3,5,97] (.jump 131071 [3,7,263] piece1839))))) (.jump 32763 [3,5] (.jump 48991 [3,5,7,113] (.split .cap (.jump 97983 [3,5,7,97] (.jump 131071 [3,263] .under))))))))
theorem checked1840 : check [13183,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1840 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1838) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1839))))) (by decide +kernel))))

def piece1841 : Cert := (.split .cap (.jump 97983 [3,5,7] (.jump 131071 [3,7] (.split (.jump 149503 [] (.split (.jump 195967 [3,5] (.split .cap (.jump 210943 [] .under))) (.jump 195967 [3,5] .under))) (.jump 149503 [] (.split (.jump 195967 [3,5] .under) (.jump 195967 [3,5] .under)))))))
theorem checked1841 : check [16381,15583,8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 48991 piece1841 = true :=
  (by decide +kernel)

def piece1842 : Cert := (.split (.jump 16381 [] (.split (.jump 32763 [3,5,181] (.jump 48991 [5,7,113] piece1841)) (.jump 32763 [3,5] (.jump 48991 [3,5,7,113] (.split .cap (.jump 97983 [3,5,7] .under)))))) (.jump 16381 [] (.split (.jump 32763 [3,181] (.jump 48991 [5,7,113] (.split .cap (.jump 97983 [3,5,7,97] .under)))) (.jump 32763 [3] (.jump 48991 [3,5,7,113] (.split .cap (.jump 97983 [3,5,7,97] .under)))))))
theorem checked1842 : check [8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1842 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1841)) (by decide +kernel))) (by decide +kernel))

def piece1843 : Cert := (.split (.jump 13183 [5,37] (.split (.jump 15583 [] (.split .over (.jump 16381 [] (.split .over (.jump 32763 [3,5] (.jump 48991 [3,7,113] (.split .cap (.jump 97983 [3,5,7,41] (.jump 131071 [3,263] piece1831))))))))) (.jump 15583 [] piece1834))) (.jump 13183 [5,37] (.split (.jump 15583 [] piece1840) (.jump 15583 [11] piece1842))))
theorem checked1843 : check [8191,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece1843 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1831))))))))) (checkJump (by decide +kernel) checked1834))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1840) (checkJump (by decide +kernel) checked1842))))

def piece1844 : Cert := (.jump 15583 [] (.split (.jump 31167 [3,5] (.jump 48991 [3,7,113] (.split .cap (.jump 97983 [3,41] (.jump 131071 [3,7,263] (.split (.jump 195967 [3,5] .under) (.jump 195967 [3,5] .under))))))) (.jump 31167 [3,5] (.jump 48991 [3,7,113] (.split .cap (.jump 97983 [3,5,41] .under))))))
theorem checked1844 : check [13183,9343,1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 13184 piece1844 = true :=
  (by decide +kernel)

def piece1845 : Cert := (.split (.jump 15583 [] (.split (.jump 31167 [3,5] (.jump 48991 [5,7,113] (.split .cap (.jump 97983 [3] .under)))) (.jump 31167 [3,5] (.jump 48991 [3,5,7,113] (.split .cap (.jump 97983 [3,5,97] .under)))))) (.jump 15583 [11] (.split (.jump 31167 [3,5] (.jump 48991 [5,7,113] .under)) (.jump 31167 [3] (.jump 48991 [3,5,7,113] .under)))))
theorem checked1845 : check [1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 13183 piece1845 = true :=
  (by decide +kernel)

def piece1846 : Cert := (.split (.jump 13183 [5,37] (.split piece1844 (.jump 15583 [] (.split (.jump 31167 [3,5] (.jump 48991 [3,7,113] (.split .cap (.jump 97983 [3,5,41] .under)))) (.jump 31167 [3,5] (.jump 48991 [3,7,113] (.split .cap (.jump 97983 [3,5,41] .under)))))))) (.jump 13183 [5,37] piece1845))
theorem checked1846 : check [1531,761,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece1846 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit checked1844 (by decide +kernel))) (checkJump (by decide +kernel) checked1845))

def piece1847 : Cert := (.split (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,127,181] .under) (.jump 32763 [3,5,127] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,127,181] .under) (.jump 32763 [3,5,127] .under))))) (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,127,181] .under) (.jump 32763 [3,5,127] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,127,181] .under) (.jump 32763 [3,5,127] .under))))))
theorem checked1847 : check [9343,8191,761,487,383,127,103,73,61,37,31,19,13,7,5] 13183 piece1847 = true :=
  (by decide +kernel)

def piece1848 : Cert := (.split (.jump 15583 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,127,181] .under) (.jump 32763 [3,5,127] .under))) (.jump 16381 [] (.split (.jump 32763 [3,5,127,181] .under) (.jump 32763 [3,5,127] .under))))) (.jump 15583 [11] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,127,181] .under) (.jump 32763 [3,5,127] .under))) (.jump 16381 [] (.split (.jump 32763 [3,127,181] .under) (.jump 32763 [3,127] .under))))))
theorem checked1848 : check [8191,761,487,383,127,103,73,61,37,31,19,13,7,5] 13183 piece1848 = true :=
  (by decide +kernel)

def piece1849 : Cert := (.split (.jump 13183 [3,5] (.split (.jump 15583 [] (.split (.jump 31167 [3,5,127] .under) (.jump 31167 [3,5,127] .under))) (.jump 15583 [] (.split (.jump 31167 [3,5,127] .under) (.jump 31167 [3,5,127] .under))))) (.jump 13183 [3,5] (.split (.jump 15583 [] .under) (.jump 15583 [11] .under))))
theorem checked1849 : check [761,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece1849 = true :=
  (by decide +kernel)

def piece1850 : Cert := (.split (.jump 3061 [3,5,17,23] (.split .cap (.jump 6123 [3,5] (.jump 8191 [3] (.split (.jump 9343 [] piece1843) (.jump 9343 [] piece1846)))))) (.jump 3063 [3,5,17,23] (.jump 6125 [3,5] (.jump 8191 [3,11] (.split (.jump 9343 [] (.split (.jump 13183 [3,5] piece1847) (.jump 13183 [3,5] piece1848))) (.jump 9343 [] piece1849))))))
theorem checked1850 : check [761,487,383,127,103,73,61,37,31,19,13,7,5] 1531 piece1850 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1843) (checkJump (by decide +kernel) checked1846)))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1847) (checkJump (by decide +kernel) checked1848))) (checkJump (by decide +kernel) checked1849))))))

def piece1851 : Cert := (.split (.jump 194911 [3] (.split .cap (.jump 262111 [3,23] (.split (.jump 524221 [3,5,11,173] .under) (.jump 524223 [3,5,11,173] .under))))) (.jump 194911 [3] (.split .cap (.jump 262111 [3,23] (.split (.jump 524221 [3,5,173] .under) (.jump 524223 [3,5,173] .under))))))
theorem checked1851 : check [9343,8191,6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1851 = true :=
  (by decide +kernel)

def piece1852 : Cert := (.split (.jump 194911 [] (.split .cap (.jump 389823 [3,5,11] (.jump 524287 [3,5,19,173] (.split (.jump 1048573 [3,11,13] .under) (.jump 1048575 [3,11,13] .under)))))) (.jump 194911 [] (.split .cap (.jump 389823 [3,11] (.jump 524287 [3,5,13,19,23,173] (.split (.jump 1048573 [3,5,11,13] .under) (.jump 1048575 [3,5,11,13] .under)))))))
theorem checked1852 : check [131071,16381,15583,8191,6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 149503 piece1852 = true :=
  (by decide +kernel)

def piece1853 : Cert := (.split (.jump 149503 [] piece1852) (.jump 149503 [] (.split (.jump 194911 [] (.split .cap (.jump 389823 [3,5] (.jump 524287 [3,5,19,173] (.split (.jump 1048573 [3,11] .under) (.jump 1048575 [3,11] .under)))))) (.jump 194911 [] (.split .cap (.jump 389823 [3] (.jump 524287 [3,5,13,19,23,173] .under)))))))
theorem checked1853 : check [16381,15583,8191,6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1853 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1852) (by decide +kernel))

def piece1854 : Cert := (.split (.jump 131071 [7] (.split (.jump 194911 [] (.split .cap (.jump 389823 [3,11,167] (.jump 524287 [3,5,19,173] (.split (.jump 1048573 [3,5,11,13] .under) (.jump 1048575 [3,5,11,13] .under)))))) (.jump 194911 [] (.split .cap (.jump 389823 [3,167] (.jump 524287 [3,5,19,173] .under)))))) (.jump 131071 [7] piece1853))
theorem checked1854 : check [16381,15583,8191,6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 120157 piece1854 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1853))

def piece1855 : Cert := (.split (.jump 149503 [] (.split (.jump 194911 [] (.split .cap (.jump 262111 [3] .under))) (.jump 194911 [] (.split .cap (.jump 262111 [3] .under))))) (.jump 149503 [] (.split (.jump 194911 [] .under) (.jump 194911 [] .under))))
theorem checked1855 : check [15583,8191,6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1855 = true :=
  (by decide +kernel)

def piece1856 : Cert := (.split (.jump 32763 [3,5,127,181] (.jump 65525 [3,5,7] (.jump 98047 [3] (.split .cap (.jump 120157 [5,7] piece1854))))) (.jump 32763 [3,5,127] (.jump 65525 [3,5,7] (.jump 98047 [3,7] (.split .cap (.jump 120157 [5,7] (.split (.jump 131071 [3,7] (.split (.jump 194911 [] (.split .cap (.jump 262111 [3,167] .under))) (.jump 194911 [] .under))) (.jump 131071 [3,7] piece1855))))))))
theorem checked1856 : check [15583,8191,6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 16381 piece1856 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1854))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1855))))))))

def piece1857 : Cert := (.split (.jump 131071 [3,7] (.split (.jump 194911 [] .under) (.jump 194911 [] .under))) (.jump 131071 [3,7] (.split (.jump 149503 [3] (.split (.jump 194911 [] (.split .cap (.jump 389823 [3,5,11,23] .under))) (.jump 194911 [] .under))) (.jump 149503 [3] (.split (.jump 194911 [] .under) (.jump 194911 [] .under))))))
theorem checked1857 : check [16381,8191,6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 120157 piece1857 = true :=
  (by decide +kernel)

def piece1858 : Cert := (.split (.jump 16381 [] piece1856) (.jump 16381 [] (.split (.jump 32763 [3,5,127,181] (.jump 65525 [3,5,7] (.jump 98047 [3,97] (.split .cap (.jump 120157 [5,7] piece1857))))) (.jump 32763 [3,5,127] (.jump 65525 [3,5,7] (.jump 98047 [3,7,97] (.split .cap (.jump 120157 [5,7] .under))))))))
theorem checked1858 : check [8191,6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1858 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1856) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1857))))) (by decide +kernel))))

def piece1859 : Cert := (.split (.jump 15583 [3,13] (.split (.jump 31167 [3,5,127] (.jump 62333 [3,7] (.jump 98047 [3,41] (.split .cap (.jump 131071 [7] .under))))) (.jump 31167 [3,5,127] (.jump 62333 [3,7] (.jump 98047 [3,5,41] .under))))) (.jump 15583 [3,13] (.split (.jump 31167 [3,5,127] (.jump 62333 [3,5,7] (.jump 98047 [3] .under))) (.jump 31167 [3,5,127] (.jump 62333 [3,5,7] .under)))))
theorem checked1859 : check [6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece1859 = true :=
  (by decide +kernel)

def piece1860 : Cert := (.split (.jump 9343 [] (.split (.jump 15583 [3,13] (.split .over (.jump 16381 [] (.split .over (.jump 32763 [3,5,127] (.jump 65525 [3,5,7] (.jump 98047 [3,7,41] (.split .cap (.jump 131071 [3,7] piece1851))))))))) (.jump 15583 [3,13] piece1858))) (.jump 9343 [] piece1859))
theorem checked1860 : check [6091,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 8191 piece1860 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1851))))))))) (checkJump (by decide +kernel) checked1858))) (checkJump (by decide +kernel) checked1859))

def piece1861 : Cert := (.split (.jump 32763 [3,5,7,127,181] (.jump 65525 [3,7] (.jump 98047 [3,11,41] (.split .cap (.jump 131071 [7] (.split (.jump 262143 [3,11] .under) (.jump 262143 [3] .under))))))) (.jump 32763 [3,5,7,127] (.jump 65525 [3,7] (.jump 98047 [3,7,11,41] (.split .cap (.jump 131071 [3,7] .under))))))
theorem checked1861 : check [15583,9343,8191,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 16381 piece1861 = true :=
  (by decide +kernel)

def piece1862 : Cert := (.jump 15583 [3] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,127,181] (.jump 65525 [3,5,7] (.jump 98047 [3,11] .under))) (.jump 32763 [3,5,7,127] (.jump 65525 [3,5,7] .under)))) (.jump 16381 [] (.split (.jump 32763 [3,5,7,127,181] (.jump 65525 [3,5,7] .under)) (.jump 32763 [3,5,7,127] (.jump 65525 [3,5,7] .under))))))
theorem checked1862 : check [8191,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 9344 piece1862 = true :=
  (by decide +kernel)

def piece1863 : Cert := (.split (.jump 15583 [3] (.split (.jump 16381 [] piece1861) (.jump 16381 [] (.split (.jump 32763 [3,5,7,127,181] (.jump 65525 [3,5,7] (.jump 98047 [3,11,41] (.split .cap (.jump 131071 [3,7] .under))))) (.jump 32763 [3,5,7,127] (.jump 65525 [3,5,7] (.jump 98047 [3,7,11,41] .under))))))) piece1862)
theorem checked1863 : check [8191,1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece1863 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1861) (by decide +kernel))) checked1862)

def piece1864 : Cert := (.split (.jump 9343 [] piece1863) (.jump 9343 [] (.split (.jump 15583 [3] (.split (.jump 31167 [3,5,7,127] (.jump 62333 [3,7] .under)) (.jump 31167 [3,5,7,127] (.jump 62333 [3,7] .under)))) (.jump 15583 [3] (.split (.jump 31167 [3,5,7,127] (.jump 62333 [3,5,7] .under)) (.jump 31167 [3,5,7,127] (.jump 62333 [3,5,7] .under)))))))
theorem checked1864 : check [1523,823,487,383,127,103,73,61,37,31,19,13,7,5] 8191 piece1864 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1863) (by decide +kernel))

def piece1865 : Cert := (.split (.jump 2097147 [3,5,7,11,37,331] (.jump 3135487 [3,5,7,41] (.split .cap (.jump 4194271 [3,5,7,41] (.split (.jump 5055487 [3,5] (.split .cap (.jump 10110975 [3,5,7,13,17,31,47,71] .under))) (.jump 5055487 [3,5] (.split .cap (.jump 10110975 [3,5,7,13,17,31,47,71] .under)))))))) (.jump 2097147 [3,5,7,11,37,331] (.jump 3135487 [3,5,7,41] (.split .cap (.jump 4194271 [3,5,7,41] (.split (.jump 5055487 [3,5] .under) (.jump 5055487 [3,5] .under)))))))
theorem checked1865 : check [524287,524221,262111,131071,9343,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048573 piece1865 = true :=
  (by decide +kernel)

def piece1866 : Cert := (.split (.jump 1048573 [3,5,11,13,17] (.split (.jump 2097147 [3,5,7,11,13,37,331] (.jump 3135487 [3,5,7,41] (.split .cap (.jump 4194271 [3,5,7] .under)))) (.jump 2097147 [3,5,7,11,13,37,331] (.jump 3135487 [3,5,7,41] (.split .cap (.jump 4194271 [3,5,7] .under)))))) (.jump 1048575 [3,5,11,13,17] (.jump 2097149 [3,5,7,11,13,37,331] (.jump 3135487 [3,5,7,41] .under))))
theorem checked1866 : check [262111,131071,9343,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524287 piece1866 = true :=
  (by decide +kernel)

def piece1867 : Cert := (.split (.jump 1048573 [13] (.split (.jump 2096893 [3,5,7,11,37,331] (.split (.jump 3135487 [3,5,7,41] .under) (.jump 3135487 [3,5,7,41] .under))) (.jump 2096893 [3,5,7,11,37,331] (.split (.jump 3135487 [3,5,7,41] .under) (.jump 3135487 [3,5,7,41] .under))))) (.jump 1048573 [13] (.split (.jump 2097147 [3,5,7,11,37,71,331] (.jump 3135487 [3,5,7,41] .under)) (.jump 2097147 [3,5,7,11,37,71,331] .under))))
theorem checked1867 : check [524287,131071,9343,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048447 piece1867 = true :=
  (by decide +kernel)

def piece1868 : Cert := (.split (.jump 315967 [3,5,11] (.split .cap (.jump 524221 [3,11,19] (.split (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13,17] piece1865) (.jump 1048575 [3,5,11,13,17] (.jump 2097149 [3,5,7,11,37,331] (.jump 3135487 [3,5,7,41] .under))))) (.jump 524287 [3] piece1866))))) (.jump 315967 [3,5,11] (.split .cap (.jump 524287 [3,11,19] (.split (.jump 1048447 [3,5,11,17] piece1867) (.jump 1048447 [3,5,11,17] (.split (.jump 2096893 [3,5,7,11,13,37,331] .under) (.jump 2096895 [3,5,7,11,13,37,71,331] .under))))))))
theorem checked1868 : check [131071,9343,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 262111 piece1868 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1865) (by decide +kernel))) (checkJump (by decide +kernel) checked1866))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1867) (by decide +kernel))))))

def piece1869 : Cert := (.split (.jump 524287 [] (.split (.jump 1048573 [3,5,11,17] (.split (.jump 2097147 [3,5,7,11,37,331] .under) (.jump 2097147 [3,5,7,11,37,331] .under))) (.jump 1048575 [3,5,11,17] (.jump 2097149 [3,5,7,11,37,331] .under)))) (.jump 524287 [] (.split (.jump 1048573 [3,5,11,17] (.split (.jump 2097147 [3,5,7,11,13,37,331] .under) (.jump 2097147 [3,5,7,11,13,37,331] .under))) (.jump 1048575 [3,5,11,17] .under))))
theorem checked1869 : check [262111,9343,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524221 piece1869 = true :=
  (by decide +kernel)

def piece1870 : Cert := (.jump 195967 [3] (.split .cap (.jump 262111 [3,5,23] (.split (.jump 315967 [3,5] (.split .cap (.jump 524221 [3,11,19] piece1869))) (.jump 315967 [3,5] (.split .cap (.jump 524287 [3,11,19] (.split (.jump 1048447 [3,5,11,17] .under) (.jump 1048447 [3,5,11,17] .under)))))))))
theorem checked1870 : check [9343,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131072 piece1870 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1869))) (by decide +kernel)))))

def piece1871 : Cert := (.jump 15583 [3,37] (.split .over (.jump 16381 [5] (.split .over (.jump 32763 [3,5,7] (.jump 48991 [3,7] (.split .cap (.jump 97983 [3,5,7,11,41] (.jump 131071 [3,7] (.split (.jump 195967 [3] (.split .cap (.jump 262111 [3,5,23] piece1868))) piece1870))))))))))
theorem checked1871 : check [9343,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 9344 piece1871 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1868))) checked1870))))))))))

def piece1872 : Cert := (.split (.jump 3135487 [3,5,7,233] (.split .cap (.jump 6270975 [3,5,17,113] (.jump 11532823 [3,7,47] (.split .cap (.jump 23065647 [3,5,7,113,563] (.jump 33548287 [3,5] (.split (.jump 67096575 [3,5,23,31,397] (.jump 99551743 [3] .under)) (.jump 66572383 [3,5,23,31,41] .under))))))))) (.jump 3135487 [3,5,7,233] (.split .cap (.jump 6270975 [3,5,17,113,1249] (.jump 11532823 [3,5,7,47] (.split .cap (.jump 23065647 [3,5,7,113,563] .under)))))))
theorem checked1872 : check [1441603,16381,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1994623 piece1872 = true :=
  (by decide +kernel)

def piece1873 : Cert := (.split (.jump 3135487 [3,5,7,41,233] (.split .cap (.jump 5055487 [3,5,19,113] (.split .cap (.jump 10110975 [3,5,7,13,17,47,541] (.jump 20221949 [3,5,7,13,31,113,563] .under)))))) (.jump 3135487 [3,5,7,13,41,233] (.split .cap (.jump 5055487 [3,5,19,113,1249] (.split .cap (.jump 10110975 [3,5,7,13,17,47,53,541] (.jump 20221949 [3,5,7,13,31,113,563] .under)))))))
theorem checked1873 : check [16381,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1994623 piece1873 = true :=
  (by decide +kernel)

def piece1874 : Cert := (.jump 149503 [3] (.split .over (.jump 195967 [3] (.split .cap (.jump 315967 [3,5,241] (.split .cap (.jump 524287 [3,5,19] (.split .over (.jump 1048575 [3,5,7,11,17] (.jump 1441603 [3,7,523] (.split (.jump 1994623 [3,5] piece1872) (.jump 1994623 [3,5] piece1873))))))))))))
theorem checked1874 : check [16381,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131072 piece1874 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1872) (checkJump (by decide +kernel) checked1873))))))))))))

def piece1875 : Cert := (.split (.jump 67108335 [3,5,11,17,23,31] (.jump 100323367 [3,7,439] (.split .cap (.jump 200646735 [3,7,13] (.jump 255311743 [3,67] (.split (.jump 510623487 [3,5,7,19,29,47,1013] (.jump 1021246973 [3,11,127,233] .under)) (.jump 510623487 [3,5,7,19,29,47,1013] .under))))))) (.jump 67108335 [3,5,11,23,31] (.jump 100323367 [3,7,439] (.split .cap (.jump 200646735 [3,7,13,229] (.jump 255311743 [3,67] (.split (.jump 510623487 [3,5,7,19,29,47,1013] .under) (.jump 510623487 [3,7,19,29,47,1013] .under))))))))
theorem checked1875 : check [9492991,4194271,1994623,131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 33554167 piece1875 = true :=
  (by decide +kernel)

def piece1876 : Cert := (.split .cap (.jump 9492991 [3,7,47] (.split (.jump 18985983 [3,7,563,1531] (.jump 33554167 [3,19,31,59] piece1875)) (.jump 18985983 [3,7,563,1531] (.jump 33554167 [3,19,31,59] (.split (.jump 67108335 [3,5,7,11,17,23,31] (.jump 100323367 [3,7] (.split .cap (.jump 151887871 [3,7,13] .under)))) (.jump 67108335 [3,5,7,11,23,31] (.jump 100323367 [3,7] .under))))))))
theorem checked1876 : check [4194271,1994623,131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 5055487 piece1876 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1875)) (by decide +kernel))))

def piece1877 : Cert := (.split .cap (.jump 4194271 [5,7] (.split (.jump 5055487 [3] piece1876) (.jump 5055487 [3] (.split .cap (.jump 9492991 [3,47] (.split (.jump 18985983 [3,7,71,563,1531] (.jump 37971965 [3,19,31,59] (.jump 67108351 [3,5,11,23] .under))) (.jump 18985983 [3,7,71,563,1531] (.jump 37971965 [3,19,31,59] (.jump 67108351 [3,5,7,11,23] .under))))))))))
theorem checked1877 : check [1994623,131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 3135487 piece1877 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1876) (by decide +kernel))))

def piece1878 : Cert := (.jump 2147466687 [3,5,23,43,131] (.jump 2147483647 [] (.split (.jump 3053769343 [3,12263] (.split .cap (.jump 3210739711 [3] (.split .cap (.jump 6421479423 [3,5,7,13,9241,26981,33601,36979] .under))))) (.jump 3053769343 [3,12263] (.split .cap (.jump 3210739711 [3] (.split .cap (.jump 6421479423 [3,5,7,13,26981,33601,36979] .under))))))))
theorem checked1878 : check [1073733343,607551103,33554167,4746493,4194271,2373247,131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1073733344 piece1878 = true :=
  (by decide +kernel)

def piece1879 : Cert := (.jump 1073733343 [3,5,7,11,19,127] (.split (.jump 2147466687 [3,5,23,43,131] (.jump 2147483647 [] (.split (.jump 3053769343 [3,5,12263] (.split .cap (.jump 3210739711 [3] .under))) (.jump 3053769343 [3,5,12263] .under)))) (.jump 2147466687 [3,5,23,43,131] (.jump 2147483647 [3] (.split (.jump 3053769343 [3,5,12263] .under) (.jump 3053769343 [3,5,12263] .under))))))
theorem checked1879 : check [33554167,4746493,4194271,2373247,131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 607551104 piece1879 = true :=
  (by decide +kernel)

def piece1880 : Cert := (.jump 607551103 [3,7,19,233,1013] (.split (.jump 1073733343 [3,5,7,11,19,127] (.split piece1878 (.jump 2147466687 [3,5,23,43,131] (.jump 2147483647 [3] (.split (.jump 3053769343 [3,12263] (.split .cap (.jump 3210739711 [3] (.split .cap (.jump 6421479423 [3,5,7,13,9241,26981,33601,36979] .under))))) (.jump 3053769343 [3,12263] .under)))))) piece1879))
theorem checked1880 : check [33554167,4746493,4194271,2373247,131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 401293469 piece1880 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit checked1878 (by decide +kernel))) checked1879))

def piece1881 : Cert := (.jump 10110975 [3,5,7,47] (.jump 20221949 [3,563,1531] (.jump 33554167 [3,19,31,59,139] (.split (.jump 67108335 [3,5,11,17,23,31,173] (.jump 100323367 [3,7] (.split .cap (.jump 200646735 [3,5,7,13,31] (.jump 401293469 [3,5,7,29,67] piece1880))))) (.jump 67108335 [3,5,11,23,31,173] (.jump 100323367 [3,7] (.split .cap (.jump 200646735 [3,5,7,13,31,229] (.jump 401293469 [3,5,7,29,67] (.jump 607551103 [3,7,19,233,1013] .under))))))))))
theorem checked1881 : check [4746493,4194271,2373247,131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 5055488 piece1881 = true :=
  (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1880))))) (by decide +kernel)))))

def piece1882 : Cert := (.split (.jump 4746493 [3] (.split (.jump 5055487 [] (.split .cap piece1881)) (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,7,47] (.jump 20221949 [3,5,563,1531] (.jump 33554167 [3,19,31,59,139] (.split (.jump 67108335 [3,5,11,17,23,31] (.jump 100323367 [3,7] .under)) (.jump 67108335 [3,5,11,23,31] .under))))))))) (.jump 4746493 [3] (.split (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47] (.jump 20221949 [3,71,563,1531] (.jump 40443897 [3,19,31,59,139,173] (.jump 67108351 [3,5,11,23] .under)))))) (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47] (.jump 20221949 [3,5,71,563,1531] (.jump 40443897 [3,19,31,59,139] .under))))))))
theorem checked1882 : check [2373247,131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4194271 piece1882 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1881)) (by decide +kernel))) (by decide +kernel))

def piece1883 : Cert := (.split (.jump 5055487 [3] (.split .cap (.jump 9492991 [3,5,7,47] (.split (.jump 18985983 [3,7,563,1531] (.jump 33554167 [3,19,31,59,139] .under)) (.jump 18985983 [3,563,1531] (.jump 33554167 [3,19,31,59,139] .under)))))) (.jump 5055487 [3] (.split .cap (.jump 9492991 [3,5,47] (.split (.jump 18985983 [3,7,71,563,1531] (.jump 37971965 [3,19,31,59,139] .under)) (.jump 18985983 [3,71,563,1531] .under))))))
theorem checked1883 : check [131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4194271 piece1883 = true :=
  (by decide +kernel)

def piece1884 : Cert := (.jump 1994623 [3,7,13] (.split (.jump 2373247 [3,7] (.split .over (.jump 3135487 [3] piece1877))) (.jump 2373247 [3,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4194271 [3,7] piece1882))) (.jump 3135487 [3] (.split .cap (.jump 4194271 [3,7] piece1883)))))))
theorem checked1884 : check [131071,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048448 piece1884 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1877))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1882))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1883)))))))

def piece1885 : Cert := (.split .cap (.jump 9492991 [3,47] (.split (.jump 16777183 [3,7,563,1447] (.split (.jump 33554367 [3,5,7,19,31] (.jump 67108733 [3,5,23,29,31] .under)) (.jump 33554367 [3,7,19,31] (.jump 67108733 [3,5,23,29,31] .under)))) (.jump 16777183 [3,7,563,1447] (.split (.jump 33554367 [3,5,19,31] (.jump 67108733 [3,5,7,11,23,29,31] .under)) (.jump 33554367 [3,19,31] (.jump 67108733 [3,5,7,11,23,29,31] .under)))))))
theorem checked1885 : check [1994623,524287,524221,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 5055487 piece1885 = true :=
  (by decide +kernel)

def piece1886 : Cert := (.split (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47] (.jump 16777183 [3,563,1447] (.split (.jump 33554367 [3,5,19,31,139] (.jump 67108733 [3,5,23,29,31,173] (.jump 134217465 [3,5,7,13,19] .under))) (.jump 33554367 [3,19,31,139] (.jump 67108733 [3,5,23,29,31,173] .under))))))) (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47] (.jump 16777183 [3,563,1447] (.split (.jump 33554367 [3,5,19,31,139] (.jump 67108733 [3,5,23,29,31] .under)) (.jump 33554367 [3,5,19,31,139] .under)))))))
theorem checked1886 : check [2373247,524287,524221,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4746493 piece1886 = true :=
  (by decide +kernel)

def piece1887 : Cert := (.split .cap (.jump 5055487 [3,5,41] (.split .cap (.jump 9492991 [3,5,47] (.split (.jump 16777183 [3,563,1447] (.split (.jump 33554367 [3,5,7,19,31,139] .under) (.jump 33554367 [3,7,19,31,139] .under))) (.jump 16777183 [3,563,1447] (.split (.jump 33554367 [3,5,19,31,139] .under) (.jump 33554367 [3,19,31,139] .under))))))))
theorem checked1887 : check [524287,524221,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 3135487 piece1887 = true :=
  (by decide +kernel)

def piece1888 : Cert := (.jump 1994623 [3,7] (.split (.jump 2373247 [3,7] (.split .over (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5,41] piece1885))))) (.jump 2373247 [3,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5,41] piece1886))) (.jump 3135487 [3] piece1887)))))
theorem checked1888 : check [524287,524221,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048574 piece1888 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1885))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1886))) (checkJump (by decide +kernel) checked1887)))))

def piece1889 : Cert := (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5,41] (.split (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47] .under))) (.jump 5055487 [] (.split .cap (.jump 10110975 [3,47] .under))))))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5,41] (.split .cap (.jump 9492991 [3,47] .under))))))
theorem checked1889 : check [1994623,524221,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1889 = true :=
  (by decide +kernel)

def piece1890 : Cert := (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,41] (.split (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47] .under))) (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47] .under))))))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,41] .under))))
theorem checked1890 : check [524221,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1890 = true :=
  (by decide +kernel)

def piece1891 : Cert := (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] (.split (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,7,47,137] (.jump 20221949 [3,7,563] (.jump 40443897 [3,5,19,31,173,761] .under))))) (.jump 5055487 [] (.split .cap (.jump 10110975 [3,7,47,137] (.jump 20221949 [3,5,7,563] .under)))))))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5] (.split .cap (.jump 9492991 [3,7,47,137] (.split (.jump 18985983 [3,7,563] .under) (.jump 18985983 [3,7,563] .under))))))))
theorem checked1891 : check [1994623,1048573,524287,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1891 = true :=
  (by decide +kernel)

def piece1892 : Cert := (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3] (.split (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,7,47,137] (.jump 20221949 [3,563] .under)))) (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,7,47,137] (.jump 20221949 [3,5,563] .under)))))))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3] (.split .cap (.jump 9492991 [3,5,7,47,137] .under))))))
theorem checked1892 : check [1048573,524287,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1892 = true :=
  (by decide +kernel)

def piece1893 : Cert := (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] (.split (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47,137] .under))) (.jump 5055487 [] (.split .cap (.jump 10110975 [3,47,137] .under))))))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5] (.split .cap (.jump 9492991 [3,47,137] .under))))))
theorem checked1893 : check [1994623,524287,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1893 = true :=
  (by decide +kernel)

def piece1894 : Cert := (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] (.split (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47,137] .under))) (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,47,137] .under))))))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5] (.split .cap (.jump 9492991 [3,5,47,137] .under))))))
theorem checked1894 : check [524287,262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1894 = true :=
  (by decide +kernel)

def piece1895 : Cert := (.split (.jump 2373247 [7,13] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] .under))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5] .under))))) (.jump 2373247 [7,13] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3] .under))) (.jump 3135487 [3] .under))))
theorem checked1895 : check [262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1994623 piece1895 = true :=
  (by decide +kernel)

def piece1896 : Cert := (.jump 524287 [] (.split (.jump 1048573 [3,11,29] (.split (.jump 1994623 [3,7] (.split (.jump 2373247 [5,7,13] piece1891) (.jump 2373247 [5,7,13] piece1892))) (.jump 1994623 [3,7] (.split (.jump 2373247 [3,7,13] piece1893) (.jump 2373247 [3,7,13] piece1894))))) (.jump 1048575 [3,11,29] (.jump 1994623 [3,7] piece1895))))
theorem checked1896 : check [262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524222 piece1896 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1891) (checkJump (by decide +kernel) checked1892))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1893) (checkJump (by decide +kernel) checked1894))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1895))))

def piece1897 : Cert := (.jump 315967 [3] (.split .cap (.jump 524221 [3,5] (.split (.jump 524287 [] (.split (.jump 1048573 [3,11,17,29] (.split .over piece1888)) (.jump 1048575 [3,11,17,29] (.jump 1994623 [3,7] (.split (.jump 2373247 [3,7] piece1889) (.jump 2373247 [3,7] piece1890)))))) piece1896))))
theorem checked1897 : check [262111,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 262112 piece1897 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1888)) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1889) (checkJump (by decide +kernel) checked1890)))))) checked1896))))

def piece1898 : Cert := (.jump 2373247 [5,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] (.split (.jump 5055487 [] (.split .cap (.jump 10110975 [3,5,7,47] .under))) (.jump 5055487 [] .under))))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5] .under)))))
theorem checked1898 : check [2096893,1994623,1048573,1048447,524287,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2096894 piece1898 = true :=
  (by decide +kernel)

def piece1899 : Cert := (.split (.jump 2373247 [5,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] .under))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5] .under))))) (.jump 2373247 [5,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3] .under))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3] .under))))))
theorem checked1899 : check [1048573,1048447,524287,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2096893 piece1899 = true :=
  (by decide +kernel)

end Five
