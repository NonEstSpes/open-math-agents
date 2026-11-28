import FiveShard16
namespace Five
open Search243
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def piece1700 : Cert := (.split (.jump 3371007 [3,5,7,11,233] (.jump 4194271 [3,5,113] (.split (.jump 5947663 [3,5] (.split .cap (.jump 11895327 [3,7,47] (.jump 23790653 [3,5,7,113] .under)))) (.jump 5947663 [3,5] (.split .cap (.jump 11895327 [3,7,47] (.jump 23790653 [3,5,7,71,113] .under))))))) (.jump 3371007 [3,7,11,19,233] (.jump 4194271 [3,5,113] (.split (.jump 5947663 [3,5] (.split .cap (.jump 9635683 [3,5,7,47] (.split .under (.jump 19271367 [3,5,7,113] .under))))) (.jump 5947663 [3,5] (.split .cap (.jump 9635683 [3,5,7,47] .under)))))))
theorem checked1700 : check [149503,131071,16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 1685503 piece1700 = true :=
  (by decide +kernel)

def piece1701 : Cert := (.split (.jump 1048573 [3,5,11,13,17,71,163] (.split .over (.jump 1118113 [3] (.split .cap (.jump 1685503 [3,5,13,23] (.split .over (.jump 3371007 [3,7,11,19,233] (.jump 4194271 [3,5,113] (.split .over (.jump 5947663 [3,5] (.split .cap (.jump 9635683 [3,5,7,47] piece1699)))))))))))) (.jump 1048575 [3,5,11,13,17,71,163] (.jump 1118113 [3] (.split .cap (.jump 1685503 [3,5,13,23] piece1700)))))
theorem checked1701 : check [149503,131071,16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 524287 piece1701 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1699)))))))))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1700)))))

def piece1702 : Cert := (.split (.jump 1685503 [3,13] (.split (.jump 3371007 [3,5,7,233] (.jump 4194271 [3,5,113] (.split (.jump 8388543 [3,7,23] .under) (.jump 8388543 [3,7,23] .under)))) (.jump 3371007 [3,5,7,11,19,233] (.jump 4194271 [3,5,113] .under)))) (.jump 1685503 [3,13] (.split (.jump 3371007 [3,5,7,233] (.jump 4194271 [3,5,113] .under)) (.jump 3371007 [3,5,7,11,19,233] .under))))
theorem checked1702 : check [854683,524287,131071,16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 1048573 piece1702 = true :=
  (by decide +kernel)

def piece1703 : Cert := (.split (.jump 1118113 [3] (.split .cap (.jump 1685503 [3,5,13,523] (.split (.jump 3371007 [3,5,7,11,41,233] (.jump 4194271 [3,5,29,113] .under)) (.jump 3371007 [3,5,7,11,19,31,41,233] (.jump 4194271 [3,5,29,113] .under)))))) (.jump 1118113 [3] (.split .cap (.jump 1685503 [3,5,13,523] (.split (.jump 3371007 [3,5,7,11,41,233] .under) (.jump 3371007 [3,5,7,11,19,31,41,233] .under))))))
theorem checked1703 : check [524287,131071,16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 1048573 piece1703 = true :=
  (by decide +kernel)

def piece1704 : Cert := (.split (.jump 1685503 [3,13,17] (.split (.jump 3371007 [3,5,7,233] .under) (.jump 3371007 [3,5,7,11,19,233] .under))) (.jump 892351 [] (.split .cap (.jump 1118113 [3,13,17] (.split .cap (.jump 1685503 [3,5,13,523] (.split (.jump 3371007 [3,5,7,11,41,233] .under) (.jump 3371007 [3,5,7,11,19,31,41,233] .under))))))))
theorem checked1704 : check [131071,16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 854683 piece1704 = true :=
  (by decide +kernel)

def piece1705 : Cert := (.jump 223087 [3,7,131] (.split .cap (.jump 388111 [3,5,11,241] (.split .cap (.jump 524287 [3,5,19,23] (.split (.jump 854683 [3,5,11,71,163] (.split (.jump 1048573 [3,13,17] piece1702) (.jump 892351 [] (.split .cap (.jump 1048573 [3,13,17] piece1703))))) (.jump 854683 [3,5,11,71,163] piece1704)))))))
theorem checked1705 : check [131071,16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 149504 piece1705 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1702) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1703))))) (checkJump (by decide +kernel) checked1704)))))))

def piece1706 : Cert := (.split (.jump 1118113 [3] (.split .cap (.jump 1685503 [3,5,13,23] (.split (.jump 3371007 [3,5,7,11,233] .under) (.jump 3371007 [3,5,7,11,19,233] .under))))) (.jump 1118113 [3] (.split .cap (.jump 1685503 [3,5,13,23] (.split (.jump 3371007 [3,5,7,11,233] .under) (.jump 3371007 [3,7,11,19,233] .under))))))
theorem checked1706 : check [524287,149503,16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 1048573 piece1706 = true :=
  (by decide +kernel)

def piece1707 : Cert := (.split (.jump 1048573 [3,17] (.split (.jump 1685503 [3,13] .under) (.jump 1685503 [3,13] .under))) (.jump 892351 [] (.split .cap (.jump 1048573 [3,17] (.split (.jump 1118113 [3] (.split .cap (.jump 1685503 [3,5,13,523] .under))) (.jump 1118113 [3] (.split .cap (.jump 1685503 [3,5,13,523] .under))))))))
theorem checked1707 : check [524287,16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 854683 piece1707 = true :=
  (by decide +kernel)

def piece1708 : Cert := (.jump 223087 [3,7,131] (.split .cap (.jump 388111 [3,5,241] (.split .cap (.jump 524287 [3,5,19,23] (.split (.jump 854683 [3,5,11,71,163] piece1707) (.jump 854683 [3,5,11,71,163] (.split (.jump 1685503 [3,13,17] .under) (.jump 892351 [] (.split .cap (.jump 1118113 [3,17] .under)))))))))))
theorem checked1708 : check [16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 149504 piece1708 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1707) (by decide +kernel)))))))

def piece1709 : Cert := (.split (.jump 149503 [3] (.split (.jump 299007 [3,5,7,11,131] (.jump 388111 [3] (.split .cap (.jump 524287 [3,5,19] piece1701)))) piece1705)) (.jump 149503 [3] (.split (.jump 299007 [3,5,7,131] (.jump 388111 [3] (.split .cap (.jump 524287 [3,5,19] (.split (.jump 1048573 [3,5,11,17,71,163] piece1706) (.jump 1048575 [3,5,11,17,71,163] (.jump 1118113 [3] (.split .cap (.jump 1685503 [3,5,13,23] .under))))))))) piece1708)))
theorem checked1709 : check [16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1709 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1701)))) checked1705)) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1706) (by decide +kernel)))))) checked1708)))

def piece1710 : Cert := (.split (.jump 131071 [3,7] (.split (.jump 262143 [3,5,7,11,131,167] (.jump 388111 [3] (.split .cap (.jump 524287 [3,19] (.split .over piece1684))))) (.jump 262143 [3,5,7,131,167] (.jump 388111 [3] (.split .cap (.jump 524287 [3,19] piece1685)))))) (.jump 131071 [3,7] piece1709))
theorem checked1710 : check [16381,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 120157 piece1710 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1684))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1685)))))) (checkJump (by decide +kernel) checked1709))

def piece1711 : Cert := (.split (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] (.split (.jump 2373247 [3,5,7] (.split (.jump 4194271 [5,7,11,41] .under) (.jump 4194271 [5,7,11,41] .under))) (.jump 2373247 [3,5,7] (.split (.jump 4194271 [3,7,11,19,41] .under) (.jump 4194271 [3,7,11,19,41] .under))))))) (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] (.split (.jump 2373247 [3,7] .under) (.jump 2373247 [3,7] .under))))))
theorem checked1711 : check [524287,524221,262111,131071,18541,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 1048573 piece1711 = true :=
  (by decide +kernel)

def piece1712 : Cert := (.split (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] (.split (.jump 2373247 [3,5,7,13] .under) (.jump 2373247 [3,5,7,13] .under))))) (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] (.split (.jump 2373247 [3,7,13] .under) (.jump 2373247 [3,7,13] .under))))))
theorem checked1712 : check [524287,262111,131071,18541,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 1048573 piece1712 = true :=
  (by decide +kernel)

def piece1713 : Cert := (.split (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13,17,29,163] piece1711) (.jump 1048575 [3,5,11,13,17,29,163] (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] .under)))))) (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13,29,163] piece1712) (.jump 1048575 [3,5,11,13,29,163] (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] .under)))))))
theorem checked1713 : check [262111,131071,18541,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 524221 piece1713 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1711) (by decide +kernel))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1712) (by decide +kernel))))

def piece1714 : Cert := (.split (.jump 1048573 [13] (.split (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] .under))) (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] .under))))) (.jump 1048573 [13] (.split (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] .under))) (.jump 1118113 [3] (.split .cap (.jump 1685503 [3] .under))))))
theorem checked1714 : check [524287,131071,18541,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 1048447 piece1714 = true :=
  (by decide +kernel)

def piece1715 : Cert := (.split (.jump 524221 [3,5] (.split (.jump 524287 [] (.split (.jump 1048573 [3,5,11,17,29,163] .under) (.jump 1048575 [3,5,11,17,29,163] .under))) (.jump 524287 [] (.split (.jump 1048573 [3,5,11,29,163] .under) (.jump 1048575 [3,5,11,29,163] .under))))) (.jump 524223 [3,5] (.jump 524287 [3] (.split (.jump 1048447 [3,5,11,29,163] .under) (.jump 1048447 [3,5,11,29,163] .under)))))
theorem checked1715 : check [18541,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 262111 piece1715 = true :=
  (by decide +kernel)

def piece1716 : Cert := (.jump 46831 [] (.split .cap (.jump 93663 [3,5,7] (.jump 131071 [3,7] (.split (.jump 262111 [3,7,23,131] (.split (.jump 524221 [3,5,11] piece1713) (.jump 524223 [3,5,11] (.jump 524287 [3] (.split (.jump 1048447 [3,5,11,29,163] piece1714) (.jump 1048447 [3,5,11,29,163] .under)))))) (.jump 262111 [3,7,23,131] piece1715))))))
theorem checked1716 : check [18541,8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 37083 piece1716 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1713) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1714) (by decide +kernel)))))) (checkJump (by decide +kernel) checked1715))))))

def piece1717 : Cert := (.split (.jump 149503 [3] (.split (.jump 262111 [3,5,7,131] (.split (.jump 388111 [3,5,11] .under) (.jump 388111 [3,5,11] .under))) (.jump 223087 [3,7,131] (.split .cap (.jump 262111 [3,5] .under))))) (.jump 149503 [3] (.split (.jump 262111 [3,5,7,131] .under) (.jump 223087 [3,7,131] .under))))
theorem checked1717 : check [8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1717 = true :=
  (by decide +kernel)

def piece1718 : Cert := (.split (.jump 131071 [3,7] (.split (.jump 262111 [3,7,19,131] (.split (.jump 524221 [3,5,11] .under) (.jump 524223 [3,5,11] .under))) (.jump 262111 [3,7,19,131] .under))) (.jump 120157 [3,7] (.split (.jump 131071 [3] (.split (.jump 262111 [3,5,7,131,167] .under) (.jump 262111 [3,5,7,131,167] .under))) (.jump 131071 [3] piece1717))))
theorem checked1718 : check [8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 74167 piece1718 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1717))))

def piece1719 : Cert := (.split (.jump 18541 [3] (.split .over (.jump 37083 [3,5,7,181] (.jump 46831 [3,5] (.split .cap (.jump 74167 [3,5,7,43] (.split (.jump 131071 [3,7] piece1680) (.jump 120157 [3,7] piece1710)))))))) (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11] piece1716) (.jump 37083 [3,5,7] (.jump 46831 [3,5] (.split .cap (.jump 74167 [3,5,7,43] piece1718)))))))
theorem checked1719 : check [8191,2927,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1719 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1680) (checkJump (by decide +kernel) checked1710)))))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1716) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1718)))))))

def piece1720 : Cert := (.split (.jump 18687 [3,5,17,23] (.jump 37373 [3,5,7] (.jump 46831 [] (.split .cap (.jump 93663 [3,5,7,41] (.jump 131071 [3,7] (.split (.jump 262143 [3,5,7,11,131] .under) (.jump 262143 [3,5,7,131] .under)))))))) (.jump 18541 [3,5,17,23] (.split (.jump 37083 [3,5,7,11] (.jump 46831 [] (.split .cap (.jump 93663 [3,5] .under)))) (.jump 37083 [3,5,7] (.jump 46831 [3,5] (.split .cap (.jump 74167 [3,5,7,43] .under)))))))
theorem checked1720 : check [2927,823,191,127,103,73,61,37,31,19,13,7,5] 9343 piece1720 = true :=
  (by decide +kernel)

def piece1721 : Cert := (.split (.jump 262111 [3,131] (.split (.jump 315967 [3,5,11] (.split .cap (.jump 524221 [3,5] .under))) (.jump 315967 [3,5,11] (.split .cap (.jump 524287 [3,5] .under))))) (.jump 262111 [3,131] (.split (.jump 315967 [3,5] (.split .cap (.jump 524221 [3,5] .under))) (.jump 315967 [3,5] .under))))
theorem checked1721 : check [15493,9343,8191,4937,823,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1721 = true :=
  (by decide +kernel)

def piece1722 : Cert := (.jump 315967 [3,5] (.split .cap (.jump 388111 [] (.split .cap (.jump 524287 [3,19] (.split (.jump 1048573 [3,5,13,17,97] (.split (.jump 2097147 [3,5,7,13,233,331] (.jump 4194271 [3,5,7,41,113] .under)) (.jump 2097147 [3,7,13,233,331] (.jump 4194271 [3,5,7,41,113] .under)))) (.jump 1048575 [3,5,13,17,97] (.jump 2097149 [3,7,13,233,331] .under))))))))
theorem checked1722 : check [131071,31231,16381,9343,8191,4937,823,191,127,103,73,61,37,31,19,13,7,5] 262143 piece1722 = true :=
  (by decide +kernel)

def piece1723 : Cert := (.split (.jump 262143 [3,5,11,13,131] piece1722) (.jump 262143 [3,5,13,131] (.jump 315967 [3,5] (.split .cap (.jump 388111 [] (.split .cap (.jump 524287 [3,19] (.split (.jump 1048573 [3,5,17,97] (.split (.jump 2097147 [3,5,7,13,233,331] .under) (.jump 2097147 [3,7,13,233,331] .under))) (.jump 1048575 [3,5,17,97] .under)))))))))
theorem checked1723 : check [31231,16381,9343,8191,4937,823,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1723 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1722) (by decide +kernel))

def piece1724 : Cert := (.jump 62463 [3,5,7,29,181] (.jump 124925 [3,7,11,41] (.jump 131071 [3,7,11] (.split (.jump 262143 [3,5,11,131,157] (.jump 315967 [3,5] (.split .cap (.jump 388111 [3] (.split .cap (.jump 499711 [3] .under)))))) (.jump 262143 [3,5,131,157] (.jump 315967 [3,5] (.split .cap (.jump 388111 [3] .under))))))))
theorem checked1724 : check [16381,9343,8191,4937,823,191,127,103,73,61,37,31,19,13,7,5] 31232 piece1724 = true :=
  (by decide +kernel)

def piece1725 : Cert := (.split (.jump 31231 [3,5,7] (.split (.jump 62463 [3,5,7,181] (.jump 124925 [3,7,11,41] (.jump 131071 [3,7] piece1723))) piece1724)) (.jump 31231 [3,5,7] (.split (.jump 62463 [3,5,7] (.jump 124925 [3,7,11,41] (.jump 131071 [3] (.split (.jump 262111 [3,5,13,131] .under) (.jump 262111 [3,5,13,131] .under))))) (.jump 62463 [3,5,7,29] (.jump 124925 [3,7,11,41] (.jump 131071 [3,11] (.split (.jump 262111 [3,5,131,157] .under) (.jump 262111 [3,5,131,157] .under))))))))
theorem checked1725 : check [9343,8191,4937,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1725 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1723))) checked1724)) (by decide +kernel))

def piece1726 : Cert := (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7,43] (.jump 131049 [3,7,11,41] (.jump 131071 [] (.split (.jump 149503 [] (.split (.jump 299007 [3,5,11,131] .under) (.jump 223087 [3,131] .under))) (.jump 149503 [] (.split (.jump 299007 [3,5,131] .under) (.jump 223087 [3,131] .under)))))))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7,43] (.jump 131049 [3,7,11,41] .under))))
theorem checked1726 : check [15493,8191,4937,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1726 = true :=
  (by decide +kernel)

def piece1727 : Cert := (.split (.jump 31231 [3,7] (.split (.jump 62463 [3,5,7,11,181] (.jump 124925 [3,11] (.jump 131071 [7] (.split (.jump 262143 [3,11,13,23,131] .under) (.jump 262143 [3,13,23,131] .under))))) (.jump 62463 [3,5,7,11,29,181] (.jump 124925 [3,11] (.jump 131071 [7,11] (.split (.jump 262143 [3,5,11,23,131] .under) (.jump 262143 [3,5,23,131] .under))))))) (.jump 31231 [3,7] (.split (.jump 62463 [3,5,7,43,181] (.jump 74167 [3,7] (.split (.jump 131071 [3,7,11] .under) (.jump 131071 [3,7,11] .under)))) (.jump 62463 [3,5,7,29,43,181] (.jump 74167 [3,7] (.split (.jump 131071 [3,7,11] .under) (.jump 131071 [3,7,11] .under)))))))
theorem checked1727 : check [16381,8191,4937,823,191,127,103,73,61,37,31,19,13,7,5] 18541 piece1727 = true :=
  (by decide +kernel)

def piece1728 : Cert := (.split (.jump 31231 [3,7] (.split (.jump 62463 [3,5,7,11] (.jump 124925 [3,7,11] .under)) (.jump 62463 [3,5,7,11,29] (.jump 124925 [3,7,11] .under)))) (.jump 31231 [3,7] (.split (.jump 62463 [3,5,7,43] (.jump 74167 [3,7] (.split (.jump 131071 [3,11] .under) (.jump 131071 [3,7,11] .under)))) (.jump 62463 [3,5,7,29,43] (.jump 74167 [3,7] .under)))))
theorem checked1728 : check [8191,4937,823,191,127,103,73,61,37,31,19,13,7,5] 18541 piece1728 = true :=
  (by decide +kernel)

def piece1729 : Cert := (.split (.jump 15493 [3,17] (.split (.jump 16381 [] (.split .over (.jump 32763 [3,5,7] (.jump 65525 [3,5,7] (.jump 131049 [3,7,11,41] (.jump 131071 [3] piece1721)))))) (.jump 16381 [3,5] piece1725))) (.jump 15493 [3,17] (.split (.jump 16381 [] piece1726) (.jump 16381 [3,5] (.split (.jump 18541 [3] piece1727) (.jump 18541 [3] piece1728))))))
theorem checked1729 : check [8191,4937,823,191,127,103,73,61,37,31,19,13,7,5] 9343 piece1729 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1721)))))) (checkJump (by decide +kernel) checked1725))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1726) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1727) (checkJump (by decide +kernel) checked1728))))))

def piece1730 : Cert := (.jump 15493 [3,17] (.split (.jump 30987 [3,5,7] (.jump 61973 [3,5,7,43] .under)) (.jump 18541 [3,5] (.split (.jump 31231 [3,7] (.split (.jump 62463 [3,5,7,11] .under) (.jump 62463 [3,5,7,11,29] .under))) (.jump 31231 [3,7] (.split (.jump 62463 [3,5,7,43] .under) (.jump 62463 [3,5,7,29,43] .under)))))))
theorem checked1730 : check [4937,823,191,127,103,73,61,37,31,19,13,7,5] 9344 piece1730 = true :=
  (by decide +kernel)

def piece1731 : Cert := (.split (.jump 9343 [5] piece1729) (.jump 9343 [5] (.split (.jump 15493 [3,17] (.split (.jump 30987 [3,5,7] (.jump 61973 [3,5,7] (.jump 123945 [3,11,41] .under))) (.jump 30987 [3,5,7] (.jump 31231 [3] (.split (.jump 62463 [3,5,7] (.jump 124925 [3,7,11,41] .under)) (.jump 62463 [3,5,7,29] .under)))))) piece1730)))
theorem checked1731 : check [4937,823,191,127,103,73,61,37,31,19,13,7,5] 8191 piece1731 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1729) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1730)))

def piece1732 : Cert := (.split (.jump 262143 [3,11,131] (.jump 524285 [3,5,11,19] (.jump 524287 [] (.split (.jump 1048573 [3,5,11,13] (.split (.jump 1572607 [3,331] .under) (.jump 1572607 [3,331] .under))) (.jump 1048575 [3,5,11,13] (.jump 1572607 [3,331] .under)))))) (.jump 262143 [3,131] (.jump 524285 [3,5,11,19] (.jump 524287 [] (.split (.jump 1048573 [3,5,11] .under) (.jump 1048575 [3,5,11] .under))))))
theorem checked1732 : check [16381,15493,9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1732 = true :=
  (by decide +kernel)

def piece1733 : Cert := (.split (.jump 262111 [3,7,131] (.split (.jump 524221 [3,5,11] (.split (.jump 524287 [3] (.split (.jump 786271 [3,5,11] .under) (.jump 786271 [3,5,11] .under))) (.jump 524287 [3] (.split (.jump 786271 [3,5,11] .under) (.jump 786271 [3,5,11] .under))))) (.jump 524223 [3,5,11] .under))) (.jump 262111 [3,7,131] (.split (.jump 524221 [3,5] .under) (.jump 524223 [3,5] .under))))
theorem checked1733 : check [24571,15493,9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1733 = true :=
  (by decide +kernel)

def piece1734 : Cert := (.split (.jump 24571 [3,5] (.split .over (.jump 49143 [3,5,7,181] (.jump 98285 [3,41] (.jump 131071 [7,41] piece1732))))) (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,157] (.jump 98285 [3,7,41] (.jump 131071 [3,7,41] piece1733))) (.jump 49143 [3,5,7] (.jump 98285 [3,7,41] (.jump 131071 [3,7,41] (.split (.jump 262111 [3,131] .under) (.jump 262111 [3,131] .under))))))))
theorem checked1734 : check [15493,9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1734 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1732))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1733))) (by decide +kernel))))

def piece1735 : Cert := (.split (.jump 1685503 [3,13,331] (.split (.jump 3371007 [3,5,7,11,41,233] (.jump 4194271 [3,5,7,113] (.split (.jump 6241033 [3,5,7] .under) (.jump 6241033 [3,5,7] .under)))) (.jump 3371007 [3,5,7,11,19,41,233] (.jump 4194271 [3,5,7,113] (.split (.jump 6241033 [3,5,7] .under) (.jump 6241033 [3,5,7] .under)))))) (.jump 1685503 [3,13,331] (.split (.jump 3371007 [3,5,7,11,41,233] (.jump 4194271 [3,5,7,113] .under)) (.jump 3371007 [3,7,11,19,41,233] (.jump 4194271 [3,5,7,113] .under)))))
theorem checked1735 : check [524287,131071,31231,24571,16381,9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 1048573 piece1735 = true :=
  (by decide +kernel)

def piece1736 : Cert := (.split .cap (.jump 524287 [3,5,19] (.split (.jump 786271 [3,5,11] (.split .cap (.jump 1048573 [3,13,17,71,97] piece1735))) (.jump 786271 [3,5,11] (.split .cap (.jump 1572543 [3,13,17,71,97,331] (.jump 1685503 [3] (.split (.jump 3371007 [3,5,7,11,41,233] .under) (.jump 3371007 [3,7,11,19,41,233] .under)))))))))
theorem checked1736 : check [131071,31231,24571,16381,9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 388111 piece1736 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1735))) (by decide +kernel))))

def piece1737 : Cert := (.jump 388111 [3,5] (.split .cap (.jump 524287 [3,5,19] (.split (.jump 786271 [3,5,11] (.split .cap (.jump 1048573 [3,17,71,97] (.split (.jump 1685503 [3,13,331] .under) (.jump 1685503 [3,13,331] .under))))) (.jump 786271 [3,5,11] (.split .cap (.jump 1572543 [3,13,17,71,97,331] .under)))))))
theorem checked1737 : check [31231,24571,16381,9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 262143 piece1737 = true :=
  (by decide +kernel)

def piece1738 : Cert := (.jump 131071 [3,7,11] (.split (.jump 262143 [3,5,7,11,131,157] (.jump 388111 [3,5] (.split .cap (.jump 499711 [3,5,223] (.split (.jump 524287 [3,19] (.split (.jump 786271 [3,5,11] .under) (.jump 786271 [3,5,11] .under))) (.jump 524287 [3,19] .under)))))) (.jump 262143 [3,5,7,131,157] (.jump 388111 [3,5] .under))))
theorem checked1738 : check [24571,16381,9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 124925 piece1738 = true :=
  (by decide +kernel)

def piece1739 : Cert := (.split (.jump 62463 [3,5,7,181] (.jump 124925 [3,7,41] (.jump 131071 [3,7] (.split (.jump 262143 [3,5,7,11,13,131] (.jump 388111 [3,5] (.split .cap (.jump 524287 [3,5,11,19] .under)))) (.jump 262143 [3,5,7,13,131] (.jump 388111 [3,5] .under)))))) (.jump 62463 [3,5,7,29,181] (.jump 124925 [3,5,7,41] (.jump 131071 [3,7,11] (.split (.jump 262143 [3,5,7,11,131,157] .under) (.jump 262143 [3,5,7,131,157] .under))))))
theorem checked1739 : check [16381,9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 31231 piece1739 = true :=
  (by decide +kernel)

def piece1740 : Cert := (.split (.jump 62463 [3,5,7,157] (.jump 124925 [3,7,41] (.jump 131071 [3] (.split (.jump 262111 [3,5,7,13,131] (.split (.jump 388111 [3,5,11] .under) (.jump 388111 [3,5,11] .under))) (.jump 262111 [3,5,7,13,131] .under))))) (.jump 62463 [3,5,7,29,157] (.jump 124925 [3,5,7,41] (.jump 131071 [3,11] (.split (.jump 262111 [3,5,7,131,157] .under) (.jump 262111 [3,5,7,131,157] .under))))))
theorem checked1740 : check [24571,9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 31231 piece1740 = true :=
  (by decide +kernel)

def piece1741 : Cert := (.split (.jump 24571 [3,5] (.split (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,157,181] (.jump 124925 [3,7,41] (.jump 131071 [3,7] (.split (.jump 262143 [3,5,7,11,13,131] (.jump 388111 [3,5] piece1736)) (.jump 262143 [3,5,7,13,131] piece1737))))) (.jump 62463 [3,5,7,29,157,181] (.jump 124925 [3,5,7,41] piece1738)))) (.jump 31231 [3,5] piece1739))) (.jump 24571 [3,5] (.split (.jump 31231 [3,5] piece1740) (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7] (.jump 124925 [3,7,41] (.jump 131071 [3] (.split (.jump 262111 [3,5,7,13,131] .under) (.jump 262111 [3,5,7,13,131] .under))))) (.jump 62463 [3,5,7,29] (.jump 124925 [3,5,7,41] .under)))))))
theorem checked1741 : check [9343,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1741 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1736)) (checkJump (by decide +kernel) checked1737))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1738)))) (checkJump (by decide +kernel) checked1739))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1740) (by decide +kernel))))

def piece1742 : Cert := (.split (.jump 131071 [7,41] (.split (.jump 262143 [3,7,11,131,167] .under) (.jump 262143 [3,7,131,167] .under))) (.jump 131071 [7,41] (.split (.jump 149503 [] (.split (.jump 299007 [3,5,7,11,131] .under) (.jump 223087 [3,7,131] .under))) (.jump 149503 [] (.split (.jump 299007 [3,5,7,131] .under) (.jump 223087 [3,7,131] .under))))))
theorem checked1742 : check [24571,16381,15493,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 120157 piece1742 = true :=
  (by decide +kernel)

def piece1743 : Cert := (.split (.jump 24571 [3] (.split (.jump 49143 [3,5,7,157,181] (.jump 98285 [3,43] (.jump 120157 [3,7] piece1742))) (.jump 49143 [3,5,7,181] (.jump 98285 [3,43] (.jump 120157 [3,7] (.split .under (.jump 131071 [7,41] .under))))))) (.jump 24571 [3] (.split (.jump 49143 [3,5,7,157] (.jump 98285 [3,7,43] (.jump 120157 [3,7] .under))) (.jump 49143 [3,5,7] (.jump 98285 [3,7,43] .under)))))
theorem checked1743 : check [15493,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1743 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1742))) (by decide +kernel))) (by decide +kernel))

def piece1744 : Cert := (.jump 31231 [5] (.split (.jump 62463 [3,5,7,11,157,181] (.jump 124925 [3,7] (.jump 131071 [7] (.split (.jump 262143 [3,7,11,13,23,131] (.jump 524285 [3,5,19] .under)) (.jump 262143 [3,7,13,23,131] .under))))) (.jump 62463 [3,5,7,11,29,157,181] (.jump 124925 [3,5,7] (.jump 131071 [7,11] (.split (.jump 262143 [3,5,7,11,23,131] .under) (.jump 262143 [3,5,7,23,131] .under)))))))
theorem checked1744 : check [24571,18541,16381,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 24572 piece1744 = true :=
  (by decide +kernel)

def piece1745 : Cert := (.split (.jump 131071 [3,7] (.split (.jump 262143 [3,7,11,13,19,131] .under) (.jump 262143 [3,7,13,19,131] .under))) (.jump 120157 [3,7] (.split (.jump 131071 [3,7] (.split (.jump 262143 [3,5,7,11,13,131,167] .under) (.jump 262143 [3,5,7,13,131,167] .under))) (.jump 131071 [3,7] (.split (.jump 149503 [3] (.split (.jump 299007 [3,5,7,11,13,131] .under) (.jump 223087 [3,7,131] .under))) (.jump 149503 [3] .under))))))
theorem checked1745 : check [31231,24571,16381,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 74167 piece1745 = true :=
  (by decide +kernel)

def piece1746 : Cert := (.split (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,43,157,181] (.jump 74167 [3,7] piece1745)) (.jump 62463 [3,5,7,29,43,157,181] (.jump 74167 [3,7] (.split (.jump 131071 [3,5,7,11] .under) (.jump 120157 [3,5,7] .under)))))) (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,43,181] (.jump 74167 [3,7] (.split (.jump 131071 [3,7] .under) (.jump 120157 [3,7] .under)))) (.jump 62463 [3,5,7,29,43,181] (.jump 74167 [3,7] (.split (.jump 131071 [3,5,7,11] .under) (.jump 120157 [3,5,7] .under)))))))
theorem checked1746 : check [16381,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 24571 piece1746 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1745)) (by decide +kernel))) (by decide +kernel))

def piece1747 : Cert := (.split (.jump 24571 [3] (.split piece1744 (.jump 31231 [5] (.split (.jump 62463 [3,5,7,11,181] (.jump 124925 [3,7] (.jump 131071 [7] (.split (.jump 262143 [3,11,13,23,131] .under) (.jump 262143 [3,13,23,131] .under))))) (.jump 62463 [3,5,7,11,29,181] (.jump 124925 [3,5,7] .under)))))) (.jump 24571 [3] piece1746))
theorem checked1747 : check [16381,8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 18541 piece1747 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit checked1744 (by decide +kernel))) (checkJump (by decide +kernel) checked1746))

def piece1748 : Cert := (.split (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,43,157] (.jump 74167 [3,7] (.split (.jump 131071 [3,7] .under) (.jump 120157 [3,7] .under)))) (.jump 62463 [3,5,7,29,43,157] (.jump 74167 [3,7] (.split (.jump 131071 [3,5,7,11] .under) (.jump 120157 [3,5,7] .under)))))) (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,43] (.jump 74167 [3,7] (.split (.jump 131071 [3,7] .under) (.jump 120157 [3,7] .under)))) (.jump 62463 [3,5,7,29,43] (.jump 74167 [3,7] .under)))))
theorem checked1748 : check [8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 24571 piece1748 = true :=
  (by decide +kernel)

def piece1749 : Cert := (.split (.jump 24571 [3] (.split (.jump 31231 [5] (.split (.jump 62463 [3,5,7,11,157] (.jump 124925 [3,7] .under)) (.jump 62463 [3,5,7,11,29,157] (.jump 124925 [3,5,7] .under)))) (.jump 31231 [5] (.split (.jump 62463 [3,5,7,11] (.jump 124925 [3,7] .under)) (.jump 62463 [3,5,7,11,29] (.jump 124925 [3,5,7] .under)))))) (.jump 24571 [3] piece1748))
theorem checked1749 : check [8191,6143,823,191,127,103,73,61,37,31,19,13,7,5] 18541 piece1749 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1748))

def piece1750 : Cert := (.split (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,157] (.jump 98285 [3,41] .under)) (.jump 49143 [3,5,7] (.jump 98285 [3,41] .under)))) (.jump 24571 [3,5] (.split (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,157] (.jump 124925 [3,7,41] .under)) (.jump 62463 [3,5,7,29,157] (.jump 124925 [3,5,7,41] .under)))) (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7] (.jump 124925 [3,7,41] .under)) (.jump 62463 [3,5,7,29] .under))))))
theorem checked1750 : check [9343,6143,823,191,127,103,73,61,37,31,19,13,7,5] 15493 piece1750 = true :=
  (by decide +kernel)

def piece1751 : Cert := (.split (.jump 24571 [3] (.split (.jump 31231 [5] (.split (.jump 62463 [3,5,7,11,157] .under) (.jump 62463 [3,5,7,11,29,157] .under))) (.jump 31231 [5] (.split (.jump 62463 [3,5,7,11] .under) (.jump 62463 [3,5,7,11,29] .under))))) (.jump 24571 [3] (.split (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,43,157] .under) (.jump 62463 [3,5,7,29,43,157] .under))) (.jump 31231 [3,5] (.split (.jump 62463 [3,5,7,43] .under) (.jump 62463 [3,5,7,29,43] .under))))))
theorem checked1751 : check [6143,823,191,127,103,73,61,37,31,19,13,7,5] 18541 piece1751 = true :=
  (by decide +kernel)

def piece1752 : Cert := (.split (.jump 9343 [5] (.split (.jump 15493 [3,17] (.split (.jump 16381 [] piece1734) (.jump 16381 [3,5] piece1741))) (.jump 15493 [3,17] (.split (.jump 16381 [] piece1743) (.jump 16381 [3,5] (.split (.jump 18541 [3] piece1747) (.jump 18541 [3] piece1749))))))) (.jump 9343 [5] (.split (.jump 15493 [3,17] piece1750) (.jump 15493 [3,17] (.split (.jump 24571 [3] (.split (.jump 49143 [3,5,7,157] (.jump 98285 [3,43] .under)) (.jump 49143 [3,5,7] .under))) (.jump 18541 [3,5] piece1751))))))
theorem checked1752 : check [6143,823,191,127,103,73,61,37,31,19,13,7,5] 8191 piece1752 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1734) (checkJump (by decide +kernel) checked1741))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1743) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1747) (checkJump (by decide +kernel) checked1749))))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1750) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1751))))))

def piece1753 : Cert := (.split (.jump 19751 [3,5] (.split (.jump 39503 [3,5,7,181] (.jump 79005 [3,5,41,199] (.jump 131071 [3,7,41] .under))) (.jump 36671 [3,5,7,181] (.split .cap (.jump 39503 [3] (.split (.jump 79007 [3,5,41] (.jump 131071 [3,7,41] .under)) (.jump 79007 [3,5,23,29,41,71] (.jump 92957 [41] .under)))))))) (.jump 19751 [3,5] (.split (.jump 39503 [3,5,7] (.jump 79005 [3,5,7,41,199] .under)) (.jump 36671 [3,5,7] (.split .cap (.jump 39503 [3] (.split (.jump 79007 [3,5,7,41] .under) (.jump 79007 [3,5,7,23,29,41,71] .under))))))))
theorem checked1753 : check [15493,9343,8191,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1753 = true :=
  (by decide +kernel)

def piece1754 : Cert := (.split (.jump 36671 [3,7,181] (.split .cap (.jump 39503 [3] (.split (.jump 79007 [3,5,7,41] (.jump 131071 [3,7] .under)) (.jump 48767 [3] (.split (.jump 97535 [3,5,7,41] .under) (.jump 97535 [3,5,7,23,29,41,71] .under))))))) (.jump 36671 [3,7,181] (.split .cap (.jump 39503 [3] (.split (.jump 79007 [3,5,7,29,41] .under) (.jump 48767 [3,29,53,79] (.split (.jump 97535 [3,5,41] .under) (.jump 97535 [3,5,7,13,23,29,41,71] .under))))))))
theorem checked1754 : check [16381,9343,8191,823,191,127,103,73,61,37,31,19,13,7,5] 31231 piece1754 = true :=
  (by decide +kernel)

def piece1755 : Cert := (.split (.jump 36671 [3,7] (.split .cap (.jump 39503 [3] (.split (.jump 79007 [3,5,7,41] .under) (.jump 48767 [3] (.split (.jump 97535 [3,5,7,41] .under) (.jump 97535 [3,5,7,23,29,41,71] .under))))))) (.jump 36671 [3,7] (.split .cap (.jump 39503 [3] (.split (.jump 79007 [3,5,7,29,41] .under) (.jump 48767 [3,29,53,79] (.split (.jump 97535 [3,5,7,41] .under) (.jump 97535 [3,5,7,13,23,29,41,71] .under))))))))
theorem checked1755 : check [9343,8191,823,191,127,103,73,61,37,31,19,13,7,5] 31231 piece1755 = true :=
  (by decide +kernel)

def piece1756 : Cert := (.split (.jump 19751 [3,5] (.split (.jump 31231 [3] (.split (.jump 62463 [3,5,7,181] (.jump 124925 [3,7,41,199] .under)) (.jump 62463 [3,5,7,29,181] (.jump 124925 [3,7,41,199] .under)))) (.jump 31231 [3,5,37,59] piece1754))) (.jump 19751 [3,5] (.split (.jump 31231 [3] (.split (.jump 62463 [3,5,7] (.jump 124925 [3,7,41,199] .under)) (.jump 62463 [3,5,7,29] .under))) (.jump 31231 [3,5,37,59] piece1755))))
theorem checked1756 : check [9343,8191,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1756 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1754))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1755))))

def piece1757 : Cert := (.split (.jump 19751 [3,5] (.split (.jump 39503 [3,5,7,181] (.jump 79005 [3,5,43,199] .under)) (.jump 28031 [3,5] (.split (.jump 56063 [3,5,7,181] .under) (.jump 36671 [5,7,181] (.split .cap (.jump 39503 [5] (.split (.jump 79007 [3,5,43] .under) (.jump 79007 [3,5,7,23,43,71] .under))))))))) (.jump 19751 [3,5] (.split (.jump 39503 [3,5,7] (.jump 79005 [3,5,7,43,199] .under)) (.jump 28031 [3,5] (.split (.jump 56063 [3,5,7] .under) (.jump 36671 [3,5,7] (.split .cap (.jump 39503 [5] (.split (.jump 79007 [3,5,7,43] .under) (.jump 79007 [3,5,7,23,43,71] .under))))))))))
theorem checked1757 : check [15493,8191,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1757 = true :=
  (by decide +kernel)

def piece1758 : Cert := (.split (.jump 36671 [7,181] (.split .cap (.jump 39503 [11] (.split (.jump 79007 [3,5,7] .under) (.jump 79007 [3,5,7,23,71] .under))))) (.jump 36671 [7,181] (.split .cap (.jump 39503 [11] (.split (.jump 79007 [3,5,29] .under) (.jump 79007 [3,5,23,29,71,79] .under))))))
theorem checked1758 : check [18541,16381,8191,823,191,127,103,73,61,37,31,19,13,7,5] 31231 piece1758 = true :=
  (by decide +kernel)

def piece1759 : Cert := (.split (.jump 36671 [3,7,181] (.split .cap (.jump 39503 [3,5] (.split (.jump 74167 [3,5,7,43] .under) (.jump 48767 [3] (.split (.jump 97535 [3,5,7,43] .under) (.jump 74167 [3,5,7,23,43,71] .under))))))) (.jump 36671 [3,7,181] (.split .cap (.jump 39503 [3,5] (.split (.jump 74167 [3,5,7,29,43] .under) (.jump 48767 [3,29,53,79] (.split .under (.jump 74167 [3,5,7,23,43,71] .under))))))))
theorem checked1759 : check [16381,8191,823,191,127,103,73,61,37,31,19,13,7,5] 31231 piece1759 = true :=
  (by decide +kernel)

def piece1760 : Cert := (.split (.jump 31231 [3] (.split (.jump 62463 [3,5,7,43,181] .under) (.jump 62463 [3,5,7,29,43,181] .under))) (.jump 26717 [3,5,37,59] (.split (.jump 53435 [3,5,7,181] .under) (.jump 28031 [3] (.split (.jump 31231 [3] (.split (.jump 62463 [3,5,7,181] .under) (.jump 62463 [3,5,7,29,181] .under))) (.jump 31231 [3] piece1759))))))
theorem checked1760 : check [16381,8191,823,191,127,103,73,61,37,31,19,13,7,5] 19751 piece1760 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1759))))))

def piece1761 : Cert := (.split (.jump 36671 [3,7] (.split .cap (.jump 39503 [11] (.split (.jump 79007 [3,5,7] .under) (.jump 79007 [3,5,7,23,71] .under))))) (.jump 36671 [3,7] (.split .cap (.jump 39503 [11] (.split (.jump 79007 [3,5,7,29] .under) (.jump 79007 [3,5,7,23,29,71,79] .under))))))
theorem checked1761 : check [18541,8191,823,191,127,103,73,61,37,31,19,13,7,5] 31231 piece1761 = true :=
  (by decide +kernel)

def piece1762 : Cert := (.split (.jump 36671 [3,7] (.split .cap (.jump 39503 [3,5] (.split (.jump 74167 [3,5,7,43] .under) (.jump 48767 [3] .under))))) (.jump 36671 [3,7] (.split .cap (.jump 39503 [3,5] (.split (.jump 74167 [3,5,7,29,43] .under) (.jump 48767 [3,29,53,79] .under))))))
theorem checked1762 : check [8191,823,191,127,103,73,61,37,31,19,13,7,5] 31231 piece1762 = true :=
  (by decide +kernel)

def piece1763 : Cert := (.split (.jump 31231 [3] (.split (.jump 62463 [3,5,7,43] .under) (.jump 62463 [3,5,7,29,43] .under))) (.jump 26717 [3,5,37,59] (.split (.jump 53435 [3,5,7] .under) (.jump 28031 [3] (.split (.jump 31231 [3] (.split (.jump 62463 [3,5,7] .under) (.jump 62463 [3,5,7,29] .under))) (.jump 31231 [3] piece1762))))))
theorem checked1763 : check [8191,823,191,127,103,73,61,37,31,19,13,7,5] 19751 piece1763 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1762))))))

def piece1764 : Cert := (.split (.jump 18541 [3,5] (.split (.jump 19751 [] (.split (.jump 31231 [3] (.split (.jump 62463 [3,5,7,11,181] (.jump 124925 [3,199] .under)) (.jump 62463 [3,5,7,11,29,181] .under))) (.jump 31231 [3,5,59] piece1758))) (.jump 19751 [3] piece1760))) (.jump 18541 [3,5] (.split (.jump 19751 [] (.split (.jump 31231 [3] (.split (.jump 62463 [3,5,7,11] .under) (.jump 62463 [3,5,7,11,29] .under))) (.jump 31231 [3,5,59] piece1761))) (.jump 19751 [3] piece1763))))
theorem checked1764 : check [8191,823,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1764 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1758))) (checkJump (by decide +kernel) checked1760))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1761))) (checkJump (by decide +kernel) checked1763))))

def piece1765 : Cert := (.split (.jump 31231 [3] (.split (.jump 62463 [3,5,7] .under) (.jump 62463 [3,5,7,29] .under))) (.jump 31231 [3,5,37,59] (.split (.jump 36671 [3,7] (.split .cap (.jump 39503 [3] (.split .under (.jump 48767 [3] .under))))) (.jump 36671 [3,7] (.split .cap (.jump 39503 [3] .under))))))
theorem checked1765 : check [9343,823,191,127,103,73,61,37,31,19,13,7,5] 19751 piece1765 = true :=
  (by decide +kernel)

def piece1766 : Cert := (.split (.jump 19751 [] (.split (.jump 31231 [3] .under) (.jump 31231 [3,5,59] .under))) (.jump 19751 [3] (.split (.jump 31231 [3] .under) (.jump 26717 [3,5,37,59] (.split .under (.jump 28031 [3] (.split .under (.jump 31231 [3] .under))))))))
theorem checked1766 : check [823,191,127,103,73,61,37,31,19,13,7,5] 18541 piece1766 = true :=
  (by decide +kernel)

def piece1767 : Cert := (.split (.jump 15493 [3,5,7,11,17,73] (.split (.jump 19751 [3,5] (.split (.jump 39503 [3,5,7] .under) (.jump 36671 [3,5,7] (.split .cap (.jump 39503 [3] .under))))) (.jump 19751 [3,5] piece1765))) (.jump 15493 [3,5,7,11,17,73] (.split (.jump 19751 [3,5] (.split (.jump 39503 [3,5,7] .under) (.jump 28031 [3,5] (.split .under (.jump 36671 [5,7] .under))))) (.jump 18541 [3,5] piece1766))))
theorem checked1767 : check [823,191,127,103,73,61,37,31,19,13,7,5] 9343 piece1767 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1765))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1766))))

def piece1768 : Cert := (.split (.jump 8191 [3,29,37] piece1752) (.jump 8191 [3,7,29,37] (.split (.jump 9343 [5,89] (.split (.jump 15493 [3,5,7,11,17,73] (.split (.jump 16381 [] piece1753) (.jump 16381 [3,5] piece1756))) (.jump 15493 [3,5,7,11,17,73] (.split (.jump 16381 [] piece1757) (.jump 16381 [3,5] piece1764))))) (.jump 9343 [5,89] piece1767))))
theorem checked1768 : check [823,191,127,103,73,61,37,31,19,13,7,5] 6143 piece1768 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1752) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1753) (checkJump (by decide +kernel) checked1756))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1757) (checkJump (by decide +kernel) checked1764))))) (checkJump (by decide +kernel) checked1767))))

def piece1769 : Cert := (.split (.jump 5855 [3,5,17] (.jump 8191 [3,29] (.split (.jump 9343 [] (.split .over (.jump 16381 [3,5,17,23] piece1719))) (.jump 9343 [] piece1720)))) (.jump 4583 [3,5,11,17,31,37] (.split .cap (.jump 4937 [3] (.split (.jump 8191 [3,37] piece1731) (.jump 6143 [3,5] piece1768))))))
theorem checked1769 : check [823,191,127,103,73,61,37,31,19,13,7,5] 2927 piece1769 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1719))) (checkJump (by decide +kernel) checked1720)))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1731) (checkJump (by decide +kernel) checked1768))))))

def piece1770 : Cert := (.jump 1523 [3,5,7] (.split .over (.jump 1951 [3,5,17] (.split (.jump 3903 [3,5,11,23,29,31,37,47] (.jump 4583 [3,17] (.split .cap (.jump 4937 [3] (.split .over (.jump 6143 [3,5] (.split .over (.jump 8191 [3,7,29] piece1675)))))))) (.jump 2927 [3,5,23,29] piece1769)))))
theorem checked1770 : check [823,191,127,103,73,61,37,31,19,13,7,5] 824 piece1770 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1675)))))))) (checkJump (by decide +kernel) checked1769)))))

def piece1771 : Cert := (.split (.jump 194911 [3] (.split .cap (.jump 262111 [3,131] (.split (.jump 499423 [3,5,11] .under) (.jump 499423 [3,5,11] .under))))) (.jump 194911 [3] (.split .cap (.jump 262111 [3,131] (.split (.jump 499423 [3,5] .under) (.jump 499423 [3,5] .under))))))
theorem checked1771 : check [15607,13183,9343,8191,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1771 = true :=
  (by decide +kernel)

def piece1772 : Cert := (.split (.jump 194911 [3] (.split .cap (.jump 249727 [3,131] (.split (.jump 499455 [3,5,11,19] .under) (.jump 499455 [3,5,11] .under))))) (.jump 194911 [3] (.split .cap (.jump 249727 [3,131] (.split (.jump 499455 [3,5,19] .under) (.jump 499455 [3,5] .under))))))
theorem checked1772 : check [16381,13183,9343,8191,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1772 = true :=
  (by decide +kernel)

def piece1773 : Cert := (.split (.jump 16381 [] (.split .over (.jump 32763 [3,5,7] (.jump 65525 [3,5,7] (.jump 131049 [3,5,7,41,263] (.jump 131071 [3] piece1771)))))) (.jump 16381 [] (.split (.jump 32763 [3,5,181] (.jump 65525 [3,5,7,149] (.jump 131049 [3,7,41,263] (.jump 131071 [] piece1772)))) (.jump 32763 [3,5] (.jump 65525 [3,5,7,149] (.jump 131049 [3,7,41,263] (.jump 131071 [3] (.split (.jump 194911 [3] .under) (.jump 194911 [3] .under)))))))))
theorem checked1773 : check [13183,9343,8191,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1773 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1771)))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1772)))) (by decide +kernel))))

def piece1774 : Cert := (.split (.jump 194911 [3] (.split .cap (.jump 210943 [131] (.split (.jump 421887 [3,5,11] .under) (.jump 421887 [3,5,11,53] .under))))) (.jump 194911 [3] (.split .cap (.jump 210943 [131] (.split (.jump 421887 [3,5] .under) (.jump 421887 [3,5,53] .under))))))
theorem checked1774 : check [16381,15607,9343,8191,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1774 = true :=
  (by decide +kernel)

def piece1775 : Cert := (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7] (.jump 78691 [3,41] (.split (.jump 131071 [3,5,7] (.split (.jump 194911 [3,7] (.split .cap (.jump 389823 [3,5,11] .under))) (.jump 194911 [3,7] (.split .cap (.jump 389823 [3,5] .under))))) (.jump 131071 [3,5,7] piece1774))))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7] (.jump 78691 [3,7,41] (.split (.jump 131071 [3,5] .under) (.jump 131071 [3,5] .under))))))
theorem checked1775 : check [15607,9343,8191,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 16381 piece1775 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1774))))) (by decide +kernel))

def piece1776 : Cert := (.split (.jump 16381 [] piece1775) (.jump 16381 [] (.split (.jump 32763 [3,5,181] (.jump 65525 [3,5,7,149] (.jump 78691 [3,41] (.split (.jump 131071 [3,7] .under) (.jump 131071 [3,7] .under))))) (.jump 32763 [3,5] (.jump 65525 [3,5,7,149] (.jump 78691 [3,7,41] (.split .under (.jump 131071 [3] .under))))))))
theorem checked1776 : check [9343,8191,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1776 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1775) (by decide +kernel))

def piece1777 : Cert := (.split (.jump 149503 [] (.split (.jump 194911 [] (.split .cap (.jump 389823 [3,5,11,131] .under))) (.jump 194911 [] (.split .cap (.jump 223087 [3,131] .under))))) (.jump 149503 [] (.split (.jump 194911 [] .under) (.jump 194911 [] .under))))
theorem checked1777 : check [16381,15607,13183,8191,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 131071 piece1777 = true :=
  (by decide +kernel)

def piece1778 : Cert := (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7,43] (.jump 131049 [3,5,7,263] (.jump 131071 [] piece1777)))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7,43] (.jump 131049 [3,5,7,263] .under))))) (.jump 16381 [] (.split (.jump 32763 [3,5,181] (.jump 65525 [3,5,7,43,149] (.jump 131049 [3,7,263] .under))) (.jump 32763 [3,5] (.jump 65525 [3,5,7,43,149] (.jump 131049 [3,7,263] .under))))))
theorem checked1778 : check [13183,8191,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1778 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1777)))) (by decide +kernel))) (by decide +kernel))

def piece1779 : Cert := (.split (.jump 16381 [] (.split (.jump 32763 [3,7,181] (.jump 65525 [3,5,7,43] (.jump 78691 [3] (.split (.jump 131071 [3,5,7] .under) (.jump 131071 [3,5,7] .under))))) (.jump 32763 [3,7] (.jump 65525 [3,5,7,43] (.jump 78691 [3,7] .under))))) (.jump 16381 [] (.split (.jump 32763 [3,181] (.jump 65525 [3,5,7,43,149] (.jump 78691 [3] .under))) (.jump 32763 [3] (.jump 65525 [3,5,7,43,149] .under)))))
theorem checked1779 : check [8191,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1779 = true :=
  (by decide +kernel)

def piece1780 : Cert := (.jump 13183 [13,17] (.split (.jump 15607 [] (.split (.jump 31215 [3,5,7] (.jump 62429 [3,5,7] (.jump 124857 [3,5,41,263] .under))) (.jump 31215 [3,5] (.jump 62429 [3,5,7] .under)))) (.jump 15607 [] (.split (.jump 31215 [3,5,7] (.jump 62429 [3,5,7] .under)) (.jump 31215 [3,5] (.jump 62429 [3,5,7] .under))))))
theorem checked1780 : check [9343,6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 9344 piece1780 = true :=
  (by decide +kernel)

def piece1781 : Cert := (.split piece1780 (.jump 13183 [13,17] (.split (.jump 15607 [] (.split (.jump 31215 [3,5,7] (.jump 62429 [3,5,7,43] .under)) (.jump 31215 [3,5] (.jump 62429 [3,5,7,43] .under)))) (.jump 15607 [11] (.split (.jump 31215 [3,7] (.jump 62429 [3,5,7,43] .under)) (.jump 31215 [3] (.jump 62429 [3,5,7,43] .under)))))))
theorem checked1781 : check [6091,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 9343 piece1781 = true :=
  (checkSplit checked1780 (by decide +kernel))

def piece1782 : Cert := (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7] (.jump 131049 [3,5,7,11,41,263] .under))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7] (.jump 131049 [3,5,7,11,41,263] .under))))) (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7,149] (.jump 131049 [3,7,11,41,263] .under))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7,149] .under)))))
theorem checked1782 : check [13183,9343,8191,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1782 = true :=
  (by decide +kernel)

def piece1783 : Cert := (.jump 15607 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7] (.jump 78691 [3,41] .under))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7] .under)))) (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7,149] .under)) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7,149] .under))))))
theorem checked1783 : check [9343,8191,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 13184 piece1783 = true :=
  (by decide +kernel)

def piece1784 : Cert := (.split (.jump 15607 [] (.split (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7,43] .under)) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7,43] .under)))) (.jump 16381 [] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7,43,149] .under)) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7,43,149] .under)))))) (.jump 15607 [11] (.split (.jump 16381 [] (.split (.jump 32763 [3,7,181] (.jump 65525 [3,5,7,43] .under)) (.jump 32763 [3,7] (.jump 65525 [3,5,7,43] .under)))) (.jump 16381 [] (.split (.jump 32763 [3,7,181] (.jump 65525 [3,5,7,43,149] .under)) (.jump 32763 [3,7] (.jump 65525 [3,5,7,43,149] .under)))))))
theorem checked1784 : check [8191,1951,1523,191,127,103,73,61,37,31,19,13,7,5] 13183 piece1784 = true :=
  (by decide +kernel)

def piece1785 : Cert := (.split (.jump 13183 [3,17] (.split (.jump 15607 [] (.split (.jump 31215 [3,5,7] (.jump 62429 [3,5,7] .under)) (.jump 31215 [3,5,7] (.jump 62429 [3,5,7] .under)))) (.jump 15607 [] (.split (.jump 31215 [3,5,7] (.jump 62429 [3,5,7] .under)) (.jump 31215 [3,5,7] .under))))) (.jump 13183 [3,17] (.split (.jump 15607 [] (.split (.jump 31215 [3,5,7] (.jump 62429 [3,5,7,43] .under)) (.jump 31215 [3,5,7] .under))) (.jump 15607 [11] (.split (.jump 31215 [3,7] .under) (.jump 31215 [3,7] .under))))))
theorem checked1785 : check [1951,1523,191,127,103,73,61,37,31,19,13,7,5] 9343 piece1785 = true :=
  (by decide +kernel)

def piece1786 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [13,17] (.split (.jump 15607 [] piece1773) (.jump 15607 [] piece1776))) (.jump 13183 [13,17] (.split (.jump 15607 [] piece1778) (.jump 15607 [11] piece1779))))) (.jump 9343 [] piece1781))) (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,17] (.split (.jump 15607 [] piece1782) piece1783)) (.jump 13183 [3,17] piece1784))) (.jump 9343 [] piece1785))))
theorem checked1786 : check [1951,1523,191,127,103,73,61,37,31,19,13,7,5] 6091 piece1786 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1773) (checkJump (by decide +kernel) checked1776))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1778) (checkJump (by decide +kernel) checked1779))))) (checkJump (by decide +kernel) checked1781))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1782) checked1783)) (checkJump (by decide +kernel) checked1784))) (checkJump (by decide +kernel) checked1785))))

def piece1787 : Cert := (.split (.jump 13183 [5,13,17] (.split (.jump 16381 [3] (.split (.jump 31231 [3,5] .under) (.jump 31231 [3,5] .under))) (.jump 16381 [3] (.split (.jump 31231 [3,5] .under) (.jump 31231 [3,5] .under))))) (.jump 13183 [5,13,17] (.split (.jump 16381 [3] (.split (.jump 31231 [3,5] .under) (.jump 31231 [3,5] .under))) (.jump 16381 [3,11] (.split (.jump 31231 [3] .under) (.jump 31231 [3] .under))))))
theorem checked1787 : check [8191,6091,1523,191,127,103,73,61,37,31,19,13,7,5] 9343 piece1787 = true :=
  (by decide +kernel)

def piece1788 : Cert := (.split (.jump 13183 [3,5,17] (.split (.jump 16381 [3] (.split (.jump 31231 [3,5,7] .under) (.jump 31231 [3,5,7] .under))) (.jump 16381 [3] (.split (.jump 31231 [3,5,7] .under) (.jump 31231 [3,5,7] .under))))) (.jump 13183 [3,5,17] (.split (.jump 16381 [3] (.split (.jump 31231 [3,5,7] .under) (.jump 31231 [3,5,7] .under))) (.jump 16381 [3,11] .under))))
theorem checked1788 : check [8191,1523,191,127,103,73,61,37,31,19,13,7,5] 9343 piece1788 = true :=
  (by decide +kernel)

def piece1789 : Cert := (.split (.jump 8191 [3,37] (.split (.jump 9343 [5] piece1787) (.jump 9343 [5] (.split (.jump 13183 [5,13,17] (.split (.jump 26367 [3,5] .under) (.jump 26367 [3,5] .under))) (.jump 13183 [5,13,17] (.split (.jump 26367 [3,5] .under) (.jump 26367 [3,11] .under))))))) (.jump 8191 [3,37] (.split (.jump 9343 [5] piece1788) (.jump 9343 [5] (.split (.jump 13183 [3,5,17] (.split (.jump 26367 [3,5,7] .under) (.jump 26367 [3,5,7] .under))) (.jump 13183 [3,5,17] .under))))))
theorem checked1789 : check [1523,191,127,103,73,61,37,31,19,13,7,5] 6091 piece1789 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1787) (by decide +kernel))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1788) (by decide +kernel))))

def piece1790 : Cert := (.split (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 37083 [3,7,11,17,181] .under) (.jump 37083 [3,7,17,181] .under))) (.jump 18541 [3] (.split .under (.jump 37083 [3,7,17] .under))))) (.jump 16381 [5] (.split (.jump 18541 [3] (.split .under (.jump 37083 [3,7,17,181] .under))) (.jump 18541 [3] .under))))
theorem checked1790 : check [8191,4943,1951,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1790 = true :=
  (by decide +kernel)

def piece1791 : Cert := (.split (.jump 9343 [] (.split (.jump 15607 [3,17] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,17,181] .under) (.jump 32763 [3,5,7,17] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,17,181] .under) (.jump 32763 [3,5,17] .under))))) (.jump 15607 [3,17] piece1790))) (.jump 9343 [] (.split (.jump 15607 [3,17] .under) (.jump 15607 [3,17] .under))))
theorem checked1791 : check [4943,1951,191,127,103,73,61,37,31,19,13,7,5] 8191 piece1791 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1790))) (by decide +kernel))

def piece1792 : Cert := (.split (.jump 16381 [5] (.split (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,157,181] .under) (.jump 49143 [3,5,7,181] .under))) (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,157] .under) (.jump 49143 [3,5,7] .under))))) (.jump 16381 [5] (.split (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,157,181] .under) (.jump 49143 [3,5,7,181] .under))) (.jump 24571 [3,5] .under))))
theorem checked1792 : check [13183,9343,8191,6143,1951,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1792 = true :=
  (by decide +kernel)

def piece1793 : Cert := (.split (.jump 16381 [5] (.split (.jump 24571 [3,5] (.split (.jump 26161 [] (.split .under (.jump 52323 [3,5,7,157,181] .under))) (.jump 26161 [] .under))) (.jump 24571 [3,5] .under))) (.jump 16381 [5] (.split (.jump 24571 [3,5] .under) (.jump 24571 [3,5] .under))))
theorem checked1793 : check [9343,8191,6143,1951,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1793 = true :=
  (by decide +kernel)

def piece1794 : Cert := (.split (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 24571 [3] .under) (.jump 24571 [3] .under))) (.jump 18541 [3] (.split (.jump 24571 [3] .under) (.jump 24571 [3] .under))))) (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 24571 [3] .under) (.jump 24571 [3] .under))) (.jump 18541 [3] (.split (.jump 24571 [3] .under) (.jump 24571 [3] .under))))))
theorem checked1794 : check [13183,8191,6143,1951,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1794 = true :=
  (by decide +kernel)

def piece1795 : Cert := (.split (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 24571 [3] .under) (.jump 24571 [3] .under))) (.jump 18541 [3] (.split (.jump 24571 [3] .under) (.jump 24571 [3] .under))))) (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 24571 [3] .under) (.jump 24571 [3] .under))) (.jump 18541 [3] (.split .under (.jump 24571 [3] .under))))))
theorem checked1795 : check [8191,6143,1951,191,127,103,73,61,37,31,19,13,7,5] 15607 piece1795 = true :=
  (by decide +kernel)

def piece1796 : Cert := (.split (.jump 13183 [3,17] (.split (.jump 15607 [] (.split (.jump 24571 [3,5] .under) (.jump 24571 [3,5] .under))) (.jump 15607 [] (.split (.jump 24571 [3,5] .under) (.jump 24571 [3,5] .under))))) (.jump 13183 [3,17] (.split (.jump 15607 [] (.split (.jump 18541 [3,5] .under) (.jump 18541 [3,5] .under))) (.jump 15607 [11] .under))))
theorem checked1796 : check [6143,1951,191,127,103,73,61,37,31,19,13,7,5] 9343 piece1796 = true :=
  (by decide +kernel)

def piece1797 : Cert := (.split (.jump 15607 [] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,37,181] .under) (.jump 32763 [3,5,7,37] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,37,41,181] .under) (.jump 32763 [3,5,37,41] .under))))) (.jump 15607 [] (.split (.jump 16381 [5] (.split (.jump 26161 [3,5,37] .under) (.jump 26161 [3,5,37] .under))) (.jump 16381 [5] (.split (.jump 26161 [3,5,37,41] .under) (.jump 26161 [3,5,37,41] .under))))))
theorem checked1797 : check [9343,8191,1951,191,127,103,73,61,37,31,19,13,7,5] 13183 piece1797 = true :=
  (by decide +kernel)

def piece1798 : Cert := (.split (.jump 15607 [5] (.split (.jump 16381 [5] (.split (.jump 18541 [3,5] (.split .under (.jump 28031 [3,5,37] .under))) (.jump 18541 [3,5] .under))) (.jump 16381 [5] (.split (.jump 18541 [3,5] .under) (.jump 18541 [3,5] .under))))) (.jump 15607 [5,11] (.split (.jump 16381 [5] (.split (.jump 18541 [3,5] .under) (.jump 18541 [3,5] .under))) (.jump 16381 [5] .under))))
theorem checked1798 : check [8191,1951,191,127,103,73,61,37,31,19,13,7,5] 13183 piece1798 = true :=
  (by decide +kernel)

def piece1799 : Cert := (.split (.jump 9887 [] (.split (.jump 15607 [17] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))))) (.jump 13183 [5,11,17,73] piece1797))) (.jump 9887 [] (.split (.jump 15607 [17] (.split (.jump 16381 [5] (.split (.jump 18541 [3] .under) (.jump 18541 [3] .under))) (.jump 16381 [5] .under))) (.jump 13183 [5,11,17,73] piece1798))))
theorem checked1799 : check [8191,1951,191,127,103,73,61,37,31,19,13,7,5] 9343 piece1799 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1797))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1798))))

end Five
