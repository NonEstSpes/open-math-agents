import FiveShard18
namespace Five
open Search243
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def piece1900 : Cert := (.jump 1994623 [3,7] (.split (.jump 2096893 [] (.split piece1898 (.jump 2373247 [5,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] .under))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5] .under))))))) (.jump 2096893 [] piece1899)))
theorem checked1900 : check [1048573,1048447,524287,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048574 piece1900 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit checked1898 (by decide +kernel))) (checkJump (by decide +kernel) checked1899)))

def piece1901 : Cert := (.split (.jump 2373247 [3,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] .under))) (.jump 3135487 [3] (.split .cap (.jump 5055487 [3,5] .under))))) (.jump 2373247 [3,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] .under))) (.jump 3135487 [3] .under))))
theorem checked1901 : check [1994623,1048447,524287,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2096893 piece1901 = true :=
  (by decide +kernel)

def piece1902 : Cert := (.split (.jump 2096893 [] piece1901) (.jump 2096893 [] (.split (.jump 2373247 [3,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5] .under))) (.jump 3135487 [3] .under))) (.jump 2373247 [3,7] (.split (.jump 3135487 [3] .under) (.jump 3135487 [3] .under))))))
theorem checked1902 : check [1048447,524287,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1994623 piece1902 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1901) (by decide +kernel))

def piece1903 : Cert := (.split (.jump 1994623 [3,7] (.split (.jump 2373247 [3,5,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4746493 [3,5,7] .under))) (.jump 3135487 [3] .under))) (.jump 2373247 [3,5,7] (.split (.jump 3135487 [3] .under) (.jump 3135487 [3] .under))))) (.jump 1994623 [3,7] (.split (.jump 2373247 [3,7] (.split (.jump 3135487 [3] .under) (.jump 3135487 [3] .under))) (.jump 2373247 [3,7] (.split (.jump 3135487 [3] .under) (.jump 3135487 [3] .under))))))
theorem checked1903 : check [524287,18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048573 piece1903 = true :=
  (by decide +kernel)

def piece1904 : Cert := (.split .cap (.jump 524287 [3,5] (.split (.jump 1048447 [3,11,29] (.split (.jump 1048573 [] (.split piece1900 (.jump 1994623 [3,7] piece1902))) (.jump 1048573 [] piece1903))) (.jump 1048447 [3,11,29] (.split (.jump 1994623 [3,7] .under) (.jump 1994623 [3,7] .under))))))
theorem checked1904 : check [18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 315967 piece1904 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit checked1900 (checkJump (by decide +kernel) checked1902))) (checkJump (by decide +kernel) checked1903))) (by decide +kernel))))

def piece1905 : Cert := (.split (.jump 195967 [3,23] (.split .cap (.jump 262111 [3] (.split .over (.jump 315967 [3,11] (.split .cap (.jump 524287 [3,5] (.split .over (.jump 1048447 [3,11,29] (.split .over piece1884)))))))))) (.jump 195967 [3,23] (.split .cap (.jump 262111 [3] (.split piece1897 (.jump 315967 [3] piece1904))))))
theorem checked1905 : check [18541,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1905 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1884)))))))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit checked1897 (checkJump (by decide +kernel) checked1904))))))

def piece1906 : Cert := (.split (.jump 195967 [3,19] (.split .cap (.jump 262111 [3] (.split (.jump 315967 [3,11] (.split .cap (.jump 524221 [3,5] .under))) (.jump 315967 [3,11] (.split .cap (.jump 524287 [3,5] .under))))))) (.jump 195967 [3,19] (.split .cap (.jump 262111 [3] (.split (.jump 315967 [3] .under) (.jump 315967 [3] .under))))))
theorem checked1906 : check [74167,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1906 = true :=
  (by decide +kernel)

def piece1907 : Cert := (.split (.jump 195967 [3] (.split .cap (.jump 262111 [3,5] (.split (.jump 315967 [3,5,11] (.split .cap (.jump 524221 [3,5,19] .under))) (.jump 315967 [3,5,11] (.split .cap (.jump 524287 [3,5,19] .under))))))) (.jump 195967 [3] (.split .cap (.jump 262111 [3,5] (.split (.jump 315967 [3,11,241] (.split .cap (.jump 524221 [3,5,19] .under))) (.jump 315967 [3,11,241] (.split .cap (.jump 524287 [3,5,19] .under))))))))
theorem checked1907 : check [131071,15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 149503 piece1907 = true :=
  (by decide +kernel)

def piece1908 : Cert := (.split (.jump 149503 [3] piece1907) (.jump 149503 [3] (.split (.jump 195967 [3] (.split .cap (.jump 262111 [3,5] (.split (.jump 315967 [3,5] .under) (.jump 315967 [3,5] .under))))) (.jump 195967 [3] (.split .cap (.jump 262111 [3,5] .under))))))
theorem checked1908 : check [15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1908 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1907) (by decide +kernel))

def piece1909 : Cert := (.jump 18541 [3] (.split (.jump 37083 [3,5,7,11] (.jump 48991 [3] (.split .cap (.jump 97983 [3,7,11] (.jump 131071 [3,7] piece1905))))) (.jump 37083 [3,5,7] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,7] (.split (.jump 131071 [3,7,11] piece1906) (.jump 131071 [3,7,11] piece1908))))))))
theorem checked1909 : check [15583,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 16382 piece1909 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1905))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1906) (checkJump (by decide +kernel) checked1908))))))))

def piece1910 : Cert := (.split (.jump 33554167 [] (.split (.jump 38469103 [5,31,173] (.split .cap (.jump 76938207 [3,17,23,47,397] .under))) (.jump 38469103 [5,31,173] (.split .cap (.jump 76938207 [3,23,47,397] .under))))) (.jump 33554167 [] (.split (.jump 38469103 [5,31,173] (.split .cap (.jump 76938207 [3,5,17,23,41,47] .under))) (.jump 38469103 [5,31,173] (.split .cap (.jump 76938207 [3,5,23,41,47] .under))))))
theorem checked1910 : check [4746493,4194271,2373247,1048573,524287,131071,18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 33548287 piece1910 = true :=
  (by decide +kernel)

def piece1911 : Cert := (.split .cap (.jump 33548287 [3,19] (.split (.jump 33554167 [] (.split (.jump 38469103 [3,5,31] (.split .cap (.jump 76938207 [3,7,17,23,47,397] .under))) (.jump 38469103 [3,5,31] .under))) (.jump 33554167 [] (.split (.jump 38469103 [3,5,31] .under) (.jump 38469103 [3,5,31] .under))))))
theorem checked1911 : check [4194271,2373247,1048573,524287,131071,18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 23859103 piece1911 = true :=
  (by decide +kernel)

def piece1912 : Cert := (.jump 4746493 [3] (.split (.jump 5055487 [3] (.split .cap (.jump 10110975 [3,5,7,47] (.jump 20221949 [3,5,7,563] (.jump 23859103 [31] (.split .cap (.jump 33548287 [3,19] piece1910))))))) (.jump 5055487 [3] (.split .cap (.jump 10110975 [3,5,7,47] (.jump 20221949 [3,5,7,563] (.jump 23859103 [31] piece1911)))))))
theorem checked1912 : check [4194271,2373247,1048573,524287,131071,18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4194272 piece1912 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1910))))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1911)))))))

def piece1913 : Cert := (.split (.jump 5055487 [3] (.split .cap (.jump 10110975 [3,5,7,47] (.jump 20221949 [3,5,7,71,563] (.jump 23859103 [31] (.split .cap (.jump 33548287 [3,19] .under))))))) (.jump 5055487 [3] (.split .cap (.jump 10110975 [3,5,7,47] (.jump 20221949 [3,5,7,71,563] (.jump 23859103 [31] (.split .cap (.jump 33548287 [3,19] .under))))))))
theorem checked1913 : check [2373247,1048573,524287,131071,18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4746493 piece1913 = true :=
  (by decide +kernel)

def piece1914 : Cert := (.split (.jump 5055487 [3] (.split .cap (.jump 9492991 [3,5,7,47] (.split (.jump 18985983 [3,5,7,563] (.jump 23859103 [3,31] .under)) (.jump 18985983 [3,5,7,23,563] (.jump 23859103 [3,31] .under)))))) (.jump 5055487 [3] (.split .cap (.jump 9492991 [3,5,7,47] (.split (.jump 18985983 [3,5,7,71,563] .under) (.jump 18985983 [3,5,7,23,71,563] .under))))))
theorem checked1914 : check [1048573,524287,131071,18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4194271 piece1914 = true :=
  (by decide +kernel)

def piece1915 : Cert := (.split (.jump 4746493 [3,5] (.split (.jump 5055487 [3] (.split .cap (.jump 10110975 [3,5,7,47] (.jump 16777183 [3,5,7,563] .under)))) (.jump 5055487 [3] (.split .cap (.jump 10110975 [3,5,7,47] (.jump 16777183 [3,5,7,563] .under)))))) (.jump 4746493 [3,5] (.split (.jump 5055487 [3] (.split .cap (.jump 10110975 [3,5,7,47] (.jump 16777183 [3,5,7,71,563] .under)))) (.jump 5055487 [3] (.split .cap (.jump 10110975 [3,5,7,47] (.jump 16777183 [3,5,7,71,563] .under)))))))
theorem checked1915 : check [2373247,524287,131071,18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4194271 piece1915 = true :=
  (by decide +kernel)

def piece1916 : Cert := (.jump 3135487 [3] (.split .cap (.jump 4194271 [3,7] (.split (.jump 5055487 [3,5] (.split .cap (.jump 9492991 [3,5,7,47] (.split (.jump 16777183 [3,5,7,563] .under) (.jump 16777183 [3,5,7,563] .under))))) (.jump 5055487 [3,5] (.split .cap (.jump 9492991 [3,5,7,47] .under)))))))
theorem checked1916 : check [524287,131071,18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373248 piece1916 = true :=
  (by decide +kernel)

def piece1917 : Cert := (.split (.jump 2097147 [3,5,7,11,233] (.jump 2373247 [7] (.split (.jump 3135487 [3] (.split .cap (.jump 4194271 [3,7] (.split piece1912 (.jump 4746493 [3] piece1913))))) (.jump 3135487 [3] (.split .cap (.jump 4194271 [3,7] piece1914)))))) (.jump 2097147 [3,7,11,233] (.jump 2373247 [3,7] (.split (.jump 3135487 [3] (.split .cap (.jump 4194271 [3,7] piece1915))) piece1916))))
theorem checked1917 : check [524287,131071,18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048573 piece1917 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit checked1912 (checkJump (by decide +kernel) checked1913))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1914)))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1915))) checked1916))))

def piece1918 : Cert := (.split (.jump 1048573 [3,5,11,13,29] piece1917) (.jump 1048575 [3,5,11,13,29] (.jump 2097149 [3,7,11,233] (.jump 2373247 [7] (.split (.jump 3135487 [3] (.split .cap (.jump 4194271 [3,7] (.split (.jump 4746493 [3] .under) (.jump 4746493 [3] .under))))) (.jump 3135487 [3] (.split .cap (.jump 4194271 [3,7] .under))))))))
theorem checked1918 : check [131071,18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524287 piece1918 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1917) (by decide +kernel))

def piece1919 : Cert := (.split (.jump 195967 [3,23] (.split .cap (.jump 315967 [3,11,23] (.split .cap (.jump 524287 [3,19] piece1918))))) (.jump 195967 [3,23] (.split .cap (.jump 315967 [3,23] (.split .cap (.jump 524287 [3,19] (.split (.jump 1048573 [3,5,11,29] (.split (.jump 2097147 [3,5,7,11,233] .under) (.jump 2097147 [3,7,11,233] .under))) (.jump 1048575 [3,5,11,29] (.jump 2097149 [3,7,11,233] .under)))))))))
theorem checked1919 : check [18541,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1919 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1918))))) (by decide +kernel))

def piece1920 : Cert := (.jump 149503 [3] (.split (.jump 195967 [3] (.split .cap (.jump 315967 [3,5,11,23] (.split .cap (.jump 524287 [3,11,19] .under))))) (.jump 195967 [3] (.split .cap (.jump 284407 [3,5,11,23] (.split (.jump 315967 [] .under) (.jump 315967 [3,241] .under)))))))
theorem checked1920 : check [131071,16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131072 piece1920 = true :=
  (by decide +kernel)

def piece1921 : Cert := (.split (.jump 131071 [3,7,11] (.split (.jump 195967 [3,19] (.split .cap (.jump 315967 [3,11,23] (.split .cap (.jump 524287 [3,19] .under))))) (.jump 195967 [3,19] (.split .cap (.jump 315967 [3,23] .under))))) (.jump 131071 [3,7,11] (.split piece1920 (.jump 149503 [3] (.split (.jump 195967 [3] (.split .cap (.jump 315967 [3,5,23] .under))) (.jump 195967 [3] (.split .cap (.jump 284407 [3,5,23] .under))))))))
theorem checked1921 : check [16381,8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 74167 piece1921 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit checked1920 (by decide +kernel))))

def piece1922 : Cert := (.split (.jump 37083 [3,7,11] (.jump 48991 [3] (.split .cap (.jump 97983 [3,5,7,11] (.jump 131071 [3] (.split (.jump 195967 [3,23] (.split .cap (.jump 262111 [23] .under))) (.jump 195967 [3,23] .under))))))) (.jump 37083 [3,7] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,5,7,97] (.split (.jump 131071 [3,11] .under) (.jump 131071 [3,7,11] .under)))))))
theorem checked1922 : check [8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 18541 piece1922 = true :=
  (by decide +kernel)

def piece1923 : Cert := (.jump 16381 [5] (.split (.jump 18541 [3] (.split (.jump 37083 [3,7,11,181] (.jump 48991 [3] (.split .cap (.jump 97983 [3,5,11] (.jump 131071 [3,7] piece1919))))) (.jump 37083 [3,7,181] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,5,7,97] piece1921)))))) (.jump 18541 [3] piece1922)))
theorem checked1923 : check [8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 15584 piece1923 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1919))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1921)))))) (checkJump (by decide +kernel) checked1922)))

def piece1924 : Cert := (.split (.jump 16381 [5] (.split (.jump 18541 [3] (.split .over (.jump 37083 [3,5,7,181] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,7] (.split .over (.jump 131071 [3,7,11] (.split .over piece1874))))))))) piece1909)) piece1923)
theorem checked1924 : check [8191,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1924 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1874))))))))) checked1909)) checked1923)

def piece1925 : Cert := (.split (.jump 31167 [3,5,7] (.jump 48991 [3,7] (.split .cap (.jump 97983 [3,7,11,41] (.jump 131071 [3,7] (.split (.jump 195967 [3] (.split .cap (.jump 315967 [3,5,11] .under))) (.jump 195967 [3] .under))))))) (.jump 31167 [3,5,7] (.jump 48991 [3,7] (.split .cap (.jump 97983 [3,5,7,11,41] (.jump 131071 [3,7] .under))))))
theorem checked1925 : check [9343,4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1925 = true :=
  (by decide +kernel)

def piece1926 : Cert := (.split (.jump 18541 [3,5] (.split (.jump 37083 [3,5,7,11] (.jump 48991 [3] (.split .cap (.jump 97983 [3,11] .under)))) (.jump 37083 [3,5,7] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,7] (.split .under (.jump 131071 [3,7,11] .under)))))))) (.jump 18541 [3,5] (.split (.jump 37083 [3,7,11] (.jump 48991 [3] (.split .cap (.jump 97983 [3,5,11] .under)))) (.jump 37083 [3,7] (.jump 48991 [3,5] (.split .cap (.jump 74167 [3,5,7,97] .under)))))))
theorem checked1926 : check [4937,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1926 = true :=
  (by decide +kernel)

def piece1927 : Cert := (.split (.jump 3210739711 [3,41,71] (.split .cap (.jump 4261412863 [3,11] (.split (.jump 8522825727 [3,5,7,11,9241] (.jump 12253134847 [3,5,7] (.split .cap (.jump 24506269695 [3,5,67,101,547] .under)))) (.jump 8522825727 [3,5,7,11,563,9241] (.jump 12253134847 [3,5,7] (.split .cap (.jump 24506269695 [3,5,19,67,101,547] .under)))))))) (.jump 3210739711 [3,41,71] (.split .cap (.jump 4261412863 [3,11] (.split (.jump 8522825727 [3,5,7,11] (.jump 12253134847 [3,5,7] .under)) (.jump 8522825727 [3,5,7,11,563] (.jump 12253134847 [3,5,7] .under)))))))
theorem checked1927 : check [2147205121,306151423,1685503,131071,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2147483647 piece1927 = true :=
  (by decide +kernel)

def piece1928 : Cert := (.split (.jump 6125819551 [3,5,7,13,9241,33601] (.split .cap (.jump 6126520681 [] (.split .cap (.jump 12253041363 [3,5,7,13,26981] (.jump 12253134847 [3] (.split .cap (.jump 24506269695 [3,5,7,61,67,101,547,30773] .under)))))))) (.jump 6125819551 [3,5,7,13,9241,33601] (.split .cap (.jump 6126520681 [] (.split .cap (.jump 8522760703 [3,5,13,29,563,26981] (.split (.jump 12253134847 [3,5,7] .under) (.jump 12253134847 [3,5,7,13] .under))))))))
theorem checked1928 : check [2147483647,306151423,1685503,131071,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4261412863 piece1928 = true :=
  (by decide +kernel)

def piece1929 : Cert := (.split .cap (.jump 4261412863 [3,11] (.split (.jump 6125819551 [3,5,7,13,33601] (.split .cap (.jump 6126520681 [] (.split .cap (.jump 12253041363 [3,5,7,13,26981] .under))))) (.jump 6125819551 [3,5,7,13,33601] (.split .cap (.jump 6126520681 [] (.split .cap (.jump 8522760703 [3,5,13,29,563,26981] .under))))))))
theorem checked1929 : check [306151423,1685503,131071,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 3210739711 piece1929 = true :=
  (by decide +kernel)

def piece1930 : Cert := (.split .cap (.jump 765727443 [3,5,7,13,19,43,233,7019] (.jump 1531454885 [3,5,11,19,43,89,397,8941] (.jump 1531454887 [] (.split .cap (.jump 2147205121 [3,5,7,17,23] (.split (.jump 2147483647 [] piece1927) (.jump 2147483647 [3] (.split (.jump 3210739711 [3,41,71,151] (.split .cap (.jump 4261412863 [3,11] piece1928))) (.jump 3210739711 [3,41,71,151] piece1929))))))))))
theorem checked1930 : check [306151423,1685503,131071,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 382863721 piece1930 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1927) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1928))) (checkJump (by decide +kernel) checked1929))))))))))

def piece1931 : Cert := (.split (.jump 2147483647 [] (.split (.jump 3210739711 [3,71,883] (.split .cap (.jump 4261412863 [3,7,11] .under))) (.jump 3210739711 [3,71,883] .under))) (.jump 2147483647 [3] (.split (.jump 3210739711 [3,5,71,151,883] (.split .cap (.jump 4261412863 [3,7,11] .under))) (.jump 3210739711 [3,5,71,151,883] (.split .cap (.jump 4261412863 [3,7,11] .under))))))
theorem checked1931 : check [1685503,131071,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2147205121 piece1931 = true :=
  (by decide +kernel)

def piece1932 : Cert := (.split (.jump 1224456207 [3,5,11,43,89,8941] (.jump 2147483647 [3,5,7,17,397] (.split (.jump 3210739711 [3,71] (.split .cap (.jump 4261412863 [3,11] (.split (.jump 6126520681 [3,5,7,13,9241,67559] .under) (.jump 6126520681 [3,5,7,13,9241,67559] .under))))) (.jump 3210739711 [3,71] (.split .cap (.jump 4261412863 [3,11] .under)))))) (.jump 1224456207 [3,5,11,19,43,89,8941] (.jump 1531454887 [3,5,397] (.split .cap (.jump 2147205121 [3,5,7,17,23,41] piece1931)))))
theorem checked1932 : check [1685503,131071,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 612228103 piece1932 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1931)))))

def piece1933 : Cert := (.jump 67108351 [3,5,11] (.split .over (.jump 99551743 [3,5,7,337] (.split .cap (.jump 100323367 [] (.split .cap (.jump 200646735 [3,5,7,11,313,7817] (.jump 306151423 [3,7,11,67,101,3803] (.split (.jump 382863721 [5] piece1930) (.jump 382863721 [5] (.split .cap (.jump 612228103 [3,5,7,11,13,19,43,233,7019] piece1932))))))))))))
theorem checked1933 : check [1685503,131071,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 66584067 piece1933 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1930) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1932))))))))))))

def piece1934 : Cert := (.split (.jump 5936233 [3,5] (.split .cap (.jump 11872467 [3,5,7,11,17,47,71] (.jump 23744933 [3,5,7,19,29,67,113,563,1531] (.jump 33554167 [3,5,59,643,887] (.split (.jump 67108335 [3,5,11,17,19,23,31,61,139,193,257] .under) (.jump 67108335 [3,5,11,19,23,31,61,139,193,257] .under))))))) (.jump 5936233 [3,5] (.split .cap (.jump 11872467 [3,5,11,17,47,71] (.jump 23744933 [3,5,7,19,29,67,71,113,563,1531] (.jump 33292033 [3,5,59,643,887] .under))))))
theorem checked1934 : check [131071,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4194271 piece1934 = true :=
  (by decide +kernel)

def piece1935 : Cert := (.split (.jump 3135487 [3,7,37,41,71] (.split .cap (.jump 4194271 [3,5,7] (.split .over (.jump 5936233 [3,5] (.split .cap (.jump 11872467 [3,5,17,47,71] (.jump 23744933 [3,7,19,29,71,113,563,1531] (.jump 33292033 [3,5,59,887] (.split .over (.jump 66584067 [3,5,23,31,193,257] piece1933))))))))))) (.jump 3135487 [3,5,7,37,41,71] (.split .cap (.jump 4194271 [3,5,7,11] piece1934))))
theorem checked1935 : check [131071,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1685503 piece1935 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1933))))))))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1934))))

def piece1936 : Cert := (.split (.jump 3210739711 [3,41,71] (.split .cap (.jump 6421479423 [3,5,7,11,59,9241] (.jump 12253134847 [3,5,7] (.split .cap (.jump 24506269695 [3,5,47,67,101,193,547] (.jump 49012539389 [3,7,11,31] .under))))))) (.jump 3210739711 [3,41,71] (.split .cap (.jump 6421479423 [3,5,7,11,59] (.jump 12253134847 [3,5,7] (.split .cap (.jump 24506269695 [3,5,47,67,101,193,547] .under)))))))
theorem checked1936 : check [2130434143,306151423,1685503,524287,524221,262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2147483647 piece1936 = true :=
  (by decide +kernel)

def piece1937 : Cert := (.split .cap (.jump 4261412863 [3,11] (.split (.jump 6420658807 [3,5,7,37,59,9241] (.split .cap (.jump 12253134847 [3,5,7] (.split .cap (.jump 24506269695 [3,5,7,47,67,73,101,547] .under))))) (.jump 6420658807 [3,5,7,37,59,9241] (.split .cap (.jump 12253134847 [3,5,7,11,563] (.split .cap (.jump 24506269695 [3,5,7,19,47,67,73,101,547] .under))))))))
theorem checked1937 : check [2147483647,306151423,1685503,524287,524221,262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 3210739711 piece1937 = true :=
  (by decide +kernel)

def piece1938 : Cert := (.split (.jump 3210739711 [3,41,71] piece1937) (.jump 3210739711 [3,41,71] (.split .cap (.jump 4261412863 [3,11] (.split (.jump 6420658807 [3,5,7,37,59] (.split .cap (.jump 12253134847 [3,5,7] (.split .cap (.jump 24506269695 [3,5,7,47,67,73,101,547] .under))))) (.jump 6420658807 [3,5,7,37,59] (.split .cap (.jump 12253134847 [3,5,7,11,563] .under))))))))
theorem checked1938 : check [306151423,1685503,524287,524221,262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2147483647 piece1938 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1937) (by decide +kernel))

def piece1939 : Cert := (.split (.jump 2147483647 [3] (.split (.jump 3210739711 [3,71] (.split .cap (.jump 6421479423 [3,5,7,11,59,1129,9241] .under))) (.jump 3210739711 [3,71] (.split .cap (.jump 6421479423 [3,5,7,11,59,1129] .under))))) (.jump 2147483647 [3,61] (.split (.jump 3210739711 [3,71,883] (.split .cap (.jump 4261412863 [3,7,11] (.split (.jump 6420658807 [3,5,7,37,59,1129,9241] .under) (.jump 6420658807 [3,5,7,37,59,1129,9241] .under))))) (.jump 3210739711 [3,71,883] (.split .cap (.jump 4261412863 [3,7,11] .under))))))
theorem checked1939 : check [1685503,524287,524221,262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2130434143 piece1939 = true :=
  (by decide +kernel)

def piece1940 : Cert := (.jump 67108733 [3,5,23,29,31,193,257] (.jump 99551743 [3,5,7,337] (.split .cap (.jump 199103487 [3,7,11,19,109,313,7817] (.jump 306151423 [3,7,17,67,101,3803] (.split (.jump 612302847 [3,5,7,43,233] (.jump 1224605693 [3,5,11,43,89] (.jump 2130434143 [3,7,17,241,397] (.split (.jump 2147483647 [3] piece1936) (.jump 2147483647 [3,61] piece1938))))) (.jump 612302847 [3,5,7,11,43,233] (.jump 1224605693 [3,5,11,43,89] (.jump 2130434143 [3,5,7,17,41,241,397] piece1939)))))))))
theorem checked1940 : check [1685503,524287,524221,262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 33554367 piece1940 = true :=
  (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1936) (checkJump (by decide +kernel) checked1938))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1939)))))))))

def piece1941 : Cert := (.split (.jump 3135487 [3,7,37,41] (.split .cap (.jump 5936233 [3,5,41] (.split .cap (.jump 11872467 [3,17,47,71] (.jump 16777183 [3,7,29,113,563,1447] (.split .over (.jump 33554367 [3,5,19] piece1940)))))))) (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 5936233 [3,5,11,41] (.split .cap (.jump 11872467 [3,5,11,17,47,71] (.jump 16777183 [3,7,29,67,113,563,1447] (.split (.jump 33554367 [3,5,19,643] .under) (.jump 33554367 [3,5,19,643] .under)))))))))
theorem checked1941 : check [524287,524221,262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1685503 piece1941 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1940)))))))) (by decide +kernel))

def piece1942 : Cert := (.jump 1495743 [3,11,17,71,331] (.jump 1685503 [3,5] (.split (.jump 3135487 [3,7,37,41] (.split .cap (.jump 5936233 [3,5,41] (.split .cap (.jump 11872467 [3,17,47,71] .under))))) (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 5936233 [3,5,11,41] (.split .cap (.jump 11872467 [3,5,11,17,47,71] .under))))))))
theorem checked1942 : check [524221,262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 747872 piece1942 = true :=
  (by decide +kernel)

def piece1943 : Cert := (.jump 1685503 [3,5,331] (.split (.jump 3135487 [3,5,7,13,37,41] (.split .cap (.jump 5936233 [3,5] (.split .cap (.jump 11872467 [3,7,17,47,71,137] (.jump 23744933 [3,7,19,29,113,563] .under)))))) (.jump 3135487 [3,5,7,13,37,41] (.split .cap (.jump 5936233 [3,5,11] (.split .cap (.jump 11872467 [3,5,7,11,17,47,71,137] .under)))))))
theorem checked1943 : check [1048573,524287,262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048574 piece1943 = true :=
  (by decide +kernel)

def piece1944 : Cert := (.split piece1943 (.jump 1685503 [3,5,331] (.split (.jump 3135487 [3,7,13,37,41] (.split .cap (.jump 5936233 [3,5] (.split .cap (.jump 11872467 [3,17,47,71,137] .under))))) (.jump 3135487 [3,5,7,13,37,41] (.split .cap (.jump 5936233 [3,5,11] (.split .cap (.jump 11872467 [3,5,11,17,47,71,137] .under))))))))
theorem checked1944 : check [524287,262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048573 piece1944 = true :=
  (checkSplit checked1943 (by decide +kernel))

def piece1945 : Cert := (.split (.jump 747871 [3] (.split .cap (.jump 1048573 [3,11,17,71] piece1944))) (.jump 747871 [3] (.split .cap (.jump 1495743 [3,11,17,71,331] (.jump 1685503 [3,5] (.split (.jump 3135487 [3,7,13,37,41] (.split .cap (.jump 5936233 [3,5] .under))) (.jump 3135487 [3,5,7,13,37,41] (.split .cap (.jump 5936233 [3,5,11] .under)))))))))
theorem checked1945 : check [262111,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524287 piece1945 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1944))) (by decide +kernel))

def piece1946 : Cert := (.split (.jump 2096893 [3] (.split (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 5936233 [3,5] .under))) (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 5936233 [3,5] .under))))) (.jump 2096893 [3] (.split (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 5936233 [3,5,11] .under))) (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 5936233 [3,5,11] .under))))))
theorem checked1946 : check [1048573,1048447,524287,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1685503 piece1946 = true :=
  (by decide +kernel)

def piece1947 : Cert := (.split (.jump 2096893 [3] (.split (.jump 3135487 [3,7,37,41] (.split .cap (.jump 5936233 [3,5] .under))) (.jump 3135487 [3,7,37,41] (.split .cap (.jump 5936233 [3,5] .under))))) (.jump 2096893 [3] (.split (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 5936233 [3,5,11] .under))) (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 5936233 [3,5,11] .under))))))
theorem checked1947 : check [1048447,524287,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1685503 piece1947 = true :=
  (by decide +kernel)

def piece1948 : Cert := (.split (.jump 1685503 [3,5,331] (.split (.jump 3135487 [3,5,7,37,41,71] (.split .cap (.jump 5936233 [3,5,7] .under))) (.jump 3135487 [3,5,7,37,41,71] (.split .cap (.jump 5936233 [3,5,7,11] .under))))) (.jump 1685503 [3,5,331] (.split (.jump 3135487 [3,7,37,41,71] (.split .cap (.jump 5936233 [3,5,7] .under))) (.jump 3135487 [3,5,7,37,41,71] .under))))
theorem checked1948 : check [524287,23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048573 piece1948 = true :=
  (by decide +kernel)

def piece1949 : Cert := (.split (.jump 1685503 [3,5,331] (.split (.jump 2096893 [3] (.split (.jump 3135487 [3,7,37,41] .under) (.jump 3135487 [3,7,37,41] .under))) (.jump 2096893 [3] (.split (.jump 3135487 [3,5,7,37,41] .under) (.jump 3135487 [3,5,7,37,41] .under))))) (.jump 1685503 [3,5,331] (.split (.jump 3135487 [3,7,37,41,71] .under) (.jump 3135487 [3,5,7,37,41,71] .under))))
theorem checked1949 : check [23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048447 piece1949 = true :=
  (by decide +kernel)

def piece1950 : Cert := (.split (.jump 747871 [3] (.split .cap (.jump 1048447 [3,11,17,71] (.split (.jump 1048573 [] (.split (.jump 1685503 [3,5,331] piece1946) (.jump 1685503 [3,5,331] piece1947))) (.jump 1048573 [] piece1948))))) (.jump 747871 [3] (.split .cap (.jump 1048447 [3,11,17,71] piece1949))))
theorem checked1950 : check [23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524287 piece1950 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1946) (checkJump (by decide +kernel) checked1947))) (checkJump (by decide +kernel) checked1948))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1949))))

def piece1951 : Cert := (.split (.jump 524221 [3,5,19] (.split (.jump 524287 [] (.split (.jump 747871 [3] (.split .cap (.jump 1048573 [3,11,17,71] (.split .over (.jump 1685503 [3,5,331] piece1941))))) (.jump 747871 [3] (.split .cap piece1942)))) (.jump 524287 [] piece1945))) (.jump 524223 [3,5,19] (.jump 524287 [3] piece1950)))
theorem checked1951 : check [23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 262111 piece1951 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1941))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1942)))) (checkJump (by decide +kernel) checked1945))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1950)))

def piece1952 : Cert := (.split (.jump 195967 [3,11] (.split .cap (.jump 262111 [3,5,7] (.split .over (.jump 524223 [3,5,11,19] (.jump 524287 [3] (.split .over (.jump 747871 [3] (.split .cap (.jump 1048447 [3,11,17,71] (.split .over (.jump 1685503 [3,5,13,331] piece1935)))))))))))) (.jump 195967 [3,11] (.split .cap (.jump 262111 [3,5,7] piece1951))))
theorem checked1952 : check [23371,9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1952 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1935)))))))))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1951))))

def piece1953 : Cert := (.split (.jump 195967 [3] (.split .cap (.jump 262111 [3,5,7] (.split (.jump 373951 [3,5,11] (.split .cap (.jump 524221 [3,5,19] .under))) (.jump 373951 [3,5,11] (.split .cap (.jump 524287 [3,5,19] .under))))))) (.jump 195967 [3] (.split .cap (.jump 262111 [3,5,7] (.split (.jump 373951 [3,5] .under) (.jump 373951 [3,5] .under))))))
theorem checked1953 : check [9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1953 = true :=
  (by decide +kernel)

def piece1954 : Cert := (.split .over (.jump 23371 [3,5] (.split (.jump 46743 [3,5,7,43] (.jump 48991 [] (.split .cap (.jump 97983 [3,7,41] (.jump 131071 [3,7] piece1952))))) (.jump 46743 [3,5,7] (.jump 48991 [3] (.split .cap (.jump 93487 [3,7,41] (.split .cap (.jump 131071 [3,7] piece1953)))))))))
theorem checked1954 : check [9343,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 16381 piece1954 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1952))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1953)))))))))

def piece1955 : Cert := (.jump 6270975 [3] (.jump 9492991 [3,5,7,47] (.split (.jump 18985983 [3,7,11,29,563] (.jump 33548287 [3,5,643] (.split (.jump 67096575 [3,5,23,31,193,397] (.jump 134193149 [3,5,7,439] .under)) (.jump 67096575 [3,5,23,31,41,193] (.jump 134193149 [3,5,7,11,439] .under))))) (.jump 18985983 [3,11,29,563] (.jump 33548287 [3,5,643] (.split (.jump 67096575 [3,5,7,11,23,31,193,397] .under) (.jump 67096575 [3,5,7,11,23,31,41,193] .under)))))))
theorem checked1955 : check [23371,18541,16381,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 3135488 piece1955 = true :=
  (by decide +kernel)

def piece1956 : Cert := (.split .cap (.jump 391935 [3] (.jump 524287 [3,5,19] (.split .over (.jump 747871 [29] (.split .cap (.jump 1495743 [3,11] (.jump 1685503 [3] (.split .over (.jump 2373247 [7,233] (.split .over (.jump 3135487 [5,37] (.split .cap piece1955)))))))))))))
theorem checked1956 : check [23371,18541,16381,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 195967 piece1956 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1955)))))))))))))

def piece1957 : Cert := (.split .cap (.jump 93487 [3] (.split .cap (.jump 131071 [3,7] (.split (.jump 195967 [3,23] (.split .cap (.jump 373951 [3,11] (.split .cap (.jump 524287 [3,5,19] .under))))) (.jump 195967 [3,23] (.split .cap (.jump 373951 [3] .under))))))))
theorem checked1957 : check [18541,16381,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 48991 piece1957 = true :=
  (by decide +kernel)

def piece1958 : Cert := (.split (.jump 149503 [3] (.split (.jump 195967 [11] (.split .cap (.jump 391935 [3,5,7,11,19] (.jump 524287 [3,5,19] .under)))) (.jump 195967 [11] (.split .cap (.jump 391935 [3,5,7,11,19,241] .under))))) (.jump 149503 [3] (.split (.jump 195967 [11] (.split .cap (.jump 391935 [3,5,7,19] .under))) (.jump 195967 [11] (.split .cap (.jump 391935 [3,5,7,19,241] .under))))))
theorem checked1958 : check [23371,16381,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1958 = true :=
  (by decide +kernel)

def piece1959 : Cert := (.split (.jump 131071 [3,7] (.split (.jump 195967 [11,19] (.split .cap (.jump 391935 [3,11] (.jump 524287 [3,5,19] .under)))) (.jump 195967 [11,19] (.split .cap (.jump 391935 [3] .under))))) (.jump 120157 [3,7] (.split (.jump 131071 [3,7] (.split (.jump 195967 [11] (.split .cap (.jump 391935 [3,5,11,19,167] (.jump 524287 [3,19] .under)))) (.jump 195967 [11] (.split .cap (.jump 391935 [3,5,19,167] .under))))) (.jump 131071 [3,7] piece1958))))
theorem checked1959 : check [23371,16381,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 74167 piece1959 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1958))))

def piece1960 : Cert := (.split (.jump 149503 [3] (.split (.jump 195967 [3] (.split .cap (.jump 373951 [3,5,7,11] .under))) (.jump 195967 [3] (.split .cap (.jump 373951 [3,5,7,11,241] .under))))) (.jump 149503 [3] (.split (.jump 195967 [3] .under) (.jump 195967 [3] .under))))
theorem checked1960 : check [16381,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1960 = true :=
  (by decide +kernel)

def piece1961 : Cert := (.split (.jump 93487 [] (.split .cap (.jump 131071 [3,7] (.split (.jump 195967 [3,19] (.split .cap (.jump 373951 [3,11] .under))) (.jump 195967 [3,19] .under))))) (.jump 93487 [3] (.split .cap (.jump 120157 [3,7] (.split (.jump 131071 [3,7] (.split (.jump 195967 [3] (.split .cap (.jump 373951 [3,5,11,167] .under))) (.jump 195967 [3] .under))) (.jump 131071 [3,7] piece1960))))))
theorem checked1961 : check [16381,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 74167 piece1961 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1960))))))

def piece1962 : Cert := (.split (.jump 23371 [] (.split (.jump 46743 [3,5,7,11,43,181] (.jump 48991 [] (.split .cap (.jump 97983 [3] (.jump 131071 [3,7] (.split .over (.jump 195967 [11,23] piece1956))))))) (.jump 46743 [3,5,7,11,181] (.jump 48991 [3] piece1957)))) (.jump 23371 [3] (.split (.jump 46743 [3,5,7,43,181] (.jump 48991 [] (.split .cap (.jump 74167 [3,7] piece1959)))) (.jump 46743 [3,5,7,181] (.jump 48991 [3] (.split .cap (.jump 74167 [3,7] piece1961)))))))
theorem checked1962 : check [16381,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 18541 piece1962 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1956))))))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1957)))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1959)))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1961)))))))

def piece1963 : Cert := (.split .cap (.jump 97983 [3,7] (.jump 131071 [3,7] (.split (.jump 195967 [11,23] (.split .cap (.jump 262111 [3] (.split (.jump 524221 [3,5,11] .under) (.jump 524223 [3,5,11] .under))))) (.jump 195967 [11,23] (.split .cap (.jump 262111 [3] .under)))))))
theorem checked1963 : check [23371,18541,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 48991 piece1963 = true :=
  (by decide +kernel)

def piece1964 : Cert := (.split (.jump 131071 [3,7] (.split (.jump 195967 [11,19] .under) (.jump 195967 [11,19] .under))) (.jump 120157 [3,7] (.split (.jump 131071 [3] .under) (.jump 131071 [3] (.split (.jump 149503 [3] (.split (.jump 195967 [11] .under) (.jump 195967 [11] .under))) (.jump 149503 [3] .under))))))
theorem checked1964 : check [23371,8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 74167 piece1964 = true :=
  (by decide +kernel)

def piece1965 : Cert := (.split (.jump 46743 [3,5,7,43] (.jump 48991 [] (.split .cap (.jump 74167 [3,7] piece1964)))) (.jump 46743 [3,5,7] (.jump 48991 [3] (.split .cap (.jump 74167 [3,7] (.split (.jump 93487 [] (.split .cap (.jump 131071 [3,7] .under))) (.jump 93487 [3] (.split .cap (.jump 120157 [3,7] .under)))))))))
theorem checked1965 : check [8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 23371 piece1965 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1964)))) (by decide +kernel))

def piece1966 : Cert := (.split (.jump 23371 [] (.split (.jump 46743 [3,5,7,11,43] (.jump 48991 [] piece1963)) (.jump 46743 [3,5,7,11] (.jump 48991 [3] (.split .cap (.jump 93487 [3,7] (.split .cap (.jump 131071 [3,7] (.split (.jump 195967 [3,23] .under) (.jump 195967 [3,23] .under)))))))))) (.jump 23371 [3] piece1965))
theorem checked1966 : check [8191,5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 18541 piece1966 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1963)) (by decide +kernel))) (checkJump (by decide +kernel) checked1965))

def piece1967 : Cert := (.split (.jump 23371 [] (.split (.jump 46743 [3,5,7,11,43] (.jump 48991 [] (.split .cap (.jump 97983 [3] .under)))) (.jump 46743 [3,5,7,11] (.jump 48991 [3] (.split .cap (.jump 93487 [3] .under)))))) (.jump 23371 [3] (.split (.jump 46743 [3,5,7,43] (.jump 48991 [] (.split .cap (.jump 74167 [3,7] .under)))) (.jump 46743 [3,5,7] (.jump 48991 [3] (.split .cap (.jump 74167 [3,7] .under)))))))
theorem checked1967 : check [5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 18541 piece1967 = true :=
  (by decide +kernel)

def piece1968 : Cert := (.split (.jump 18687 [3,5,37] (.jump 23371 [] (.split (.jump 46743 [3,5,7,43] (.jump 48991 [] (.split .cap (.jump 97983 [3,7,41] (.jump 131071 [3,7] .under))))) (.jump 46743 [3,5,7] (.jump 48991 [3] (.split .cap (.jump 93487 [3,7,41] .under))))))) (.jump 18541 [3,5,37] piece1967))
theorem checked1968 : check [5843,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 9343 piece1968 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1967))

def piece1969 : Cert := (.split (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 4194271 [3,5,7,11,41] (.split (.jump 6241033 [3,5,17] (.split .cap (.jump 12482067 [3,7,31,47,71] (.jump 23859103 [3,5,7,19,113,563,1447] .under)))) (.jump 6241033 [3,5,17] (.split .cap (.jump 12482067 [3,7,31,47,71] .under))))))) (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 4194271 [3,5,7,11,23,41] (.split (.jump 6241033 [3,5,17] (.split .cap (.jump 12482067 [3,5,7,11,31,47,71] .under))) (.jump 6241033 [3,5,17] (.split .cap (.jump 12482067 [3,5,7,11,31,47,71] .under))))))))
theorem checked1969 : check [1048573,524287,524221,262111,131071,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1685503 piece1969 = true :=
  (by decide +kernel)

def piece1970 : Cert := (.split (.jump 3135487 [3,7,37,41] (.split .cap (.jump 4194271 [3,5,7,11,41] (.split (.jump 6241033 [3,5,17] (.split .cap (.jump 12482067 [3,7,31,47,71] .under))) (.jump 6241033 [3,5,17] (.split .cap (.jump 12482067 [3,7,31,47,71] .under))))))) (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 4194271 [3,5,7,11,23,41] (.split (.jump 6241033 [3,5,17] (.split .cap (.jump 12482067 [3,5,7,11,31,47,71] .under))) (.jump 6241033 [3,5,17] (.split .cap (.jump 12482067 [3,5,7,11,31,47,71] .under))))))))
theorem checked1970 : check [524287,524221,262111,131071,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1685503 piece1970 = true :=
  (by decide +kernel)

def piece1971 : Cert := (.split .cap (.jump 1572543 [3,5,11,13,17,71,331] (.jump 1685503 [3] (.split (.jump 3135487 [3,7,37,41] (.split .cap (.jump 4194271 [3,5,7,11,41] (.split (.jump 6241033 [3,5,17] .under) (.jump 6241033 [3,5,17] .under))))) (.jump 3135487 [3,5,7,37,41] (.split .cap (.jump 4194271 [3,5,7,11,23,41] .under)))))))
theorem checked1971 : check [524221,262111,131071,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 786271 piece1971 = true :=
  (by decide +kernel)

def piece1972 : Cert := (.split (.jump 3135487 [3,5,7,13,37,41] (.split .cap (.jump 4194271 [3,5,7,11] (.split (.jump 6241033 [3,5,17] .under) (.jump 6241033 [3,5,17] .under))))) (.jump 3135487 [3,5,7,13,37,41] (.split .cap (.jump 4194271 [3,5,7,11,23] (.split (.jump 6241033 [3,5,17] .under) (.jump 6241033 [3,5,17] .under))))))
theorem checked1972 : check [1048573,524287,262111,131071,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1685503 piece1972 = true :=
  (by decide +kernel)

def piece1973 : Cert := (.split (.jump 1685503 [3,5,11,331] piece1972) (.jump 1685503 [3,5,11,331] (.split (.jump 3135487 [3,7,13,37,41] (.split .cap (.jump 4194271 [3,5,7,11] (.split (.jump 6241033 [3,5,17] .under) (.jump 6241033 [3,5,17] .under))))) (.jump 3135487 [3,5,7,13,37,41] (.split .cap (.jump 4194271 [3,5,7,11,23] .under))))))
theorem checked1973 : check [524287,262111,131071,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048573 piece1973 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1972) (by decide +kernel))

def piece1974 : Cert := (.split (.jump 524287 [3] (.split (.jump 786271 [3,11] (.split .cap (.jump 1048573 [3,5,13,17,71] (.split (.jump 1685503 [3,5,11,331] piece1969) (.jump 1685503 [3,5,11,331] piece1970))))) (.jump 786271 [3,11] piece1971))) (.jump 524287 [3] (.split (.jump 786271 [3,11] (.split .cap (.jump 1048573 [3,5,13,17,71] piece1973))) (.jump 786271 [3,11] (.split .cap (.jump 1572543 [3,5,11,13,17,71,331] (.jump 1685503 [3] (.split (.jump 3135487 [3,7,13,37,41] .under) (.jump 3135487 [3,5,7,13,37,41] .under)))))))))
theorem checked1974 : check [262111,131071,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524221 piece1974 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1969) (checkJump (by decide +kernel) checked1970))))) (checkJump (by decide +kernel) checked1971))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1973))) (by decide +kernel))))

def piece1975 : Cert := (.split (.jump 2096893 [3,37] (.split (.jump 3135487 [3,5,7,41] (.split .cap (.jump 4194271 [3,5,7,11] .under))) (.jump 3135487 [3,5,7,41] (.split .cap (.jump 4194271 [3,5,7,11] .under))))) (.jump 2096893 [3,37] (.split (.jump 3135487 [3,5,7,41] (.split .cap (.jump 4194271 [3,5,7,11,23] .under))) (.jump 3135487 [3,5,7,41] .under))))
theorem checked1975 : check [1048573,1048447,524287,131071,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1685503 piece1975 = true :=
  (by decide +kernel)

def piece1976 : Cert := (.split (.jump 1048573 [13] (.split (.jump 1685503 [3,5,11,331] piece1975) (.jump 1685503 [3,5,11,331] (.split (.jump 2096893 [3,37] (.split (.jump 3135487 [3,7,41] .under) (.jump 3135487 [3,7,41] .under))) (.jump 2096893 [3,37] (.split (.jump 3135487 [3,5,7,41] .under) (.jump 3135487 [3,5,7,41] .under))))))) (.jump 1048573 [13] (.split (.jump 1685503 [3,5,11,331] (.split (.jump 3135487 [3,5,7,37,41,71] .under) (.jump 3135487 [3,5,7,37,41,71] .under))) (.jump 1685503 [3,5,11,331] (.split (.jump 3135487 [3,7,37,41,71] .under) (.jump 3135487 [3,5,7,37,41,71] .under))))))
theorem checked1976 : check [524287,131071,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1048447 piece1976 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1975) (by decide +kernel))) (by decide +kernel))

def piece1977 : Cert := (.split .cap (.jump 1048447 [3,5,17,71] (.split (.jump 1685503 [3,5,11,13,331] (.split (.jump 2096893 [3,37] (.split (.jump 3135487 [3,7,41] .under) (.jump 3135487 [3,7,41] .under))) (.jump 2096893 [3,37] .under))) (.jump 1685503 [3,5,11,13,331] (.split (.jump 3135487 [3,7,37,41,71] .under) (.jump 3135487 [3,5,7,37,41,71] .under))))))
theorem checked1977 : check [131071,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 786271 piece1977 = true :=
  (by decide +kernel)

def piece1978 : Cert := (.split (.jump 786271 [3,11] (.split .cap (.jump 1048573 [3,5,17,71] (.split (.jump 1685503 [3,5,11,331] (.split (.jump 3135487 [3,5,7,37,41] .under) (.jump 3135487 [3,5,7,37,41] .under))) (.jump 1685503 [3,5,11,331] (.split (.jump 3135487 [3,7,37,41] .under) (.jump 3135487 [3,5,7,37,41] .under))))))) (.jump 786271 [3,11] (.split .cap (.jump 1572543 [3,5,11,17,71,331] .under))))
theorem checked1978 : check [524221,262111,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524287 piece1978 = true :=
  (by decide +kernel)

def piece1979 : Cert := (.split (.jump 524287 [] piece1978) (.jump 524287 [] (.split (.jump 786271 [3,11] (.split .cap (.jump 1048573 [3,5,17,71] (.split (.jump 1685503 [3,5,11,331] .under) (.jump 1685503 [3,5,11,331] .under))))) (.jump 786271 [3,11] (.split .cap (.jump 1572543 [3,5,11,17,71,331] .under))))))
theorem checked1979 : check [262111,24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524221 piece1979 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1978) (by decide +kernel))

def piece1980 : Cert := (.split (.jump 786271 [3,11] (.split .cap (.jump 1048447 [3,5,17,71] (.split (.jump 1048573 [] (.split (.jump 1685503 [3,5,11,331] .under) (.jump 1685503 [3,5,11,331] .under))) (.jump 1048573 [] (.split (.jump 1685503 [3,5,11,331] .under) (.jump 1685503 [3,5,11,331] .under))))))) (.jump 786271 [3,11] (.split .cap (.jump 1048447 [3,5,17,71] .under))))
theorem checked1980 : check [24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524287 piece1980 = true :=
  (by decide +kernel)

def piece1981 : Cert := (.split (.jump 195967 [3] (.split .cap (.jump 262111 [3,5,7,23] (.split (.jump 524221 [3,5,11,19] piece1974) (.jump 524223 [3,5,11,19] (.jump 524287 [3] (.split (.jump 786271 [3,11] (.split .cap (.jump 1048447 [3,5,17,71] piece1976))) (.jump 786271 [3,11] piece1977)))))))) (.jump 195967 [3] (.split .cap (.jump 262111 [3,5,7,23] (.split (.jump 524221 [3,5,11,19] piece1979) (.jump 524223 [3,5,11,19] (.jump 524287 [3] piece1980)))))))
theorem checked1981 : check [24571,9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1981 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1974) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1976))) (checkJump (by decide +kernel) checked1977)))))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1979) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1980)))))))

def piece1982 : Cert := (.split (.jump 195967 [3] (.split .cap (.jump 262111 [3,5,7,23] (.split (.jump 524221 [3,5,11,19] .under) (.jump 524223 [3,5,11,19] .under))))) (.jump 195967 [3] (.split .cap (.jump 262111 [3,5,7,23] (.split (.jump 524221 [3,5,11,19] .under) (.jump 524223 [3,5,11,19] .under))))))
theorem checked1982 : check [9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1982 = true :=
  (by decide +kernel)

def piece1983 : Cert := (.split .over (.jump 16381 [5] (.split .over (.jump 24571 [3,5] (.split (.jump 48991 [3,5,7] (.split .cap (.jump 97983 [3,5,7,41,157] (.jump 131071 [3,7] piece1981)))) (.jump 48991 [3,5,7] (.split .cap (.jump 97983 [3,5,7,41] (.jump 131071 [3,7] piece1982)))))))))
theorem checked1983 : check [9343,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 15583 piece1983 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1981)))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1982)))))))))

def piece1984 : Cert := (.split .cap (.jump 6241033 [3,5,11,17,19,113,1249] (.split .cap (.jump 12482067 [3,5,7,11,47,53,541] (.jump 14349463 [3,7,31,563] (.split .cap (.jump 28698927 [3,5,7,13,113,643] (.jump 33548287 [3,89,139] (.split (.jump 38273023 [3,31,131] (.split (.jump 76546047 [3,5,23,31,61,97,397,2213] .under) (.jump 76546047 [3,5,23,31,41,43,61,97,397,2213] .under))) (.jump 38273023 [3,5,31,131] .under))))))))))
theorem checked1984 : check [24571,16381,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 3135487 piece1984 = true :=
  (by decide +kernel)

def piece1985 : Cert := (.jump 195967 [] (.split .cap (.jump 391935 [3,5,7,19,241] (.jump 524287 [3,5,19,23] (.split .over (.jump 786271 [3,5,11] (.split .cap (.jump 1572543 [3,5,7,17,71,523] (.jump 1685503 [3] (.split .over (.jump 1994623 [3,31] (.split .over (.jump 3135487 [3,5,7,13,41,233] piece1984)))))))))))))
theorem checked1985 : check [24571,16381,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 149504 piece1985 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1984)))))))))))))

def piece1986 : Cert := (.split (.jump 195967 [19] (.split .cap (.jump 391935 [3,11] (.jump 524287 [3,5,11,19] (.split (.jump 1048573 [3,5,11,13] (.split (.jump 1572607 [3] .under) (.jump 1572607 [3] .under))) (.jump 1048575 [3,5,11,13] .under)))))) (.jump 195967 [19] (.split .cap (.jump 391935 [3] (.jump 524287 [3,5,11,19] (.split (.jump 1048573 [3,5,11] .under) (.jump 1048575 [3,5,11] .under)))))))
theorem checked1986 : check [74167,16381,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 131071 piece1986 = true :=
  (by decide +kernel)

def piece1987 : Cert := (.split (.jump 195967 [] (.split .cap (.jump 391935 [3,5,7,11,19] (.jump 524287 [3,5,11,19] (.split (.jump 1048573 [3,11,13,17,71] .under) (.jump 1048575 [3,11,13,17,71] .under)))))) (.jump 195967 [] (.split .cap (.jump 391935 [3,5,7,11,19,241] (.jump 524287 [3,5,11,19,23] (.split (.jump 1048573 [3,5,7,11,13,17,71] .under) (.jump 1048575 [3,5,7,11,13,17,71] .under)))))))
theorem checked1987 : check [131071,16381,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 149503 piece1987 = true :=
  (by decide +kernel)

def piece1988 : Cert := (.split (.jump 131071 [3,7] (.split (.jump 195967 [] (.split .cap (.jump 391935 [3,5,11,19,167] (.jump 524287 [3,5,11,19] (.split (.jump 1048573 [3,5,11,13,17] .under) (.jump 1048575 [3,5,11,13,17] .under)))))) (.jump 195967 [] (.split .cap (.jump 391935 [3,5,19,167] (.jump 524287 [3,5,11,19] .under)))))) (.jump 131071 [3,7] (.split (.jump 149503 [3] piece1987) (.jump 149503 [3] (.split (.jump 195967 [] (.split .cap (.jump 391935 [3,5,7,19] (.jump 524287 [3,5,11,19] .under)))) (.jump 195967 [] (.split .cap (.jump 391935 [3,5,7,19,241] (.jump 524287 [3,5,11,19,23] .under)))))))))
theorem checked1988 : check [16381,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 120157 piece1988 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1987) (by decide +kernel))))

def piece1989 : Cert := (.split (.jump 48991 [3,5,7,181] (.split .cap (.jump 74167 [3,7,157] (.split .over (.jump 120157 [3,7] (.split .over (.jump 131071 [3,7] (.split .over (.jump 149503 [3] (.split .over piece1985)))))))))) (.jump 48991 [3,5,7,181] (.split .cap (.jump 74167 [3,7] (.split (.jump 131071 [3,7] piece1986) (.jump 120157 [3,7] piece1988))))))
theorem checked1989 : check [16381,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 24571 piece1989 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1985)))))))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1986) (checkJump (by decide +kernel) checked1988))))))

def piece1990 : Cert := (.split (.jump 3135487 [] (.split .cap (.jump 4746493 [3,5,11,41] (.split (.jump 9492987 [3,5,47] (.jump 18985973 [3,7,563,1447] (.jump 37971945 [3,31,173] (.jump 75943889 [3,5,23,29,97,2213] (.jump 151887777 [3,5,7] .under))))) (.jump 9492987 [3,47] (.jump 18985973 [3,7,563,1447] (.jump 37971945 [3,5,31] (.jump 75943889 [3,5,23,29,97,2213] .under)))))))) (.jump 3135487 [] (.split .cap (.jump 6270975 [3,5,11,41] (.jump 9492991 [3,47] (.split (.jump 18985983 [3,7,563,1447] (.jump 37971965 [3,31] .under)) (.jump 18985983 [3,7,563,1447] (.jump 37971965 [3,31] .under))))))))
theorem checked1990 : check [1994623,1685503,524221,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1990 = true :=
  (by decide +kernel)

def piece1991 : Cert := (.split (.jump 3135487 [] (.split .cap (.jump 4746493 [3,5,11,41] (.split (.jump 9492987 [3,5,47] (.jump 18985973 [3,7,563,1447] (.jump 37971945 [3,31,139,173] .under))) (.jump 9492987 [3,5,47] (.jump 18985973 [3,7,563,1447] .under)))))) (.jump 3135487 [] (.split .cap (.jump 6270975 [3,5,11,41] (.jump 9492991 [3,5,47] (.split (.jump 18985983 [3,7,563,1447] .under) (.jump 18985983 [3,7,563,1447] .under)))))))
theorem checked1991 : check [1685503,524221,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1991 = true :=
  (by decide +kernel)

def piece1992 : Cert := (.split (.jump 3135487 [5] (.split .cap (.jump 4746493 [3,5,11,41] (.split (.jump 9492987 [3,5,47] (.jump 18985973 [3,7,11,563,1447] (.jump 37971945 [3,31,173,643] .under))) (.jump 9492987 [3,5,47] (.jump 18985973 [3,7,11,563,1447] .under)))))) (.jump 3135487 [5] (.split .cap (.jump 6270975 [3,5,11,41] (.jump 9492991 [3,5,47] (.split (.jump 18985983 [3,7,11,563,1447] .under) (.jump 18985983 [3,7,11,563,1447] .under)))))))
theorem checked1992 : check [1994623,524221,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1992 = true :=
  (by decide +kernel)

def piece1993 : Cert := (.jump 2373247 [3,7] (.split (.jump 3135487 [5] (.split .cap (.jump 4746493 [3,11,41] (.split (.jump 9492987 [3,5,47] (.jump 18985973 [3,7,11,563,1447] .under)) (.jump 9492987 [3,5,47] (.jump 18985973 [3,7,11,563,1447] .under)))))) (.jump 3135487 [5] (.split .cap (.jump 6270975 [3,11,41] (.jump 9492991 [3,5,47] .under))))))
theorem checked1993 : check [524221,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1994624 piece1993 = true :=
  (by decide +kernel)

def piece1994 : Cert := (.split .over (.jump 786271 [11,29] (.split .cap (.jump 1572543 [3,17] (.jump 1685503 [3] (.split (.jump 1994623 [] (.split (.jump 2373247 [3,7] piece1990) (.jump 2373247 [3,7] piece1991))) (.jump 1994623 [] (.split (.jump 2373247 [3,7] piece1992) piece1993))))))))
theorem checked1994 : check [524221,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 524287 piece1994 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1990) (checkJump (by decide +kernel) checked1991))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1992) checked1993))))))))

def piece1995 : Cert := (.split .over (.jump 2373247 [5,7,13] (.split .over (.jump 3135487 [] (.split .cap (.jump 6270975 [3,5,11] (.jump 9492991 [3,5,7,47,137] (.split (.jump 18985983 [3,7,563] (.jump 37971965 [3,5,31,139,761] (.jump 75943929 [3,5,23,97,439,2213] (.jump 151887857 [3,5,7,13,41] .under)))) (.jump 18985983 [3,7,563] (.jump 37971965 [3,5,31,139,761] (.jump 75943929 [3,5,7,11,23,97,2213] .under)))))))))))
theorem checked1995 : check [1685503,1048573,524287,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1994623 piece1995 = true :=
  (by decide +kernel)

def piece1996 : Cert := (.split (.jump 3135487 [5] (.split .cap (.jump 4746493 [3,11] (.split (.jump 9492987 [3,5,7,47,137] (.jump 18985973 [3,7,11,563] (.jump 37971945 [3,5,7,31,139,173,643,761] (.jump 75943889 [3,5,23,97,2213] .under)))) (.jump 9492987 [3,5,7,47,137] (.jump 18985973 [3,7,11,563] (.jump 37971945 [3,5,7,31,139,643,761] .under))))))) (.jump 3135487 [5] (.split .cap (.jump 6270975 [3,11] (.jump 9492991 [3,5,7,47,137] (.split (.jump 18985983 [3,7,11,563] (.jump 37971965 [3,5,7,31,139,643,761] .under)) (.jump 18985983 [3,7,11,563] (.jump 37971965 [3,5,7,31,139,643,761] .under))))))))
theorem checked1996 : check [1048573,524287,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1996 = true :=
  (by decide +kernel)

def piece1997 : Cert := (.split (.jump 2373247 [5,7,13] (.split .over (.jump 3135487 [5] (.split .cap (.jump 6270975 [3,5,11] (.jump 9492991 [3,5,7,47,137] (.split (.jump 18985983 [3,7,11,563] (.jump 37971965 [3,5,31,643,761] (.jump 75943929 [3,5,23,97,439,2213] .under))) (.jump 18985983 [3,7,11,563] (.jump 37971965 [3,5,31,643,761] (.jump 75943929 [3,5,7,11,23,97,2213] .under)))))))))) (.jump 2373247 [5,7,13] piece1996))
theorem checked1997 : check [1048573,524287,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 1994623 piece1997 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1996))

def piece1998 : Cert := (.split (.jump 9492987 [3,5,47,137] (.jump 16777183 [3,7,563] (.split (.jump 33554367 [3,5,761] (.jump 67108733 [3,5,23,31,173,2213] (.jump 134217465 [3,19,41,97] (.jump 255311743 [3,5,7,47,67,101] .under)))) (.jump 33554367 [3,761] (.jump 67108733 [3,5,23,31,173,2213] (.jump 134217465 [3,5,41,97] .under)))))) (.jump 9492987 [3,47,137] (.jump 16777183 [3,7,563] (.split (.jump 33554367 [3,5,761] (.jump 67108733 [3,5,23,31,2213] .under)) (.jump 33554367 [3,5,761] (.jump 67108733 [3,5,23,31,2213] .under))))))
theorem checked1998 : check [2373247,1994623,1685503,524287,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 4746493 piece1998 = true :=
  (by decide +kernel)

def piece1999 : Cert := (.split (.jump 3135487 [] (.split .cap (.jump 4746493 [3,5,11] piece1998))) (.jump 3135487 [] (.split .cap (.jump 6270975 [3,5,11] (.jump 9492991 [3,47,137] (.split (.jump 16777183 [3,7,563] (.split (.jump 33554367 [3,5,7,761] .under) (.jump 33554367 [3,7,761] .under))) (.jump 16777183 [3,7,563] (.split (.jump 33554367 [3,5,761] .under) (.jump 33554367 [3,761] .under)))))))))
theorem checked1999 : check [1994623,1685503,524287,262111,24571,18541,15583,8191,6143,1531,823,487,383,127,103,73,61,37,31,19,13,7,5] 2373247 piece1999 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1998))) (by decide +kernel))

end Five
