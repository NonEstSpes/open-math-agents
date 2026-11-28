import FiveShard12
namespace Five
open Search243
set_option maxRecDepth 8192
set_option maxHeartbeats 0
def piece1300 : Cert := (.split (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13,17] (.split (.jump 2097147 [3,5,11,139] .under) (.jump 2097147 [3,11,139] .under))) (.jump 1048575 [3,5,11,13,17] .under))) (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13] (.split (.jump 2097147 [3,5,11,13,139] .under) (.jump 2097147 [3,11,13,139] .under))) (.jump 1048575 [3,5,11,13] .under))))
theorem checked1300 : check [262111,210943,131071,13723,8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 524221 piece1300 = true :=
  (by decide +kernel)

def piece1301 : Cert := (.split (.jump 524221 [3,5,11] (.split (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13,17] .under) (.jump 1048575 [3,5,11,13,17] .under))) (.jump 524287 [3] (.split (.jump 1048573 [3,5,11,13] .under) (.jump 1048575 [3,5,11,13] .under))))) (.jump 524223 [3,5,11] (.jump 524287 [3] (.split (.jump 1048447 [3,5,11] .under) (.jump 1048447 [3,5,11] .under)))))
theorem checked1301 : check [131071,13723,8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 262111 piece1301 = true :=
  (by decide +kernel)

def piece1302 : Cert := (.split (.jump 262111 [3,29] (.split (.jump 524221 [3,5] (.split (.jump 524287 [] (.split (.jump 1048573 [3,5,11,17] .under) (.jump 1048575 [3,5,11,17] .under))) (.jump 524287 [] (.split (.jump 1048573 [3,5,11] .under) (.jump 1048575 [3,5,11] .under))))) (.jump 524223 [3,5] .under))) (.jump 262111 [3,29] (.split (.jump 524221 [3,5] .under) (.jump 524223 [3,5] .under))))
theorem checked1302 : check [13723,8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 210943 piece1302 = true :=
  (by decide +kernel)

def piece1303 : Cert := (.split (.jump 194911 [] (.split .cap (.jump 210943 [] (.split (.jump 262111 [3,29] (.split (.jump 524221 [3,5,11] piece1300) (.jump 524223 [3,5,11] (.jump 524287 [3] (.split (.jump 1048447 [3,5,11] .under) (.jump 1048447 [3,5,11] .under)))))) (.jump 262111 [3,29] piece1301))))) (.jump 194911 [] (.split .cap (.jump 210943 [] piece1302))))
theorem checked1303 : check [13723,8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 131071 piece1303 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1300) (by decide +kernel))) (checkJump (by decide +kernel) checked1301))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1302))))

def piece1304 : Cert := (.split (.jump 421887 [3,5,11,29] (.jump 524287 [3,19] (.split (.jump 770047 [3] (.split .cap (.jump 1048573 [3,5,11,13] .under))) (.jump 770047 [3] .under)))) (.jump 309823 [3,5,11,29] (.split .cap (.jump 524287 [3,19] (.split (.jump 770047 [3] .under) (.jump 770047 [3] .under))))))
theorem checked1304 : check [149503,131071,16381,8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 210943 piece1304 = true :=
  (by decide +kernel)

def piece1305 : Cert := (.split .cap (.jump 210943 [] (.split (.jump 421887 [3,5,7,11,29] (.jump 524287 [3,19] (.split (.jump 770047 [3,5] .under) (.jump 770047 [3,5] .under)))) (.jump 240607 [7] (.split (.jump 481215 [3,11,19,29] .under) (.jump 309823 [3,11,29] (.split .cap (.jump 524287 [3,19] .under))))))))
theorem checked1305 : check [131071,16381,8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 194911 piece1305 = true :=
  (by decide +kernel)

def piece1306 : Cert := (.split (.jump 194911 [3,11] (.split .cap (.jump 210943 [] (.split (.jump 421887 [3,5,29] (.jump 524287 [3,19] .under)) (.jump 309823 [3,5,29] (.split .cap (.jump 524287 [3,19] .under))))))) (.jump 194911 [3,11] (.split .cap (.jump 210943 [] (.split (.jump 421887 [3,5,7,29] .under) (.jump 240607 [7] (.split (.jump 481215 [3,19,29] .under) (.jump 309823 [3,29] (.split .cap (.jump 524287 [3,19] .under))))))))))
theorem checked1306 : check [16381,8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 149503 piece1306 = true :=
  (by decide +kernel)

def piece1307 : Cert := (.split (.jump 32763 [3,17,181] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7] (.jump 131071 [] (.split (.jump 149503 [] (.split (.jump 194911 [3,11] (.split .cap (.jump 210943 [] piece1304))) (.jump 194911 [3,11] piece1305))) (.jump 149503 [] piece1306)))))) (.jump 32763 [3,17] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7] (.jump 131071 [3] (.split (.jump 149503 [] (.split (.jump 194911 [3,11] .under) (.jump 194911 [3,11] .under))) (.jump 149503 [] .under)))))))
theorem checked1307 : check [8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 16381 piece1307 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1304))) (checkJump (by decide +kernel) checked1305))) (checkJump (by decide +kernel) checked1306)))))) (by decide +kernel))

def piece1308 : Cert := (.split (.jump 13723 [] (.split .over (.jump 16381 [83] (.split .over piece1299)))) (.jump 13723 [] (.split (.jump 16381 [83] (.split .over (.jump 32763 [3,5] (.jump 65525 [3,5,7] (.jump 131049 [3,7,311] (.jump 131071 [3] piece1303)))))) (.jump 16381 [11,83] piece1307))))
theorem checked1308 : check [8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1308 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1299)))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1303)))))) (checkJump (by decide +kernel) checked1307))))

def piece1309 : Cert := (.split (.jump 13183 [3,13,53] (.split .over (.jump 16381 [83] (.split .over (.jump 32763 [3,5,17] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7,41] (.jump 131071 [3] (.split .over (.jump 194911 [3,11] (.split .cap (.jump 210943 [] piece1288)))))))))))) (.jump 13183 [3,13,53] piece1308))
theorem checked1309 : check [8191,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 9343 piece1309 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1288)))))))))))) (checkJump (by decide +kernel) checked1308))

def piece1310 : Cert := (.split (.jump 26367 [3,5,83] (.jump 52733 [3,7,17] (.jump 105465 [3,5,41,263] (.jump 131071 [3] (.split (.jump 194911 [3,11] (.split .cap (.jump 389823 [3,5,11,29] (.jump 524287 [3,5] .under)))) (.jump 194911 [3,11] (.split .cap (.jump 389823 [3,5,29] .under)))))))) (.jump 26367 [3,5,17,83] (.jump 52733 [3,7,17] (.jump 105465 [3,5,41] (.jump 131071 [3] .under)))))
theorem checked1310 : check [9343,7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1310 = true :=
  (by decide +kernel)

def piece1311 : Cert := (.split (.jump 13723 [] (.split (.jump 27447 [3,5,83] (.jump 54893 [3,7] (.jump 109785 [3,5,263,311] (.jump 131071 [3] (.split (.jump 194911 [] .under) (.jump 194911 [] .under)))))) (.jump 27447 [3,5,83] (.jump 54893 [3,5,7,17] (.jump 109785 [3,5,263] .under))))) (.jump 13723 [] (.split (.jump 27447 [3,5,83] (.jump 54893 [3,5,7] (.jump 109785 [3,5,311] .under))) (.jump 27447 [3,11,17,83] (.jump 54893 [3,5,7,17] (.jump 109785 [3,5,7] .under))))))
theorem checked1311 : check [7927,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1311 = true :=
  (by decide +kernel)

def piece1312 : Cert := (.split (.jump 194911 [3,11] (.split .cap (.jump 262111 [3] (.split (.jump 524221 [3,5,11,67] .under) (.jump 524223 [3,5,11,67] .under))))) (.jump 194911 [3,11] (.split .cap (.jump 262111 [3] (.split (.jump 524221 [3,5,67] .under) (.jump 524223 [3,5,67] .under))))))
theorem checked1312 : check [13183,9343,8191,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 131071 piece1312 = true :=
  (by decide +kernel)

def piece1313 : Cert := (.split (.jump 194911 [3,11] (.split .cap (.jump 210943 [5] (.split (.jump 421887 [3,5,11] .under) (.jump 309823 [3,5,11] (.split .cap (.jump 524287 [3,19,67] .under))))))) (.jump 194911 [3,11] (.split .cap (.jump 210943 [5] (.split (.jump 421887 [3,5] .under) (.jump 309823 [3,5] .under))))))
theorem checked1313 : check [16381,9343,8191,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 131071 piece1313 = true :=
  (by decide +kernel)

def piece1314 : Cert := (.split (.jump 16381 [3] (.split .over (.jump 32763 [3,5,19] (.jump 65525 [3,7,17] (.jump 131049 [3,7,41,263] (.jump 131071 [3] piece1312)))))) (.jump 16381 [3] (.split (.jump 32763 [3,5,17,19,181] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7,41] (.jump 131071 [] piece1313)))) (.jump 32763 [3,5,17,19] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7,41] .under))))))
theorem checked1314 : check [9343,8191,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1314 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1312)))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1313)))) (by decide +kernel))))

def piece1315 : Cert := (.split (.jump 194911 [] (.split .cap (.jump 389823 [3,11] (.jump 524287 [3,5,19,67] (.split (.jump 1048573 [3,11,13] (.split (.jump 2029567 [3,29,139] .under) (.jump 2029567 [3,29,139] .under))) (.jump 1048575 [3,11,13] .under)))))) (.jump 194911 [] (.split .cap (.jump 389823 [3] (.jump 524287 [3,5,19,67] (.split (.jump 1048573 [3,11] .under) (.jump 1048575 [3,11] .under)))))))
theorem checked1315 : check [16381,13723,13183,8191,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 131071 piece1315 = true :=
  (by decide +kernel)

def piece1316 : Cert := (.jump 16381 [3] (.split (.jump 32763 [3,5,19,181] (.jump 65525 [3,7] (.jump 131049 [3,7,263,311] (.jump 131071 [] piece1315)))) (.jump 32763 [3,5,19] (.jump 65525 [3,7] (.jump 131049 [3,7,263,311] (.jump 131071 [3] (.split (.jump 194911 [] (.split .cap (.jump 262111 [3] .under))) (.jump 194911 [] .under))))))))
theorem checked1316 : check [13723,13183,8191,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 13724 piece1316 = true :=
  (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1315)))) (by decide +kernel)))

def piece1317 : Cert := (.split (.jump 149503 [5] (.split (.jump 194911 [11] (.split .cap (.jump 389823 [3,5,11] .under))) (.jump 194911 [11] (.split .cap (.jump 389823 [3,7,11] .under))))) (.jump 149503 [5] (.split (.jump 194911 [11] .under) (.jump 194911 [11] .under))))
theorem checked1317 : check [16381,13183,8191,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 131071 piece1317 = true :=
  (by decide +kernel)

def piece1318 : Cert := (.split (.jump 16381 [3] (.split (.jump 32763 [3,5,19,181] (.jump 65525 [3,5,7] (.jump 131049 [3,7,311] (.jump 131071 [] (.split (.jump 194911 [] .under) (.jump 194911 [] .under)))))) (.jump 32763 [3,5,19] (.jump 65525 [3,5,7] (.jump 131049 [3,7,311] .under))))) (.jump 16381 [3,11] (.split (.jump 32763 [3,17,19,181] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7] .under))) (.jump 32763 [3,17,19] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7] .under))))))
theorem checked1318 : check [8191,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 13723 piece1318 = true :=
  (by decide +kernel)

def piece1319 : Cert := (.split (.jump 13183 [3,13,53] piece1314) (.jump 13183 [3,13,53] (.split (.jump 13723 [] (.split piece1316 (.jump 16381 [3] (.split (.jump 32763 [3,5,19,181] (.jump 65525 [3,5,7,17] (.jump 131049 [3,7,263] (.jump 131071 [] piece1317)))) (.jump 32763 [3,5,19] (.jump 65525 [3,5,7,17] (.jump 131049 [3,7,263] .under))))))) (.jump 13723 [] piece1318))))
theorem checked1319 : check [8191,6091,1523,991,127,103,73,47,37,31,19,13,7,5] 9343 piece1319 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1314) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit checked1316 (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1317)))) (by decide +kernel))))) (checkJump (by decide +kernel) checked1318))))

def piece1320 : Cert := (.jump 13183 [3,13,53] (.split (.jump 13723 [] (.split (.jump 27447 [3,5] (.jump 54893 [3,7,19] (.jump 109785 [3,263,311] .under))) (.jump 27447 [3,5] (.jump 54893 [3,5,7,17,19] .under)))) (.jump 13723 [] (.split (.jump 27447 [3,5] (.jump 54893 [3,5,7,19] .under)) (.jump 27447 [3,11,17] (.jump 54893 [3,5,7,17,19] .under))))))
theorem checked1320 : check [6091,1523,991,127,103,73,47,37,31,19,13,7,5] 9344 piece1320 = true :=
  (by decide +kernel)

def piece1321 : Cert := (.split (.jump 8191 [] (.split (.jump 9343 [] piece1309) (.jump 9343 [] (.split (.jump 13183 [3,13,53] piece1310) (.jump 13183 [3,13,53] piece1311))))) (.jump 8191 [] (.split (.jump 9343 [] piece1319) (.jump 9343 [] (.split (.jump 13183 [3,13,53] (.split (.jump 26367 [3,5] (.jump 52733 [3,7,17,19] (.jump 105465 [3,41,263] .under))) (.jump 26367 [3,5,17] (.jump 52733 [3,7,17,19] (.jump 105465 [3,5,41] .under))))) piece1320)))))
theorem checked1321 : check [6091,1523,991,127,103,73,47,37,31,19,13,7,5] 7927 piece1321 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1309) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1310) (checkJump (by decide +kernel) checked1311))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1319) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1320)))))

def piece1322 : Cert := (.split (.jump 262143 [3,11,29,239] (.jump 524285 [3,5,19,31] (.jump 524287 [] (.split (.jump 770047 [3,41] (.split .cap (.jump 1048573 [3,5,13] (.split (.jump 1756483 [3,5,7,29,331] .under) (.jump 1756483 [3,5,7,29,331] .under))))) (.jump 770047 [3,41] (.split .cap (.jump 1540095 [3,5,13,331] .under))))))) (.jump 262143 [3,11,29,239] (.jump 524285 [3,5,19,31] (.jump 524287 [] (.split (.jump 770047 [3,41] .under) (.jump 770047 [3,41] .under))))))
theorem checked1322 : check [16381,13183,9343,8191,7927,1523,991,127,103,73,47,37,31,19,13,7,5] 131071 piece1322 = true :=
  (by decide +kernel)

def piece1323 : Cert := (.split (.jump 16381 [83] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7,17] (.jump 131049 [3,7,11,41,263] (.jump 131071 [] piece1322)))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7,17] (.jump 131049 [3,7,11,41,263] (.jump 131071 [3] (.split (.jump 262111 [3,11,29,239] .under) (.jump 262111 [3,11,29,239] .under)))))))) (.jump 16381 [83] (.split (.jump 32763 [3,5,7,17,181] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7,11,41] (.jump 131071 [] (.split (.jump 210943 [3,11,239] .under) (.jump 210943 [3,11,239] .under)))))) (.jump 32763 [3,5,7,17] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7,11,41] .under))))))
theorem checked1323 : check [9343,8191,7927,1523,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1323 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1322)))) (by decide +kernel))) (by decide +kernel))

def piece1324 : Cert := (.split (.jump 16381 [83] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7] (.jump 131049 [3,7,11,263,311] (.jump 131071 [] (.split (.jump 262143 [3,11,29] (.jump 524285 [3,5,19,31] .under)) (.jump 262143 [3,29] .under)))))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7] (.jump 131049 [3,7,11,263,311] .under))))) (.jump 16381 [83] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7,17] (.jump 131049 [3,7,11,263] .under))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7,17] (.jump 131049 [3,7,11,263] .under))))))
theorem checked1324 : check [13183,8191,7927,1523,991,127,103,73,47,37,31,19,13,7,5] 13723 piece1324 = true :=
  (by decide +kernel)

def piece1325 : Cert := (.split (.jump 16381 [83] (.split (.jump 32763 [3,5,7,181] (.jump 65525 [3,5,7] (.jump 131049 [3,7,11,311] .under))) (.jump 32763 [3,5,7] (.jump 65525 [3,5,7] (.jump 131049 [3,7,11,311] .under))))) (.jump 16381 [11,83] (.split (.jump 32763 [3,7,17,181] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7,11] .under))) (.jump 32763 [3,7,17] (.jump 65525 [3,5,7,17] .under)))))
theorem checked1325 : check [8191,7927,1523,991,127,103,73,47,37,31,19,13,7,5] 13723 piece1325 = true :=
  (by decide +kernel)

def piece1326 : Cert := (.split (.jump 13183 [3,53] (.split (.jump 26367 [3,5,7,83] (.jump 52733 [3,7,17] (.jump 105465 [3,5,11,41,263] .under))) (.jump 26367 [3,5,7,17,83] (.jump 52733 [3,7,17] .under)))) (.jump 13183 [3,53] (.split (.jump 13723 [] (.split (.jump 27447 [3,5,7,83] (.jump 54893 [3,7] .under)) (.jump 27447 [3,5,7,83] (.jump 54893 [3,5,7,17] .under)))) (.jump 13723 [] (.split (.jump 27447 [3,5,7,83] (.jump 54893 [3,5,7] .under)) (.jump 27447 [3,7,11,17,83] (.jump 54893 [3,5,7,17] .under)))))))
theorem checked1326 : check [7927,1523,991,127,103,73,47,37,31,19,13,7,5] 9343 piece1326 = true :=
  (by decide +kernel)

def piece1327 : Cert := (.split (.jump 16381 [3] (.split (.jump 32763 [3,5,7,19,181] (.jump 65525 [3,7,17] (.jump 131049 [3,7,11,41,263] .under))) (.jump 32763 [3,5,7,19] (.jump 65525 [3,7,17] (.jump 131049 [3,7,11,41,263] .under))))) (.jump 16381 [3] (.split (.jump 32763 [3,5,7,17,19,181] (.jump 65525 [3,5,7,17] (.jump 131049 [3,5,7,11,41] .under))) (.jump 32763 [3,5,7,17,19] (.jump 65525 [3,5,7,17] .under)))))
theorem checked1327 : check [9343,8191,1523,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1327 = true :=
  (by decide +kernel)

def piece1328 : Cert := (.jump 13723 [] (.split (.jump 16381 [3] (.split (.jump 32763 [3,5,7,19,181] (.jump 65525 [3,7] (.jump 131049 [3,7,11,263,311] .under))) (.jump 32763 [3,5,7,19] (.jump 65525 [3,7] .under)))) (.jump 16381 [3] (.split (.jump 32763 [3,5,7,19,181] (.jump 65525 [3,5,7,17] .under)) (.jump 32763 [3,5,7,19] (.jump 65525 [3,5,7,17] .under))))))
theorem checked1328 : check [13183,8191,1523,991,127,103,73,47,37,31,19,13,7,5] 13184 piece1328 = true :=
  (by decide +kernel)

def piece1329 : Cert := (.split piece1328 (.jump 13723 [] (.split (.jump 16381 [3] (.split (.jump 32763 [3,5,7,19,181] (.jump 65525 [3,5,7] .under)) (.jump 32763 [3,5,7,19] (.jump 65525 [3,5,7] .under)))) (.jump 16381 [3,11] (.split (.jump 32763 [3,7,17,19,181] (.jump 65525 [3,5,7,17] .under)) (.jump 32763 [3,7,17,19] (.jump 65525 [3,5,7,17] .under)))))))
theorem checked1329 : check [8191,1523,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1329 = true :=
  (checkSplit checked1328 (by decide +kernel))

def piece1330 : Cert := (.split (.jump 13183 [3,53] (.split (.jump 26367 [3,5,7] (.jump 52733 [3,7,17,19] .under)) (.jump 26367 [3,5,7,17] (.jump 52733 [3,7,17,19] .under)))) (.jump 13183 [3,53] (.split (.jump 13723 [] (.split (.jump 27447 [3,5,7] (.jump 54893 [3,7,19] .under)) (.jump 27447 [3,5,7] (.jump 54893 [3,5,7,17,19] .under)))) (.jump 13723 [] (.split (.jump 27447 [3,5,7] .under) (.jump 27447 [3,7,11,17] .under))))))
theorem checked1330 : check [1523,991,127,103,73,47,37,31,19,13,7,5] 9343 piece1330 = true :=
  (by decide +kernel)

def piece1331 : Cert := (.split (.jump 8191 [] (.split (.jump 9343 [] (.split (.jump 13183 [3,53] piece1323) (.jump 13183 [3,53] (.split (.jump 13723 [] piece1324) (.jump 13723 [] piece1325))))) (.jump 9343 [] piece1326))) (.jump 8191 [] (.split (.jump 9343 [] (.split (.jump 13183 [3,53] piece1327) (.jump 13183 [3,53] piece1329))) (.jump 9343 [] piece1330))))
theorem checked1331 : check [1523,991,127,103,73,47,37,31,19,13,7,5] 7927 piece1331 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1323) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1324) (checkJump (by decide +kernel) checked1325))))) (checkJump (by decide +kernel) checked1326))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1327) (checkJump (by decide +kernel) checked1329))) (checkJump (by decide +kernel) checked1330))))

def piece1332 : Cert := (.split (.jump 16381 [5,83] (.split (.jump 32763 [3,5,17,181] .under) (.jump 32763 [3,5,17] .under))) (.jump 16381 [5,83] (.split (.jump 18541 [3] (.split (.jump 37083 [3,7,11,17,181] .under) (.jump 37083 [3,5,7,17,181] .under))) (.jump 18541 [3] (.split (.jump 37083 [3,7,11,17] .under) (.jump 37083 [3,5,7,17] .under))))))
theorem checked1332 : check [8191,7927,4943,991,127,103,73,47,37,31,19,13,7,5] 13723 piece1332 = true :=
  (by decide +kernel)

def piece1333 : Cert := (.split (.jump 9343 [] (.split (.jump 16381 [3,5,53,83] (.split (.jump 32763 [3,5,17,181] .under) (.jump 32763 [3,5,17] .under))) (.jump 13723 [3,53] piece1332))) (.jump 9343 [] (.split (.jump 18687 [3,5,53,83] (.jump 37373 [3,5,7,17] .under)) (.jump 13723 [3,53] (.split (.jump 27447 [3,5,17,83] .under) (.jump 18541 [3,5,83] .under))))))
theorem checked1333 : check [7927,4943,991,127,103,73,47,37,31,19,13,7,5] 8191 piece1333 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1332))) (by decide +kernel))

def piece1334 : Cert := (.split (.jump 16381 [3,5] (.split (.jump 32763 [3,5,17,19,181] .under) (.jump 32763 [3,5,17,19] .under))) (.jump 16381 [3,5] (.split (.jump 18541 [3] (.split (.jump 37083 [3,7,11,17,19,181] .under) (.jump 37083 [3,5,7,17,19,181] .under))) (.jump 18541 [3] (.split .under (.jump 37083 [3,5,7,17,19] .under))))))
theorem checked1334 : check [8191,4943,991,127,103,73,47,37,31,19,13,7,5] 13723 piece1334 = true :=
  (by decide +kernel)

def piece1335 : Cert := (.split (.jump 9343 [] (.split (.jump 16381 [3,5,53] (.split (.jump 32763 [3,5,17,19,181] .under) (.jump 32763 [3,5,17,19] .under))) (.jump 13723 [3,53] piece1334))) (.jump 9343 [] (.split (.jump 18687 [3,5,53] .under) (.jump 13723 [3,53] (.split .under (.jump 18541 [3,5] .under))))))
theorem checked1335 : check [4943,991,127,103,73,47,37,31,19,13,7,5] 8191 piece1335 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1334))) (by decide +kernel))

def piece1336 : Cert := (.split (.jump 24571 [3,5,17] (.split (.jump 26161 [] (.split (.jump 52321 [3,7,17,157,181] .under) (.jump 52323 [3,7,17,157,181] .under))) (.jump 26161 [] (.split (.jump 52321 [3,7,17,181] .under) (.jump 52323 [3,7,17,181] .under))))) (.jump 24571 [3,5,17] (.split (.jump 26161 [] (.split (.jump 52321 [3,7,17,157] .under) (.jump 52323 [3,7,17,157] .under))) (.jump 26161 [] (.split .under (.jump 52323 [3,7,17] .under))))))
theorem checked1336 : check [9343,8191,7927,6143,991,127,103,73,47,37,31,19,13,7,5] 16381 piece1336 = true :=
  (by decide +kernel)

def piece1337 : Cert := (.split (.jump 18541 [3] (.split (.jump 24571 [3] (.split (.jump 49143 [3,5,7,11,17,157,181] .under) (.jump 49143 [3,5,7,11,17,181] .under))) (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,17,157,181] .under) (.jump 49143 [3,5,7,17,181] .under))))) (.jump 18541 [3] (.split (.jump 24571 [3] (.split (.jump 49143 [3,5,7,11,17,157] .under) (.jump 49143 [3,5,7,11,17] .under))) (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,17,157] .under) (.jump 49143 [3,5,7,17] .under))))))
theorem checked1337 : check [13183,8191,7927,6143,991,127,103,73,47,37,31,19,13,7,5] 16381 piece1337 = true :=
  (by decide +kernel)

def piece1338 : Cert := (.split (.jump 18541 [3] (.split (.jump 24571 [3,17] (.split (.jump 49143 [3,7,11,17,157,181] .under) (.jump 49143 [3,7,11,17,181] .under))) (.jump 24571 [3,5,17] (.split (.jump 26161 [] (.split .under (.jump 52323 [3,5,7,17,157,181] .under))) (.jump 26161 [] .under))))) (.jump 18541 [3] (.split (.jump 24571 [3,17] .under) (.jump 24571 [3,5,17] .under))))
theorem checked1338 : check [8191,7927,6143,991,127,103,73,47,37,31,19,13,7,5] 16381 piece1338 = true :=
  (by decide +kernel)

def piece1339 : Cert := (.split (.jump 13723 [] (.split (.jump 16381 [5,83] (.split (.jump 24571 [3] (.split (.jump 49143 [3,5,7,157,181] .under) (.jump 49143 [3,5,7,181] .under))) (.jump 24571 [3] (.split (.jump 49143 [3,5,7,157] .under) (.jump 49143 [3,5,7] .under))))) (.jump 16381 [5,83] piece1337))) (.jump 13723 [] (.split (.jump 16381 [5,83] (.split (.jump 24571 [3] (.split (.jump 26161 [] (.split .under (.jump 52323 [3,5,7,157,181] .under))) (.jump 26161 [] .under))) (.jump 24571 [3] .under))) (.jump 16381 [5,11,83] piece1338))))
theorem checked1339 : check [8191,7927,6143,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1339 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1337))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1338))))

def piece1340 : Cert := (.split (.jump 13183 [3,53] (.split (.jump 16381 [5,83] (.split (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,17,157,181] .under) (.jump 49143 [3,5,7,17,181] .under))) (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,17,157] .under) (.jump 49143 [3,5,7,17] .under))))) (.jump 16381 [5,83] piece1336))) (.jump 13183 [3,53] piece1339))
theorem checked1340 : check [8191,7927,6143,991,127,103,73,47,37,31,19,13,7,5] 9343 piece1340 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1336))) (checkJump (by decide +kernel) checked1339))

def piece1341 : Cert := (.split (.jump 13183 [3,53] (.split (.jump 24571 [3,5,83] .under) (.jump 24571 [3,5,17,83] .under))) (.jump 13183 [3,53] (.split (.jump 13723 [] (.split (.jump 24571 [3,5,83] .under) (.jump 18541 [3,5,83] (.split .under (.jump 24571 [3,5] .under))))) (.jump 13723 [] (.split (.jump 24571 [3,5,83] .under) (.jump 18541 [3,5,11,83] .under))))))
theorem checked1341 : check [7927,6143,991,127,103,73,47,37,31,19,13,7,5] 9343 piece1341 = true :=
  (by decide +kernel)

def piece1342 : Cert := (.split (.jump 16381 [3,5] (.split (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,17,19,157,181] .under) (.jump 49143 [3,5,7,17,19,181] .under))) (.jump 24571 [3,5] (.split (.jump 49143 [3,5,7,17,19,157] .under) (.jump 49143 [3,5,7,17,19] .under))))) (.jump 16381 [3,5] (.split (.jump 24571 [3,5,17] (.split (.jump 26161 [] (.split .under (.jump 52323 [3,7,17,19,157,181] .under))) (.jump 26161 [] .under))) (.jump 24571 [3,5,17] .under))))
theorem checked1342 : check [9343,8191,6143,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1342 = true :=
  (by decide +kernel)

def piece1343 : Cert := (.split (.jump 16381 [3,5] (.split (.jump 24571 [3] .under) (.jump 24571 [3] .under))) (.jump 16381 [3,5] (.split (.jump 18541 [3] (.split (.jump 24571 [3] .under) (.jump 24571 [3,5] .under))) (.jump 18541 [3] (.split (.jump 24571 [3] .under) (.jump 24571 [3,5] .under))))))
theorem checked1343 : check [13183,8191,6143,991,127,103,73,47,37,31,19,13,7,5] 13723 piece1343 = true :=
  (by decide +kernel)

def piece1344 : Cert := (.split (.jump 16381 [3,5] (.split (.jump 24571 [3] .under) (.jump 24571 [3] .under))) (.jump 16381 [3,5,11] (.split (.jump 18541 [3] (.split (.jump 24571 [3,17] .under) (.jump 24571 [3,5,17] .under))) (.jump 18541 [3] (.split (.jump 24571 [3,17] .under) (.jump 24571 [3,5,17] .under))))))
theorem checked1344 : check [8191,6143,991,127,103,73,47,37,31,19,13,7,5] 13723 piece1344 = true :=
  (by decide +kernel)

def piece1345 : Cert := (.split (.jump 13183 [3,53] (.split (.jump 24571 [3,5] .under) (.jump 24571 [3,5,17] .under))) (.jump 13183 [3,53] (.split (.jump 13723 [] (.split (.jump 24571 [3,5] .under) (.jump 18541 [3,5] .under))) (.jump 13723 [] (.split (.jump 24571 [3,5] .under) (.jump 18541 [3,5,11] .under))))))
theorem checked1345 : check [6143,991,127,103,73,47,37,31,19,13,7,5] 9343 piece1345 = true :=
  (by decide +kernel)

def piece1346 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [] piece1340) (.jump 9343 [] piece1341))) (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,53] piece1342) (.jump 13183 [3,53] (.split (.jump 13723 [] piece1343) (.jump 13723 [] piece1344))))) (.jump 9343 [] piece1345))))
theorem checked1346 : check [6143,991,127,103,73,47,37,31,19,13,7,5] 7927 piece1346 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1340) (checkJump (by decide +kernel) checked1341))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1342) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1343) (checkJump (by decide +kernel) checked1344))))) (checkJump (by decide +kernel) checked1345))))

def piece1347 : Cert := (.split (.jump 16381 [5,83] (.split (.jump 18047 [3] (.split .cap (.jump 36095 [3,5,7,37,59,181] .under))) (.jump 18047 [3] (.split .cap (.jump 36095 [3,5,7,37,59] .under))))) (.jump 16381 [5,83] (.split (.jump 18047 [3] (.split .cap (.jump 26161 [3,5,17,37] .under))) (.jump 18047 [3] (.split .cap (.jump 26161 [3,5,17,37] .under))))))
theorem checked1347 : check [9343,8191,7927,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1347 = true :=
  (by decide +kernel)

def piece1348 : Cert := (.split (.jump 16381 [5,83] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [5,83] (.split (.jump 18541 [3] (.split (.jump 37083 [3,7,11,181] .under) (.jump 37083 [3,5,7,181] .under))) (.jump 18541 [3] (.split .under (.jump 37083 [3,5,7] .under))))))
theorem checked1348 : check [9887,8191,7927,991,127,103,73,47,37,31,19,13,7,5] 13723 piece1348 = true :=
  (by decide +kernel)

def piece1349 : Cert := (.split (.jump 18047 [3] (.split .cap (.jump 18541 [] (.split (.jump 37083 [3,5,7,11,181] .under) (.jump 28031 [3,5,37] .under))))) (.jump 18047 [3] (.split .cap (.jump 18541 [] (.split (.jump 37083 [3,5,7,11] .under) (.jump 28031 [3,5,37] .under))))))
theorem checked1349 : check [13183,8191,7927,991,127,103,73,47,37,31,19,13,7,5] 16381 piece1349 = true :=
  (by decide +kernel)

def piece1350 : Cert := (.jump 16381 [5,11,83] (.split (.jump 18047 [3] (.split .cap (.jump 18541 [] (.split (.jump 37083 [3,5,7,11,17,181] .under) (.jump 26161 [3,5,17,37] .under))))) (.jump 18047 [3] (.split .cap (.jump 18541 [] (.split .under (.jump 26161 [3,5,17,37] .under)))))))
theorem checked1350 : check [8191,7927,991,127,103,73,47,37,31,19,13,7,5] 13724 piece1350 = true :=
  (by decide +kernel)

def piece1351 : Cert := (.split (.jump 13723 [] (.split (.jump 16381 [5,83] (.split (.jump 32763 [3,5,37,181] .under) (.jump 32763 [3,5,37] .under))) (.jump 16381 [5,83] piece1349))) (.jump 13723 [] (.split (.jump 16381 [5,83] (.split (.jump 26161 [3,5,37] .under) (.jump 26161 [3,5,37] .under))) piece1350)))
theorem checked1351 : check [8191,7927,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1351 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1349))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1350)))

def piece1352 : Cert := (.split (.jump 13723 [3,53] (.split .under (.jump 18541 [3,5,83] .under))) (.jump 13183 [3,11,53,73] (.split (.jump 13723 [] (.split (.jump 27447 [3,5,37,83] .under) (.jump 18047 [3,5,83] .under))) (.jump 13723 [] (.split (.jump 26161 [3,5,37,83] .under) (.jump 18047 [3,5,11,83] .under))))))
theorem checked1352 : check [7927,991,127,103,73,47,37,31,19,13,7,5] 9887 piece1352 = true :=
  (by decide +kernel)

def piece1353 : Cert := (.split (.jump 9343 [7] (.split (.jump 9887 [3] (.split (.jump 16381 [3,5,53,83] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 13183 [3,11,53,73] piece1347))) (.jump 9887 [3] (.split (.jump 13723 [3,53] piece1348) (.jump 13183 [3,11,53,73] piece1351))))) (.jump 9343 [7] (.split (.jump 9887 [3] (.split (.jump 19775 [3,5,53,83] .under) (.jump 13183 [3,11,53,73] (.split (.jump 18047 [3,5,83] (.split .cap (.jump 36095 [3,5,7,37,59] .under))) (.jump 18047 [3,5,83] .under))))) (.jump 9887 [3] piece1352))))
theorem checked1353 : check [7927,991,127,103,73,47,37,31,19,13,7,5] 8191 piece1353 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1347))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1348) (checkJump (by decide +kernel) checked1351))))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1352))))

def piece1354 : Cert := (.split (.jump 16381 [3,5] (.split (.jump 18047 [3] (.split .cap (.jump 36095 [3,5,7,17,19,37,59,181] .under))) (.jump 18047 [3] (.split .cap (.jump 36095 [3,5,7,17,19,37,59] .under))))) (.jump 16381 [3,5] (.split (.jump 18047 [3] (.split .cap (.jump 26161 [3,5,17,37] .under))) (.jump 18047 [3] (.split .cap (.jump 26161 [3,5,17,37] .under))))))
theorem checked1354 : check [9343,8191,991,127,103,73,47,37,31,19,13,7,5] 13183 piece1354 = true :=
  (by decide +kernel)

def piece1355 : Cert := (.split (.jump 16381 [3,5] (.split (.jump 32763 [3,5,17,19,37,181] .under) (.jump 32763 [3,5,17,19,37] .under))) (.jump 16381 [3,5] (.split (.jump 18047 [3] (.split .cap (.jump 18541 [] (.split .under (.jump 28031 [3,5,17,37] .under))))) (.jump 18047 [3] (.split .cap (.jump 18541 [] .under))))))
theorem checked1355 : check [13183,8191,991,127,103,73,47,37,31,19,13,7,5] 13723 piece1355 = true :=
  (by decide +kernel)

def piece1356 : Cert := (.split (.jump 13723 [3,53] (.split (.jump 16381 [3,5] .under) (.jump 16381 [3,5] (.split (.jump 18541 [3] .under) (.jump 18541 [3] .under))))) (.jump 13183 [3,11,53,73] (.split (.jump 13723 [] piece1355) (.jump 13723 [] (.split (.jump 16381 [3,5] .under) (.jump 16381 [3,5,11] (.split (.jump 18047 [3] (.split .cap (.jump 18541 [] .under))) (.jump 18047 [3] .under))))))))
theorem checked1356 : check [8191,991,127,103,73,47,37,31,19,13,7,5] 9887 piece1356 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1355) (by decide +kernel))))

def piece1357 : Cert := (.split (.jump 9887 [3] (.split (.jump 19775 [3,5,53] .under) (.jump 13183 [3,11,53,73] (.split (.jump 18047 [3,5] .under) (.jump 18047 [3,5] .under))))) (.jump 9887 [3] (.split (.jump 13723 [3,53] .under) (.jump 13183 [3,11,53,73] (.split (.jump 13723 [] (.split .under (.jump 18047 [3,5] .under))) (.jump 13723 [] .under))))))
theorem checked1357 : check [991,127,103,73,47,37,31,19,13,7,5] 9343 piece1357 = true :=
  (by decide +kernel)

def piece1358 : Cert := (.split (.jump 8191 [3] piece1353) (.jump 8191 [3] (.split (.jump 9343 [7] (.split (.jump 9887 [3] (.split (.jump 16381 [3,5,53] (.split (.jump 32763 [3,5,19,181] .under) (.jump 32763 [3,5,19] .under))) (.jump 13183 [3,11,53,73] piece1354))) (.jump 9887 [3] piece1356))) (.jump 9343 [7] piece1357))))
theorem checked1358 : check [991,127,103,73,47,37,31,19,13,7,5] 7927 piece1358 = true :=
  (checkSplit (checkJump (by decide +kernel) checked1353) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1354))) (checkJump (by decide +kernel) checked1356))) (checkJump (by decide +kernel) checked1357))))

def piece1359 : Cert := (.split (.jump 3047 [3,5,7,23,31] (.jump 6091 [3,5] (.split (.jump 7927 [3] piece1321) (.jump 7927 [3] piece1331)))) (.jump 3047 [3,5,7,17,23,31] (.jump 4943 [3,5,11,13,17,31,37] (.split (.jump 7927 [3] (.split (.jump 8191 [3] piece1333) (.jump 8191 [3] piece1335))) (.jump 6143 [3,5] (.split (.jump 7927 [3] piece1346) (.jump 7927 [3,7] piece1358)))))))
theorem checked1359 : check [991,127,103,73,47,37,31,19,13,7,5] 1523 piece1359 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1321) (checkJump (by decide +kernel) checked1331)))) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1333) (checkJump (by decide +kernel) checked1335))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1346) (checkJump (by decide +kernel) checked1358)))))))

def piece1360 : Cert := (.split (.jump 13723 [] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))))) (.jump 13723 [] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [5,11] (.split (.jump 32763 [3,17,181] .under) (.jump 32763 [3,17] .under))))))
theorem checked1360 : check [8191,7933,6091,3967,1523,127,103,73,47,37,31,19,13,7,5] 13183 piece1360 = true :=
  (by decide +kernel)

def piece1361 : Cert := (.split (.jump 13183 [3,13,53] (.split (.jump 26367 [3,5] .under) (.jump 26367 [3,5,17] .under))) (.jump 13183 [3,13,53] (.split (.jump 13723 [] (.split (.jump 27447 [3,5] .under) (.jump 27447 [3,5] .under))) (.jump 13723 [] (.split .under (.jump 27447 [3,5,11,17] .under))))))
theorem checked1361 : check [7933,6091,3967,1523,127,103,73,47,37,31,19,13,7,5] 9343 piece1361 = true :=
  (by decide +kernel)

def piece1362 : Cert := (.split (.jump 9343 [] (.split (.jump 13183 [3,13,53] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,17,181] .under) (.jump 32763 [3,5,17] .under))))) (.jump 13183 [3,13,53] piece1360))) (.jump 9343 [] piece1361))
theorem checked1362 : check [7933,6091,3967,1523,127,103,73,47,37,31,19,13,7,5] 8191 piece1362 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1360))) (checkJump (by decide +kernel) checked1361))

def piece1363 : Cert := (.split (.jump 13723 [] (.split (.jump 16381 [3] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [3] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))))) (.jump 13723 [] (.split (.jump 16381 [3] .under) (.jump 16381 [3,11] .under))))
theorem checked1363 : check [8191,6091,3967,1523,127,103,73,47,37,31,19,13,7,5] 13183 piece1363 = true :=
  (by decide +kernel)

def piece1364 : Cert := (.split (.jump 9343 [] (.split (.jump 13183 [3,13,53] (.split (.jump 16381 [3] (.split (.jump 32763 [3,5,181] .under) (.jump 32763 [3,5] .under))) (.jump 16381 [3] (.split (.jump 32763 [3,5,17,181] .under) (.jump 32763 [3,5,17] .under))))) (.jump 13183 [3,13,53] piece1363))) (.jump 9343 [] (.split (.jump 13183 [3,13,53] (.split (.jump 26367 [3,5] .under) (.jump 26367 [3,5,17] .under))) (.jump 13183 [3,13,53] .under))))
theorem checked1364 : check [6091,3967,1523,127,103,73,47,37,31,19,13,7,5] 8191 piece1364 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1363))) (by decide +kernel))

def piece1365 : Cert := (.split (.jump 13183 [3,53] (.split (.jump 16381 [5] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [5] (.split (.jump 32763 [3,5,7,17,181] .under) (.jump 32763 [3,5,7,17] .under))))) (.jump 13183 [3,53] (.split (.jump 13723 [] (.split (.jump 16381 [5] .under) (.jump 16381 [5] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))))) (.jump 13723 [] (.split (.jump 16381 [5] .under) (.jump 16381 [5,11] .under))))))
theorem checked1365 : check [8191,7933,3967,1523,127,103,73,47,37,31,19,13,7,5] 9343 piece1365 = true :=
  (by decide +kernel)

def piece1366 : Cert := (.split (.jump 13183 [3,53] (.split (.jump 16381 [3] (.split (.jump 32763 [3,5,7,181] .under) (.jump 32763 [3,5,7] .under))) (.jump 16381 [3] .under))) (.jump 13183 [3,53] (.split (.jump 13723 [] (.split (.jump 16381 [3] .under) (.jump 16381 [3] .under))) (.jump 13723 [] (.split .under (.jump 16381 [3,11] .under))))))
theorem checked1366 : check [8191,3967,1523,127,103,73,47,37,31,19,13,7,5] 9343 piece1366 = true :=
  (by decide +kernel)

def piece1367 : Cert := (.split (.jump 8191 [] (.split (.jump 9343 [] piece1365) (.jump 9343 [] (.split (.jump 13183 [3,53] (.split (.jump 26367 [3,5,7] .under) (.jump 26367 [3,5,7,17] .under))) (.jump 13183 [3,53] .under))))) (.jump 8191 [] (.split (.jump 9343 [] piece1366) (.jump 9343 [] (.split (.jump 13183 [3,53] .under) (.jump 13183 [3,53] .under))))))
theorem checked1367 : check [3967,1523,127,103,73,47,37,31,19,13,7,5] 7933 piece1367 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1365) (by decide +kernel))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1366) (by decide +kernel))))

def piece1368 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [13,43] (.split (.jump 16381 [] .under) (.jump 16381 [] .under))) (.jump 13183 [13,43] .under))) (.jump 9343 [] (.split (.jump 13183 [13,43] .under) (.jump 13183 [13,43] .under))))) (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,43] .under) (.jump 13183 [3,43] .under))) (.jump 9343 [] .under))))
theorem checked1368 : check [5827,1523,127,103,73,47,37,31,19,13,7,5] 6091 piece1368 = true :=
  (by decide +kernel)

def piece1369 : Cert := (.split (.jump 8191 [3,5] (.split (.jump 9343 [3] (.split (.jump 13183 [3,13,53] (.split (.jump 16381 [59] .under) (.jump 16381 [59] .under))) (.jump 13183 [3,13,53] .under))) (.jump 9343 [3] (.split (.jump 13183 [3,13,53] .under) (.jump 13183 [3,13,53] .under))))) (.jump 8191 [3,5] (.split (.jump 9343 [3] (.split (.jump 13183 [3,53] .under) (.jump 13183 [3,53] .under))) (.jump 9343 [3] .under))))
theorem checked1369 : check [1523,127,103,73,47,37,31,19,13,7,5] 6091 piece1369 = true :=
  (by decide +kernel)

def piece1370 : Cert := (.jump 3047 [3,5,23,31] (.jump 3967 [5] (.split (.jump 6091 [3] (.split (.jump 7933 [3] (.split (.jump 8191 [] piece1362) (.jump 8191 [] piece1364))) (.jump 7933 [3] piece1367))) (.jump 5827 [3,5] (.split (.jump 6091 [] piece1368) (.jump 6091 [3] piece1369))))))
theorem checked1370 : check [1523,127,103,73,47,37,31,19,13,7,5] 1524 piece1370 = true :=
  (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1362) (checkJump (by decide +kernel) checked1364))) (checkJump (by decide +kernel) checked1367))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1368) (checkJump (by decide +kernel) checked1369))))))

def piece1371 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,53] .under) (.jump 13183 [3,53] .under))) (.jump 9343 [] (.split (.jump 13183 [3,53] .under) (.jump 13183 [3,53] .under))))) (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,53] .under) (.jump 13183 [3,53] .under))) (.jump 9343 [] .under))))
theorem checked1371 : check [6143,3967,127,103,73,47,37,31,19,13,7,5] 7933 piece1371 = true :=
  (by decide +kernel)

def piece1372 : Cert := (.split (.jump 8191 [3] (.split (.jump 9343 [7] (.split (.jump 9887 [3] (.split (.jump 16381 [3,5,53] .under) (.jump 13183 [3,11,53,73] .under))) (.jump 9887 [3] (.split (.jump 13723 [3,53] .under) (.jump 13183 [3,11,53,73] .under))))) (.jump 9343 [7] .under))) (.jump 8191 [3] (.split (.jump 9343 [7] (.split (.jump 9887 [3] (.split (.jump 16381 [3,5,53] .under) (.jump 13183 [3,11,53,73] .under))) (.jump 9887 [3] (.split .under (.jump 13183 [3,11,53,73] .under))))) (.jump 9343 [7] .under))))
theorem checked1372 : check [3967,127,103,73,47,37,31,19,13,7,5] 7933 piece1372 = true :=
  (by decide +kernel)

def piece1373 : Cert := (.split (.jump 7933 [3] (.split (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 16381 [3,5,53] .under) (.jump 13723 [3,53] .under))) (.jump 9343 [] .under))) (.jump 8191 [3] .under))) (.jump 6143 [3,5] (.split (.jump 7933 [3] piece1371) (.jump 7933 [3,7] piece1372))))
theorem checked1373 : check [3967,127,103,73,47,37,31,19,13,7,5] 4943 piece1373 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1371) (checkJump (by decide +kernel) checked1372))))

def piece1374 : Cert := (.split (.jump 5827 [] (.split (.jump 8191 [3] .under) (.jump 7873 [3] .under))) (.jump 5827 [] (.split (.jump 6143 [5] (.split (.jump 8191 [3] .under) (.jump 8191 [3,7] .under))) (.jump 6143 [3,5,11] (.split (.jump 7873 [3,5] (.split .under (.jump 8191 [3] .under))) (.jump 7873 [3,5,7] .under))))))
theorem checked1374 : check [127,103,73,47,37,31,19,13,7,5] 4943 piece1374 = true :=
  (by decide +kernel)

def piece1375 : Cert := (.split (.jump 2975 [3,5,23] (.jump 5949 [3,5,17,19,31] (.jump 8191 [3] (.split (.jump 9343 [] (.split (.jump 13183 [3,53] .under) (.jump 13183 [3,53] .under))) (.jump 9343 [] .under))))) (.jump 1523 [3] (.split piece1370 (.jump 3047 [3,5,7,17,23,31] (.jump 3967 [5,11,31,37] (.split (.jump 4943 [3,13,17] piece1373) (.jump 4943 [3,5,13,17] piece1374)))))))
theorem checked1375 : check [127,103,73,47,37,31,19,13,7,5] 1487 piece1375 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit checked1370 (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1373) (checkJump (by decide +kernel) checked1374)))))))

def piece1376 : Cert := (.split (.jump 823 [] (.split .over (.jump 991 [] (.split .over (.jump 1983 [3] piece891))))) (.jump 823 [13] (.split (.jump 991 [5] (.split .over (.jump 1487 [3,5,7] piece1285))) (.jump 991 [5] (.split (.jump 1523 [3,5,7] piece1359) (.jump 1487 [3,5,7] piece1375))))))
theorem checked1376 : check [127,103,73,47,37,31,19,13,7,5] 761 piece1376 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked891))))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1285))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1359) (checkJump (by decide +kernel) checked1375))))))

def piece1377 : Cert := (.split .over (.jump 563 [3,7,19] (.split .cap (.jump 617 [11] (.split piece861 (.jump 743 [] (.split (.jump 751 [] (.split .cap (.jump 823 [] piece876))) (.jump 751 [] (.split .cap (.jump 761 [] piece1376))))))))))
theorem checked1377 : check [127,103,73,47,37,31,19,13,7,5] 383 piece1377 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit checked861 (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked876))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1376))))))))))

def piece1378 : Cert := (.jump 823 [7] (.split (.jump 991 [] (.split (.jump 1983 [3,5,7] (.jump 3965 [3,5,23,31] (.jump 7927 [3,29] .under))) (.jump 1983 [3,5] (.jump 3965 [3,5,23,31] .under)))) (.jump 991 [] (.split (.jump 1983 [3,7] (.jump 3965 [3,5,23,31] .under)) (.jump 1983 [3] (.jump 3965 [3,5,23,31] .under))))))
theorem checked1378 : check [191,103,73,47,37,31,19,13,7,5] 752 piece1378 = true :=
  (by decide +kernel)

def piece1379 : Cert := (.split (.jump 991 [] (.split (.jump 1531 [3] (.split (.jump 3061 [5,7,23,31] (.split .cap (.jump 6123 [3] .under))) (.jump 3063 [5,7,23,31] .under))) (.jump 1531 [3] (.split (.jump 3061 [3,5,23,31] .under) (.jump 3063 [3,5,23,31] .under))))) (.jump 991 [] (.split (.jump 1531 [3] (.split (.jump 3061 [3,5,7,23,31] .under) (.jump 3063 [3,5,7,23,31] .under))) (.jump 1531 [3] (.split (.jump 3061 [3,5,23,31] .under) (.jump 3063 [3,5,23,31] .under))))))
theorem checked1379 : check [383,103,73,47,37,31,19,13,7,5] 823 piece1379 = true :=
  (by decide +kernel)

def piece1380 : Cert := (.split .cap (.jump 823 [13] (.split (.jump 991 [5] (.split (.jump 1983 [3,5,7,17] .under) (.jump 1487 [3,7] (.split .under (.jump 2975 [3,5,17,23] .under))))) (.jump 991 [5] (.split (.jump 1983 [3,5,7,17] .under) (.jump 1487 [3,5,7] .under))))))
theorem checked1380 : check [103,73,47,37,31,19,13,7,5] 751 piece1380 = true :=
  (by decide +kernel)

def piece1381 : Cert := (.split (.jump 751 [] (.split .cap (.jump 991 [] (.split (.jump 1983 [3,7] .under) (.jump 1983 [3] .under))))) (.jump 743 [] (.split (.jump 751 [] (.split .cap (.jump 823 [] (.split (.jump 1647 [3,5] .under) (.jump 1647 [3] .under))))) (.jump 751 [] piece1380))))
theorem checked1381 : check [103,73,47,37,31,19,13,7,5] 617 piece1381 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1380))))

def piece1382 : Cert := (.split (.jump 383 [3,5,13] (.jump 751 [3,7,11] (.split .cap piece1378))) (.jump 281 [3,5,13] (.split .cap (.jump 383 [3,7] (.split (.jump 751 [3,7,11] (.split .cap (.jump 823 [3] piece1379))) (.jump 563 [3,7,19] (.split .cap (.jump 617 [11] piece1381))))))))
theorem checked1382 : check [103,73,47,37,31,19,13,7,5] 191 piece1382 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) checked1378))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1379))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1381))))))))

def piece1383 : Cert := (.split (.jump 1531 [3,5] (.split (.jump 1663 [] (.split (.jump 3061 [3,5,7,23,31] .under) (.jump 3061 [3,5,7,23,31] .under))) (.jump 1663 [] (.split (.jump 3327 [3,5,7,23,31] .under) (.jump 3301 [3,5,7,23,31] .under))))) (.jump 1531 [3,5] (.split (.jump 1663 [3] (.split (.jump 3061 [3,5,23,31] .under) (.jump 3061 [3,5,7,23,31] .under))) (.jump 1663 [3] (.split (.jump 3327 [3,5,23,31] .under) (.jump 3301 [3,5,7,11,23,31] .under))))))
theorem checked1383 : check [383,127,73,47,37,31,19,13,7,5] 991 piece1383 = true :=
  (by decide +kernel)

def piece1384 : Cert := (.split (.jump 751 [] (.split .cap (.jump 1503 [3,5] .under))) (.jump 751 [] (.split .cap (.jump 761 [] (.split (.jump 991 [3,5] (.split (.jump 1663 [3] .under) (.jump 1663 [3] .under))) (.jump 991 [3,5,13] (.split (.jump 1523 [3,5,7,29] .under) (.jump 1487 [3,5,7,29] .under))))))))
theorem checked1384 : check [127,73,47,37,31,19,13,7,5] 743 piece1384 = true :=
  (by decide +kernel)

def piece1385 : Cert := (.split (.jump 623 [3,7,11] (.jump 751 [] (.split .cap (.jump 991 [] (.split (.jump 1983 [3,5,7,11] .under) (.jump 1983 [3,5,11] .under)))))) (.jump 383 [3,7] (.split (.jump 751 [3,5,7,11] (.split .cap (.jump 991 [3,5] piece1383))) (.jump 563 [3,5,7,19] (.split .cap (.jump 743 [7,11] piece1384))))))
theorem checked1385 : check [127,73,47,37,31,19,13,7,5] 311 piece1385 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1383))) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1384))))))

def piece1386 : Cert := (.split (.jump 383 [3,11,13] (.jump 751 [3,5,7,11] (.split .cap (.jump 991 [3,5,7] (.split (.jump 1663 [3,5] (.split (.jump 3327 [3,5,7,23,31] .under) (.jump 3301 [3,5,7,23,31] .under))) (.jump 1663 [3,5] (.split (.jump 3327 [3,5,23,31] .under) (.jump 3301 [3,5,7,11,23,31] .under)))))))) (.jump 281 [3,11,13] (.split .cap (.jump 311 [3] piece1385))))
theorem checked1386 : check [127,73,47,37,31,19,13,7,5] 191 piece1386 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1385))))

def piece1387 : Cert := (.split .cap (.jump 311 [3] (.split (.jump 623 [3,7,11] (.jump 751 [] .under)) (.jump 383 [3,7] (.split (.jump 751 [3,5,7,11] (.split .cap (.jump 991 [3,5] .under))) (.jump 563 [3,5,7,19] (.split .cap (.jump 743 [7,11] .under))))))))
theorem checked1387 : check [73,47,37,31,19,13,7,5] 281 piece1387 = true :=
  (by decide +kernel)

def piece1388 : Cert := (.split (.jump 127 [3] (.split (.jump 191 [5,11] (.split .over (.jump 281 [3,5,11,13] (.split .cap (.jump 383 [3,7] piece1377))))) (.jump 191 [5,11] piece1382))) (.jump 127 [3] (.split (.jump 191 [5,11] piece1386) (.jump 191 [5,11] (.split (.jump 383 [3,13] (.jump 751 [3,5,7,11] (.split .cap (.jump 991 [3,5,7] .under)))) (.jump 281 [3,13] piece1387))))))
theorem checked1388 : check [73,47,37,31,19,13,7,5] 103 piece1388 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1377))))) (checkJump (by decide +kernel) checked1382))) (checkJump (by decide +kernel) (checkSplit (checkJump (by decide +kernel) checked1386) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1387))))))

def piece1389 : Cert := (.split (.jump 887 [] (.split (.jump 991 [] (.split (.jump 1983 [3,5,7] .under) (.jump 1983 [3,5] .under))) (.jump 991 [] (.split (.jump 1523 [3,5,7] .under) (.jump 1487 [3,5,7] .under))))) (.jump 887 [] (.split (.jump 991 [] .under) (.jump 991 [] (.split (.jump 1523 [3,5,7] .under) (.jump 1487 [3,5,7] .under))))))
theorem checked1389 : check [127,103,47,37,31,19,13,7,5] 823 piece1389 = true :=
  (by decide +kernel)

def piece1390 : Cert := (.split (.jump 751 [] (.split .cap (.jump 823 [] (.split (.jump 1647 [3,5,7] .under) (.jump 1647 [3,5,7] .under))))) (.jump 751 [] (.split .cap (.jump 761 [] (.split (.jump 823 [] (.split (.jump 991 [] (.split (.jump 1983 [3,5,7] .under) (.jump 1983 [3,5,7] .under))) (.jump 991 [] .under))) (.jump 823 [13] piece1389))))))
theorem checked1390 : check [127,103,47,37,31,19,13,7,5] 743 piece1390 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1389))))))

def piece1391 : Cert := (.split (.jump 751 [3,7] (.split .cap (.jump 823 [] (.split (.jump 991 [3] (.split (.jump 1983 [3,5,7] .under) (.jump 1983 [3,5,7] .under))) (.jump 991 [3] (.split (.jump 1983 [3,5,7] .under) (.jump 1983 [3,5,7] .under))))))) (.jump 563 [3,7] (.split .cap (.jump 617 [3] (.split (.jump 751 [] (.split .cap (.jump 991 [] .under))) (.jump 743 [] piece1390))))))
theorem checked1391 : check [127,103,47,37,31,19,13,7,5] 443 piece1391 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1390))))))

def piece1392 : Cert := (.split (.jump 751 [3,7] (.split .cap (.jump 823 [3] (.split (.jump 991 [] (.split (.jump 1531 [3,5,7] .under) (.jump 1531 [3,5,7] .under))) (.jump 991 [] (.split (.jump 1531 [3,5,7] .under) (.jump 1531 [3,5,7] .under))))))) (.jump 443 [3] piece1391))
theorem checked1392 : check [127,103,47,37,31,19,13,7,5] 383 piece1392 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1391))

def piece1393 : Cert := (.split (.jump 383 [3,5,11,13] (.jump 751 [3,7] (.split .cap (.jump 823 [7] (.split (.jump 991 [] (.split (.jump 1983 [3,5,7] .under) (.jump 1983 [3,5,7] .under))) (.jump 991 [] (.split (.jump 1983 [3,5,7] .under) (.jump 1983 [3,5,7] .under)))))))) (.jump 281 [3,5,11,13] (.split .cap (.jump 383 [3,5,7] piece1392))))
theorem checked1393 : check [127,103,47,37,31,19,13,7,5] 191 piece1393 = true :=
  (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1392))))

def piece1394 : Cert := (.split (.jump 383 [3,5,13] (.jump 751 [3,7] (.split .cap (.jump 823 [7] .under)))) (.jump 281 [3,5,13] (.split .cap (.jump 383 [3,5,7] (.split (.jump 751 [3,7] .under) (.jump 443 [3] (.split (.jump 751 [3,7] .under) (.jump 563 [3,7] (.split .cap (.jump 617 [3] .under))))))))))
theorem checked1394 : check [103,47,37,31,19,13,7,5] 191 piece1394 = true :=
  (by decide +kernel)

def piece1395 : Cert := (.split .cap (.jump 311 [5] (.split (.jump 623 [3,7] (.jump 751 [] .under)) (.jump 383 [3,7] (.split (.jump 751 [3,5,7] .under) (.jump 443 [5] (.split (.jump 751 [3,7] .under) (.jump 563 [3,7] (.split .cap (.jump 743 [3,7] .under))))))))))
theorem checked1395 : check [127,47,37,31,19,13,7,5] 281 piece1395 = true :=
  (by decide +kernel)

def piece1396 : Cert := (.split (.jump 191 [3,5,11] (.split (.jump 383 [3,5,11,13] (.jump 751 [3,5,7] (.split .cap (.jump 991 [3,5,7,31] .under)))) (.jump 281 [3,11,13] piece1395))) (.jump 191 [3,5,11] (.split (.jump 383 [3,5,13] (.jump 751 [3,5,7] .under)) (.jump 281 [3,13] (.split .cap (.jump 311 [5] (.split (.jump 623 [3,7] .under) (.jump 383 [3,7] (.split (.jump 751 [3,5,7] .under) (.jump 443 [5] .under))))))))))
theorem checked1396 : check [47,37,31,19,13,7,5] 127 piece1396 = true :=
  (checkSplit (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) checked1395))) (by decide +kernel))

def piece1397 : Cert := (.split (.jump 10108927 [3,5,47] (.split .cap (.jump 15990781 [3,5] (.split (.jump 31981563 [3,5,467,1289,1531] (.jump 56663587 [3,11,31,41,97] .under)) (.jump 31981563 [3,5,1289,1531] (.jump 56663587 [3,11,31,41,97] .under)))))) (.jump 10108927 [3,5,19,31,47] (.split .cap (.jump 14377333 [3,5,67] (.split .cap (.jump 28754667 [3,5,29,1289,1531] (.jump 31981567 [3] .under)))))))
theorem checked1397 : check [74167,8191,617,191,127,103,73,61,37,31,19,13,7,5] 7995391 piece1397 = true :=
  (by decide +kernel)

def piece1398 : Cert := (.jump 157951 [19,151] (.split .cap (.jump 262111 [3,5,31,131] (.split .over (.jump 499711 [3] (.split .over (.jump 524287 [3] (.split .over (.jump 1048447 [3,5,11,17,43,181] (.split .over (.jump 2096895 [3,991] (.jump 4193789 [3,5,7,23,53] (.jump 7995391 [3,7] piece1397)))))))))))))
theorem checked1398 : check [74167,8191,617,191,127,103,73,61,37,31,19,13,7,5] 131072 piece1398 = true :=
  (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkSplit (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) (checkJump (by decide +kernel) checked1397)))))))))))))

def piece1399 : Cert := (.split (.jump 60337663 [3,11,97] (.split .cap (.jump 63963007 [] (.split (.jump 99356671 [3,5,17,61] (.split .cap (.jump 127926013 [3,67] .under))) (.jump 99356671 [3,5,17,61] .under))))) (.jump 46121983 [3,97] (.split .cap (.jump 57110527 [3,11] (.split .cap (.jump 60337663 [3] (.split .cap (.jump 63963007 [] (.split (.jump 99356671 [3,5,11,17,41,61] .under) (.jump 99356671 [3,5,11,17,41,61] .under))))))))))
theorem checked1399 : check [33554167,4194271,499711,262111,131071,8191,617,191,127,103,73,61,37,31,19,13,7,5] 38273023 piece1399 = true :=
  (by decide +kernel)

end Five
