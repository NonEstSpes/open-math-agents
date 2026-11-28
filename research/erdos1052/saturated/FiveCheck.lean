import FiveNumbers
namespace Five
open Search243
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem checkJump {X N M fs t}
    (a : (decide (N≤M ∧ M≤2*N-1) && (raw N (budget X) (avail X)).all (screen N M fs)) = true)
    (b : check X M t = true) : check X N (.jump M fs t) = true := by
  simp only [check,a,b,Bool.and_self]
theorem checkSplit {X N a b}
    (ha : check (N::X) (N+1) a = true) (hb : check X (N+1) b = true) :
    check X N (.split a b) = true := by simp only [check,ha,hb,Bool.and_self]
end Five
