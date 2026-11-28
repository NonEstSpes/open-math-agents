import FrontierNumbers
namespace RankTwo
open Search243
def cost (n : ℕ) : ℕ := if n%81=0 then 4 else Search243.cost n
def budget (X : List ℕ) : ℕ := 4 - (X.map fun p => cost (p+1)).sum
def two (X : List ℕ) := ((avail X).filter fun p => p%3==2).length
def one (X : List ℕ) := ((avail X).filter fun p => p%3==1 && p%8==3).length
def score (X : List ℕ) := budget X + two X + one X
def heads (X : List ℕ) := if score X=3 then two X else 0
def used (X : List ℕ) := if score X=3 then two X + one X else 0
def exp (X : List ℕ) := (avail X).length - used X + budget X
def goodUpper (X : List ℕ) (N : ℕ) : Prop :=
  128*(2^64+1)*num X*(N+1)^(exp X+1+heads X) <
  243*2^64*X.prod*(N-1)^(exp X)*(N-3)*N^(heads X)
instance (X : List ℕ) (N : ℕ) : Decidable (goodUpper X N) := by unfold goodUpper; infer_instance

def screen (N M : ℕ) (fs : List ℕ) (p : ℕ) : Bool :=
  decide (p<N ∨ M≤p ∨ p=23 ∨ p=137 ∨ p=547) ||
  fs.any fun d => decide (1<d ∧ d<p ∧ p%d=0)

def check (X : List ℕ) (N : ℕ) : Cert → Bool
  | .cap => decide (score X < 3)
  | .over => decide (243*X.prod ≤ 128*num X)
  | .under => decide (goodUpper X N)
  | .jump M fs t => decide (N≤M ∧ M≤2*N-1) &&
      (raw N (budget X) (avail X)).all (screen N M fs) && check X M t
  | .split a b => check (N::X) (N+1) a && check X (N+1) b

end RankTwo
