import FrontierNumbers
namespace Five
open Search243
def goodUpper (X : List ℕ) (N : ℕ) : Prop :=
  512*(2^64+1)*num X*(N+1)^((avail X).length+budget X+1) <
  891*2^64*X.prod*(N-1)^((avail X).length+budget X)*(N-3)

instance (X : List ℕ) (N : ℕ) : Decidable (goodUpper X N) := by unfold goodUpper; infer_instance

def score (X : List ℕ) : ℕ := budget X + ((avail X).filter fun q => q%3==2 || (q%3==1 && q%8==3)).length

def screen (N M : ℕ) (fs : List ℕ) (p : ℕ) : Bool :=
  decide (p<N ∨ M≤p ∨ p=11 ∨ p=23 ∨ p=137 ∨ p=547) ||
  fs.any fun d => decide (1<d ∧ d<p ∧ p%d=0)

def check (X : List ℕ) (N : ℕ) : Cert → Bool
  | .cap => decide (score X < 2)
  | .over => decide (891*X.prod ≤ 512*num X)
  | .under => decide (goodUpper X N)
  | .jump M fs t => decide (N≤M ∧ M≤2*N-1) &&
      (raw N (budget X) (avail X)).all (screen N M fs) && check X M t
  | .split a b => check (N::X) (N+1) a && check X (N+1) b

end Five
