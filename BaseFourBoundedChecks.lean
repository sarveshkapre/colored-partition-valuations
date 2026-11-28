module

public import BaseFourUnbounded

@[expose] public section

namespace BaseFour
open BinaryDilation
structure Node where
  phase : Bool
  row : Row
  tag : ℕ
deriving DecidableEq, Repr

def tagNext (s : ℕ) (d : Bool) := if s≥5 then s else if d then 5+s else s%4+1
def move (M m : ℕ) (s : Node) (d : Bool) : Node :=
  ⟨!s.phase,stepRow M (exponent m s.phase) d s.row, tagNext s.tag d⟩
def root : Node := ⟨false,[1],0⟩
def atTwo : Row → ℤ
  | [] => 0
  | a::as => a+2*atTwo as

def target (m s : ℕ) := if m = 4 then 4-s%2 else if m%2=0 then
  (if s=0 then 3 else if s%2=1 then 2 else 4)
  else if s%4=0 then 2 else if s%4=3 then (if m=3 then 3 else 2) else 1

def Exact (k : ℕ) (v : ℤ) := v % (2^(k+1)) = 2^k
instance (k : ℕ) (v : ℤ) : Decidable (Exact k v) := inferInstanceAs (Decidable (_ = _))

def precision (m : ℕ) := if m=1 then 8 else if m=3 then 16 else 32
def valid (m : ℕ) (s : Node) : Bool :=
  if s.tag<5 then true else
    let k := target m (s.tag-5)
    decide (Exact k (atTwo s.row) ∧ (2:ℤ)^(k+1) ∣ (precision m:ℤ))

-- Finite induction states. The kernel checks both outgoing edges of each state.
def table : ℕ → List Node
  | 1 => [⟨false,[1],0⟩,
    ⟨true,[1, 4, 2],1⟩,
    ⟨true,[0, 6, 2],5⟩,
    ⟨false,[7, 1],2⟩,
    ⟨false,[0, 5],6⟩,
    ⟨false,[0, 2, 4],5⟩,
    ⟨true,[7, 1, 4, 4],3⟩,
    ⟨true,[0, 3, 0, 4],7⟩,
    ⟨true,[0, 1, 6, 4],6⟩,
    ⟨true,[0, 5, 2, 4],6⟩,
    ⟨true,[0, 2, 4],5⟩,
    ⟨false,[1, 4, 2],4⟩,
    ⟨false,[0, 6, 2],8⟩,
    ⟨false,[0, 7, 6],7⟩,
    ⟨false,[0, 5, 6],7⟩,
    ⟨false,[0, 1, 2],6⟩,
    ⟨false,[0, 7, 2],6⟩,
    ⟨false,[0, 5, 2],6⟩,
    ⟨false,[0, 3, 2],6⟩,
    ⟨false,[0, 6, 4],5⟩,
    ⟨true,[1, 4, 6],1⟩,
    ⟨true,[0, 2, 6],9⟩,
    ⟨true,[0, 2],8⟩,
    ⟨true,[0, 6],8⟩,
    ⟨true,[0, 7, 6, 4],7⟩,
    ⟨true,[0, 7, 2, 4],7⟩,
    ⟨true,[0, 5, 2, 4],7⟩,
    ⟨true,[0, 5, 6, 4],7⟩,
    ⟨true,[0, 1, 2, 4],6⟩,
    ⟨true,[0, 7, 6, 4],6⟩,
    ⟨true,[0, 7, 2, 4],6⟩,
    ⟨true,[0, 5, 6, 4],6⟩,
    ⟨true,[0, 3, 6, 4],6⟩,
    ⟨true,[0, 3, 2, 4],6⟩,
    ⟨true,[0, 6, 4],5⟩,
    ⟨false,[0, 6, 4],9⟩,
    ⟨false,[0, 2, 4],8⟩,
    ⟨false,[0, 6, 4],8⟩,
    ⟨false,[0, 1, 6],7⟩,
    ⟨false,[0, 5, 2],7⟩,
    ⟨false,[0, 3, 2],7⟩,
    ⟨false,[0, 7, 6],6⟩,
    ⟨false,[0, 1, 6],6⟩,
    ⟨false,[0, 3, 6],6⟩,
    ⟨false,[0, 5, 6],6⟩,
    ⟨true,[0, 6, 4],9⟩,
    ⟨true,[0, 2, 4],8⟩,
    ⟨true,[0, 6, 4],8⟩,
    ⟨true,[0, 1, 2, 4],7⟩,
    ⟨true,[0, 1, 6, 4],7⟩,
    ⟨true,[0, 3, 6, 4],7⟩,
    ⟨true,[0, 3, 2, 4],7⟩,
    ⟨false,[0, 2, 4],9⟩,
    ⟨false,[0, 1, 2],7⟩,
    ⟨false,[0, 7, 2],7⟩,
    ⟨false,[0, 3, 6],7⟩,
    ⟨true,[0, 2, 4],9⟩]
  | 2 => [⟨false,[1],0⟩,
    ⟨true,[1, 16, 8, 0, 8],1⟩,
    ⟨true,[0, 28, 20, 8, 8],5⟩,
    ⟨false,[1, 28, 18],2⟩,
    ⟨false,[0, 14, 18],6⟩,
    ⟨false,[0, 4, 0, 16],5⟩,
    ⟨false,[0, 28, 0, 16],5⟩,
    ⟨true,[1, 8, 28, 0, 24],3⟩,
    ⟨true,[0, 24, 24, 24, 24],7⟩,
    ⟨true,[0, 26, 28, 24],6⟩,
    ⟨true,[0, 14, 28, 8],6⟩,
    ⟨true,[0, 4, 16, 16],5⟩,
    ⟨true,[0, 28, 16, 16],5⟩,
    ⟨false,[1, 12, 10],4⟩,
    ⟨false,[0, 6, 26],8⟩,
    ⟨false,[0, 8, 16],7⟩,
    ⟨false,[0, 24, 16],7⟩,
    ⟨false,[0, 10, 4, 8],6⟩,
    ⟨false,[0, 26, 28, 8],6⟩,
    ⟨false,[0, 14, 28, 24],6⟩,
    ⟨false,[0, 14, 4, 24],6⟩,
    ⟨false,[0, 20, 24, 16],5⟩,
    ⟨false,[0, 4, 8, 16],5⟩,
    ⟨false,[0, 12, 8, 16],5⟩,
    ⟨false,[0, 28, 24, 16],5⟩,
    ⟨true,[1, 8, 12, 0, 24],1⟩,
    ⟨true,[0, 8, 8, 24, 24],9⟩,
    ⟨true,[0, 2, 12, 24],8⟩,
    ⟨true,[0, 6, 12, 8],8⟩,
    ⟨true,[0, 8],7⟩,
    ⟨true,[0, 24],7⟩,
    ⟨true,[0, 18, 0, 24, 16],6⟩,
    ⟨true,[0, 10, 16, 24, 16],6⟩,
    ⟨true,[0, 18, 16, 24, 16],6⟩,
    ⟨true,[0, 26, 0, 24, 16],6⟩,
    ⟨true,[0, 6, 0, 8, 16],6⟩,
    ⟨true,[0, 14, 16, 8, 16],6⟩,
    ⟨true,[0, 22, 16, 8, 16],6⟩,
    ⟨true,[0, 14, 0, 8, 16],6⟩,
    ⟨true,[0, 4, 0, 16],5⟩,
    ⟨true,[0, 20, 0, 16],5⟩,
    ⟨true,[0, 28, 0, 16],5⟩,
    ⟨true,[0, 12, 0, 16],5⟩,
    ⟨false,[1, 12, 10],2⟩,
    ⟨false,[0, 6, 26],6⟩,
    ⟨false,[0, 24, 16],9⟩,
    ⟨false,[0, 8, 16],9⟩,
    ⟨false,[0, 18, 20, 8],8⟩,
    ⟨false,[0, 2, 12, 8],8⟩,
    ⟨false,[0, 6, 12, 24],8⟩,
    ⟨false,[0, 6, 20, 24],8⟩,
    ⟨false,[0, 18, 4, 8],6⟩,
    ⟨false,[0, 18, 12, 8],6⟩,
    ⟨false,[0, 10, 20, 8],6⟩,
    ⟨false,[0, 2, 12, 8],6⟩,
    ⟨false,[0, 26, 20, 8],6⟩,
    ⟨false,[0, 30, 20, 24],6⟩,
    ⟨false,[0, 6, 12, 24],6⟩,
    ⟨false,[0, 6, 4, 24],6⟩,
    ⟨false,[0, 14, 20, 24],6⟩,
    ⟨false,[0, 22, 12, 24],6⟩,
    ⟨false,[0, 4, 24, 16],5⟩,
    ⟨false,[0, 20, 8, 16],5⟩,
    ⟨false,[0, 28, 8, 16],5⟩,
    ⟨false,[0, 12, 24, 16],5⟩,
    ⟨true,[1, 8, 12, 0, 24],3⟩,
    ⟨true,[0, 8, 8, 24, 24],7⟩,
    ⟨true,[0, 2, 12, 24],6⟩,
    ⟨true,[0, 6, 12, 8],6⟩,
    ⟨true,[0, 24],9⟩,
    ⟨true,[0, 8],9⟩,
    ⟨true,[0, 26, 0, 24, 16],8⟩,
    ⟨true,[0, 18, 16, 24, 16],8⟩,
    ⟨true,[0, 26, 16, 24, 16],8⟩,
    ⟨true,[0, 2, 0, 24, 16],8⟩,
    ⟨true,[0, 30, 0, 8, 16],8⟩,
    ⟨true,[0, 6, 16, 8, 16],8⟩,
    ⟨true,[0, 14, 16, 8, 16],8⟩,
    ⟨true,[0, 6, 0, 8, 16],8⟩,
    ⟨true,[0, 26, 16, 24, 16],6⟩,
    ⟨true,[0, 2, 0, 24, 16],6⟩,
    ⟨true,[0, 6, 16, 8, 16],6⟩,
    ⟨true,[0, 30, 0, 8, 16],6⟩,
    ⟨false,[0, 18, 20, 8],6⟩,
    ⟨false,[0, 6, 20, 24],6⟩,
    ⟨false,[0, 26, 20, 8],8⟩,
    ⟨false,[0, 26, 28, 8],8⟩,
    ⟨false,[0, 18, 4, 8],8⟩,
    ⟨false,[0, 10, 28, 8],8⟩,
    ⟨false,[0, 2, 4, 8],8⟩,
    ⟨false,[0, 22, 4, 24],8⟩,
    ⟨false,[0, 30, 28, 24],8⟩,
    ⟨false,[0, 30, 20, 24],8⟩,
    ⟨false,[0, 6, 4, 24],8⟩,
    ⟨false,[0, 14, 28, 24],8⟩,
    ⟨false,[0, 10, 28, 8],6⟩,
    ⟨false,[0, 2, 4, 8],6⟩,
    ⟨false,[0, 22, 4, 24],6⟩,
    ⟨false,[0, 30, 28, 24],6⟩,
    ⟨true,[0, 2, 16, 24, 16],8⟩,
    ⟨true,[0, 10, 0, 24, 16],8⟩,
    ⟨true,[0, 30, 16, 8, 16],8⟩,
    ⟨true,[0, 22, 0, 8, 16],8⟩,
    ⟨true,[0, 2, 16, 24, 16],6⟩,
    ⟨true,[0, 10, 0, 24, 16],6⟩,
    ⟨true,[0, 30, 16, 8, 16],6⟩,
    ⟨true,[0, 22, 0, 8, 16],6⟩,
    ⟨false,[0, 18, 12, 8],8⟩,
    ⟨false,[0, 10, 20, 8],8⟩,
    ⟨false,[0, 14, 20, 24],8⟩,
    ⟨false,[0, 22, 12, 24],8⟩,
    ⟨true,[0, 10, 16, 24, 16],8⟩,
    ⟨true,[0, 18, 0, 24, 16],8⟩,
    ⟨true,[0, 22, 16, 8, 16],8⟩,
    ⟨true,[0, 14, 0, 8, 16],8⟩]
  | 3 => [⟨false,[1],0⟩,
    ⟨true,[1, 12, 2],1⟩,
    ⟨true,[0, 10, 6],5⟩,
    ⟨false,[15, 9, 4, 4],2⟩,
    ⟨false,[0, 7, 8, 4],6⟩,
    ⟨false,[0, 6, 8, 8],5⟩,
    ⟨true,[15, 1, 8, 8],3⟩,
    ⟨true,[0, 15, 0, 8],7⟩,
    ⟨true,[0, 11, 14, 8],6⟩,
    ⟨true,[0, 7, 2, 8],6⟩,
    ⟨true,[0, 14, 12],5⟩,
    ⟨true,[0, 6, 4],5⟩,
    ⟨false,[1, 0, 8, 0, 8],4⟩,
    ⟨false,[0, 12, 4, 8, 8],8⟩,
    ⟨false,[0, 7, 4, 12, 8],7⟩,
    ⟨false,[0, 1, 4, 4, 8],7⟩,
    ⟨false,[0, 15, 4, 12, 8],6⟩,
    ⟨false,[0, 5, 4, 4, 8],6⟩,
    ⟨false,[0, 3, 4, 12, 8],6⟩,
    ⟨false,[0, 9, 4, 4, 8],6⟩,
    ⟨false,[0, 2, 8, 8],5⟩,
    ⟨false,[0, 14, 8, 8],5⟩,
    ⟨false,[0, 10, 8, 8],5⟩,
    ⟨true,[0, 10, 6],9⟩,
    ⟨true,[0, 4],8⟩,
    ⟨true,[0, 12],8⟩,
    ⟨true,[0, 3, 6, 8],7⟩,
    ⟨true,[0, 7, 10, 8],7⟩,
    ⟨true,[0, 5, 10, 8],7⟩,
    ⟨true,[0, 1, 6, 8],7⟩,
    ⟨true,[0, 11, 6, 8],6⟩,
    ⟨true,[0, 15, 10, 8],6⟩,
    ⟨true,[0, 9, 2, 8],6⟩,
    ⟨true,[0, 5, 14, 8],6⟩,
    ⟨true,[0, 15, 14, 8],6⟩,
    ⟨true,[0, 3, 2, 8],6⟩,
    ⟨true,[0, 13, 10, 8],6⟩,
    ⟨true,[0, 9, 6, 8],6⟩,
    ⟨true,[0, 10, 4],5⟩,
    ⟨true,[0, 2, 12],5⟩,
    ⟨true,[0, 6, 12],5⟩,
    ⟨true,[0, 14, 4],5⟩,
    ⟨true,[0, 2, 4],5⟩,
    ⟨true,[0, 10, 12],5⟩,
    ⟨false,[0, 6, 8, 8],9⟩,
    ⟨false,[0, 4],8⟩,
    ⟨false,[0, 12],8⟩,
    ⟨false,[0, 13, 4, 4, 8],7⟩,
    ⟨false,[0, 3, 4, 12, 8],7⟩,
    ⟨false,[0, 9, 4, 4, 8],7⟩,
    ⟨false,[0, 1, 12, 4, 8],7⟩,
    ⟨false,[0, 11, 12, 12, 8],7⟩,
    ⟨false,[0, 5, 12, 4, 8],7⟩,
    ⟨false,[0, 15, 12, 12, 8],7⟩,
    ⟨false,[0, 11, 4, 12, 8],6⟩,
    ⟨false,[0, 1, 4, 4, 8],6⟩,
    ⟨false,[0, 5, 12, 4, 8],6⟩,
    ⟨false,[0, 7, 12, 12, 8],6⟩,
    ⟨false,[0, 9, 12, 4, 8],6⟩,
    ⟨false,[0, 11, 12, 12, 8],6⟩,
    ⟨false,[0, 13, 4, 4, 8],6⟩,
    ⟨false,[0, 3, 12, 12, 8],6⟩,
    ⟨false,[0, 13, 12, 4, 8],6⟩,
    ⟨true,[0, 14, 12],9⟩,
    ⟨true,[0, 6, 4],9⟩,
    ⟨true,[0, 4, 8],8⟩,
    ⟨true,[0, 12, 8],8⟩,
    ⟨true,[0, 1, 2, 8],7⟩,
    ⟨true,[0, 13, 14, 8],7⟩,
    ⟨true,[0, 15, 14, 8],7⟩,
    ⟨true,[0, 3, 2, 8],7⟩,
    ⟨true,[0, 13, 10, 8],7⟩,
    ⟨true,[0, 9, 6, 8],7⟩,
    ⟨true,[0, 7, 14, 8],7⟩,
    ⟨true,[0, 11, 2, 8],7⟩,
    ⟨true,[0, 9, 2, 8],7⟩,
    ⟨true,[0, 5, 14, 8],7⟩,
    ⟨true,[0, 11, 6, 8],7⟩,
    ⟨true,[0, 15, 10, 8],7⟩,
    ⟨true,[0, 7, 14, 8],6⟩,
    ⟨true,[0, 11, 2, 8],6⟩,
    ⟨true,[0, 5, 10, 8],6⟩,
    ⟨true,[0, 1, 6, 8],6⟩,
    ⟨true,[0, 3, 6, 8],6⟩,
    ⟨true,[0, 7, 10, 8],6⟩,
    ⟨true,[0, 1, 2, 8],6⟩,
    ⟨true,[0, 13, 14, 8],6⟩,
    ⟨false,[0, 2, 8, 8],9⟩,
    ⟨false,[0, 14, 8, 8],9⟩,
    ⟨false,[0, 10, 8, 8],9⟩,
    ⟨false,[0, 13, 12, 4, 8],7⟩,
    ⟨false,[0, 3, 12, 12, 8],7⟩,
    ⟨false,[0, 15, 4, 12, 8],7⟩,
    ⟨false,[0, 9, 12, 4, 8],7⟩,
    ⟨false,[0, 7, 12, 12, 8],7⟩,
    ⟨false,[0, 11, 4, 12, 8],7⟩,
    ⟨false,[0, 5, 4, 4, 8],7⟩,
    ⟨false,[0, 7, 4, 12, 8],6⟩,
    ⟨false,[0, 1, 12, 4, 8],6⟩,
    ⟨false,[0, 15, 12, 12, 8],6⟩,
    ⟨true,[0, 10, 4],9⟩,
    ⟨true,[0, 2, 12],9⟩,
    ⟨true,[0, 6, 12],9⟩,
    ⟨true,[0, 14, 4],9⟩,
    ⟨true,[0, 2, 4],9⟩,
    ⟨true,[0, 10, 12],9⟩]
  | 4 => [⟨false,[1],0⟩,
    ⟨true,[1],1⟩,
    ⟨true,[0, 24, 8, 16, 16],5⟩,
    ⟨false,[1, 16, 8, 0, 8],2⟩,
    ⟨false,[0, 28, 20, 8, 8],6⟩,
    ⟨false,[0, 8, 16],5⟩,
    ⟨false,[0, 24, 16],5⟩,
    ⟨true,[1, 0, 16],3⟩,
    ⟨true,[0, 8, 24, 16, 16],7⟩,
    ⟨true,[0, 20, 24],6⟩,
    ⟨true,[0, 28, 24],6⟩,
    ⟨true,[0, 8],5⟩,
    ⟨true,[0, 24],5⟩,
    ⟨false,[1, 16, 8, 0, 8],4⟩,
    ⟨false,[0, 28, 20, 8, 8],8⟩,
    ⟨false,[0, 24, 16],7⟩,
    ⟨false,[0, 8, 16],7⟩,
    ⟨false,[0, 4, 0, 16],6⟩,
    ⟨false,[0, 20, 0, 16],6⟩,
    ⟨false,[0, 12, 0, 16],6⟩,
    ⟨false,[0, 28, 0, 16],6⟩,
    ⟨false,[0, 8],5⟩,
    ⟨false,[0, 24],5⟩,
    ⟨true,[1, 0, 16],1⟩,
    ⟨true,[0, 8, 24, 16, 16],9⟩,
    ⟨true,[0, 20, 24],8⟩,
    ⟨true,[0, 28, 24],8⟩,
    ⟨true,[0, 24],7⟩,
    ⟨true,[0, 8],7⟩,
    ⟨true,[0, 4],6⟩,
    ⟨true,[0, 20],6⟩,
    ⟨true,[0, 12],6⟩,
    ⟨true,[0, 28],6⟩,
    ⟨false,[0, 24, 16],9⟩,
    ⟨false,[0, 8, 16],9⟩,
    ⟨false,[0, 4, 0, 16],8⟩,
    ⟨false,[0, 20, 0, 16],8⟩,
    ⟨false,[0, 12, 0, 16],8⟩,
    ⟨false,[0, 28, 0, 16],8⟩,
    ⟨false,[0, 24],7⟩,
    ⟨false,[0, 8],7⟩,
    ⟨false,[0, 4, 16, 16],6⟩,
    ⟨false,[0, 20, 16, 16],6⟩,
    ⟨false,[0, 12, 16, 16],6⟩,
    ⟨false,[0, 28, 16, 16],6⟩,
    ⟨true,[0, 24],9⟩,
    ⟨true,[0, 8],9⟩,
    ⟨true,[0, 4],8⟩,
    ⟨true,[0, 20],8⟩,
    ⟨true,[0, 12],8⟩,
    ⟨true,[0, 28],8⟩,
    ⟨false,[0, 24],9⟩,
    ⟨false,[0, 8],9⟩,
    ⟨false,[0, 4, 16, 16],8⟩,
    ⟨false,[0, 20, 16, 16],8⟩,
    ⟨false,[0, 12, 16, 16],8⟩,
    ⟨false,[0, 28, 16, 16],8⟩]
  | 10 => [⟨false,[1],0⟩,
    ⟨true,[1, 16, 8, 0, 8],1⟩,
    ⟨true,[0, 12, 4, 8, 8],5⟩,
    ⟨false,[1, 28, 2, 0, 16],2⟩,
    ⟨false,[0, 6, 26],6⟩,
    ⟨false,[0, 20, 0, 16],5⟩,
    ⟨false,[0, 12, 0, 16],5⟩,
    ⟨true,[1, 8, 28, 0, 24],3⟩,
    ⟨true,[0, 8, 8, 24, 24],7⟩,
    ⟨true,[0, 2, 12, 24],6⟩,
    ⟨true,[0, 6, 12, 8],6⟩,
    ⟨true,[0, 20, 16, 16],5⟩,
    ⟨true,[0, 12, 16, 16],5⟩,
    ⟨false,[1, 12, 26, 0, 16],4⟩,
    ⟨false,[0, 30, 2],8⟩,
    ⟨false,[0, 24, 16],7⟩,
    ⟨false,[0, 8, 16],7⟩,
    ⟨false,[0, 18, 4, 24],6⟩,
    ⟨false,[0, 2, 28, 24],6⟩,
    ⟨false,[0, 6, 28, 8],6⟩,
    ⟨false,[0, 6, 4, 8],6⟩,
    ⟨false,[0, 4, 24, 16],5⟩,
    ⟨false,[0, 20, 8, 16],5⟩,
    ⟨false,[0, 28, 8, 16],5⟩,
    ⟨false,[0, 12, 24, 16],5⟩,
    ⟨true,[1, 8, 12, 0, 24],1⟩,
    ⟨true,[0, 24, 24, 24, 24],9⟩,
    ⟨true,[0, 10, 28, 24],8⟩,
    ⟨true,[0, 30, 28, 8],8⟩,
    ⟨true,[0, 24],7⟩,
    ⟨true,[0, 8],7⟩,
    ⟨true,[0, 26, 0, 24, 16],6⟩,
    ⟨true,[0, 18, 16, 24, 16],6⟩,
    ⟨true,[0, 26, 16, 24, 16],6⟩,
    ⟨true,[0, 2, 0, 24, 16],6⟩,
    ⟨true,[0, 30, 0, 8, 16],6⟩,
    ⟨true,[0, 6, 16, 8, 16],6⟩,
    ⟨true,[0, 14, 16, 8, 16],6⟩,
    ⟨true,[0, 6, 0, 8, 16],6⟩,
    ⟨true,[0, 20, 0, 16],5⟩,
    ⟨true,[0, 4, 0, 16],5⟩,
    ⟨true,[0, 12, 0, 16],5⟩,
    ⟨true,[0, 28, 0, 16],5⟩,
    ⟨false,[1, 12, 26, 0, 16],2⟩,
    ⟨false,[0, 30, 2],6⟩,
    ⟨false,[0, 8, 16],9⟩,
    ⟨false,[0, 24, 16],9⟩,
    ⟨false,[0, 26, 20, 24],8⟩,
    ⟨false,[0, 10, 12, 24],8⟩,
    ⟨false,[0, 30, 12, 8],8⟩,
    ⟨false,[0, 30, 20, 8],8⟩,
    ⟨false,[0, 26, 4, 24],6⟩,
    ⟨false,[0, 26, 12, 24],6⟩,
    ⟨false,[0, 18, 20, 24],6⟩,
    ⟨false,[0, 10, 12, 24],6⟩,
    ⟨false,[0, 2, 20, 24],6⟩,
    ⟨false,[0, 22, 20, 8],6⟩,
    ⟨false,[0, 30, 12, 8],6⟩,
    ⟨false,[0, 30, 4, 8],6⟩,
    ⟨false,[0, 6, 20, 8],6⟩,
    ⟨false,[0, 14, 12, 8],6⟩,
    ⟨false,[0, 20, 24, 16],5⟩,
    ⟨false,[0, 4, 8, 16],5⟩,
    ⟨false,[0, 12, 8, 16],5⟩,
    ⟨false,[0, 28, 24, 16],5⟩,
    ⟨true,[1, 8, 12, 0, 24],3⟩,
    ⟨true,[0, 24, 24, 24, 24],7⟩,
    ⟨true,[0, 10, 28, 24],6⟩,
    ⟨true,[0, 30, 28, 8],6⟩,
    ⟨true,[0, 8],9⟩,
    ⟨true,[0, 24],9⟩,
    ⟨true,[0, 2, 0, 24, 16],8⟩,
    ⟨true,[0, 26, 16, 24, 16],8⟩,
    ⟨true,[0, 2, 16, 24, 16],8⟩,
    ⟨true,[0, 10, 0, 24, 16],8⟩,
    ⟨true,[0, 22, 0, 8, 16],8⟩,
    ⟨true,[0, 30, 16, 8, 16],8⟩,
    ⟨true,[0, 6, 16, 8, 16],8⟩,
    ⟨true,[0, 30, 0, 8, 16],8⟩,
    ⟨true,[0, 2, 16, 24, 16],6⟩,
    ⟨true,[0, 10, 0, 24, 16],6⟩,
    ⟨true,[0, 30, 16, 8, 16],6⟩,
    ⟨true,[0, 22, 0, 8, 16],6⟩,
    ⟨false,[0, 26, 20, 24],6⟩,
    ⟨false,[0, 30, 20, 8],6⟩,
    ⟨false,[0, 2, 20, 24],8⟩,
    ⟨false,[0, 2, 28, 24],8⟩,
    ⟨false,[0, 26, 4, 24],8⟩,
    ⟨false,[0, 18, 28, 24],8⟩,
    ⟨false,[0, 10, 4, 24],8⟩,
    ⟨false,[0, 14, 4, 8],8⟩,
    ⟨false,[0, 22, 28, 8],8⟩,
    ⟨false,[0, 22, 20, 8],8⟩,
    ⟨false,[0, 30, 4, 8],8⟩,
    ⟨false,[0, 6, 28, 8],8⟩,
    ⟨false,[0, 18, 28, 24],6⟩,
    ⟨false,[0, 10, 4, 24],6⟩,
    ⟨false,[0, 14, 4, 8],6⟩,
    ⟨false,[0, 22, 28, 8],6⟩,
    ⟨true,[0, 10, 16, 24, 16],8⟩,
    ⟨true,[0, 18, 0, 24, 16],8⟩,
    ⟨true,[0, 22, 16, 8, 16],8⟩,
    ⟨true,[0, 14, 0, 8, 16],8⟩,
    ⟨true,[0, 10, 16, 24, 16],6⟩,
    ⟨true,[0, 18, 0, 24, 16],6⟩,
    ⟨true,[0, 22, 16, 8, 16],6⟩,
    ⟨true,[0, 14, 0, 8, 16],6⟩,
    ⟨false,[0, 26, 12, 24],8⟩,
    ⟨false,[0, 18, 20, 24],8⟩,
    ⟨false,[0, 6, 20, 8],8⟩,
    ⟨false,[0, 14, 12, 8],8⟩,
    ⟨true,[0, 18, 16, 24, 16],8⟩,
    ⟨true,[0, 26, 0, 24, 16],8⟩,
    ⟨true,[0, 14, 16, 8, 16],8⟩,
    ⟨true,[0, 6, 0, 8, 16],8⟩]
  | _ => []
def cert (m : ℕ) := let l := table m
  l.contains root && l.all (fun s => valid m s &&
    l.contains (move (precision m) m s false) && l.contains (move (precision m) m s true))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cert1 : cert 1 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cert2 : cert 2 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cert3 : cert 3 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cert4 : cert 4 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cert10 : cert 10 = true := by decide +kernel


theorem row_at_zero (v : Row) : PowerSeries.constantCoeff (val (poly v)) = atTwo v := by
  have hy : PowerSeries.constantCoeff Y = 1 := by rw [← PowerSeries.coeff_zero_eq_constantCoeff,coeff_Y]
  induction v with
  | nil => simp [poly,atTwo]
  | cons a v ih => simp [poly,atTwo,valX,map_ofNat,hy,ih]

theorem output_mod {M : ℕ} {p : P} {v : Row} (h : Cong M p (poly v)) (m : ℕ) (b : Bool) :
    Cong M (output m b p 0) (atTwo v) := by
  obtain ⟨r,rfl⟩ := h
  refine ⟨PowerSeries.constantCoeff (val r),?_⟩
  simp [output,PowerSeries.coeff_zero_eq_constantCoeff,coeff_tail_zero,row_at_zero]

theorem exact_cong {M k : ℕ} {x y : ℤ} (h : Cong M x y) (hd : (2:ℤ)^(k+1) ∣ M)
    (hy : Exact k y) : Exact k x := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,hs⟩ := hd
  unfold Exact at *
  rw [hs,mul_assoc,Int.add_mul_emod_self_left,hy]

def trailingTag (h : ℕ) := if h=0 then 0 else (h-1)%4+1
theorem tag_succ (h : ℕ) : trailingTag (h+1) = (trailingTag h)%4+1 := by
  unfold trailingTag; split_ifs <;> omega

theorem fixed_formula {m : ℕ} (hc : cert m = true) (h q : ℕ) :
    Exact (target m (trailingTag h)) (S m (2^h*(2*q+1))) := by
  have hc' : root ∈ table m ∧ ∀ s ∈ table m, valid m s = true ∧
      move (precision m) m s false ∈ table m ∧ move (precision m) m s true ∈ table m := by
    simpa [cert,Bool.and_eq_true, List.all_eq_true,and_assoc] using hc
  have stepmem {s} (hs : s ∈ table m) (d : Bool) : move (precision m) m s d ∈ table m := by
    cases d; exact (hc'.2 s hs).2.1; exact (hc'.2 s hs).2.2
  have stepok {s : Node} {p : P} (hp : Cong (precision m) p (poly s.row)) (d : Bool) :
      Cong (precision m) (next (exponent m s.phase) d p) (poly (move (precision m) m s d).row) :=
    cong_trans (next_cong hp _) (step_sound _ _ _ _)
  have frozen (n : ℕ) (s : Node) (hs : s ∈ table m) (ht : 5 ≤ s.tag) (p : P)
      (hp : Cong (precision m) p (poly s.row)) :
      Exact (target m (s.tag-5)) (output m s.phase p n) := by
    induction n using Nat.strong_induction_on generalizing s p with
    | ind n ih =>
      by_cases hn : n=0
      · subst n
        have hv := (hc'.2 s hs).1
        simp [valid,show ¬s.tag<5 by omega] at hv
        exact exact_cong (output_mod hp _ _) hv.2 hv.1
      · let d := decide (n%2=1)
        have hn' : n = 2*(n/2)+d.toNat := by by_cases hh : n%2=1 <;> simp [d,hh] <;> omega
        have hh := ih (n/2) (by omega) _ (stepmem hs d) (by simpa [move,tagNext,ht]) _ (stepok hp d)
        rw [show output m s.phase p n = output m (!s.phase) (next (exponent m s.phase) d p) (n/2) by
          conv_lhs => rw [hn']; apply digit_output]
        simpa [move,tagNext,ht] using hh
  have low (j : ℕ) : ∃ (s : Node) (p : P), s ∈ table m ∧ s.tag = trailingTag j ∧
      Cong (precision m) p (poly s.row) ∧ ∀ n, S m (2^j*n) = output m s.phase p n := by
    induction j with
    | zero =>
      refine ⟨root,1,hc'.1,rfl,⟨0,by simp [root,poly]⟩,?_⟩
      intro n; simp [root,output,tail,S]
    | succ j ih =>
      obtain ⟨s,p,hs,ht,hp,he⟩ := ih
      refine ⟨_,_,stepmem hs false,?_,stepok hp false,?_⟩
      · have hh : trailingTag j < 5 := by unfold trailingTag;split <;> omega
        simp [move,tagNext,ht,tag_succ,show ¬trailingTag j ≥ 5 by omega]
      · intro n
        rw [pow_succ,mul_assoc,he]
        exact digit_output _ _ false _ _
  obtain ⟨s,p,hs,ht,hp,he⟩ := low h
  have hh : trailingTag h < 5 := by unfold trailingTag;split <;> omega
  have hf : (move (precision m) m s true).tag = 5+trailingTag h := by
    simp [move,tagNext,ht,show ¬trailingTag h ≥ 5 by omega]
  have hz := frozen q _ (stepmem hs true) (by rw [hf];omega) _ (stepok hp true)
  rw [he,show output m s.phase p (2*q+1) = _ from digit_output _ _ true _ _]
  change Exact _ (output m (!s.phase) _ _) at hz
  simpa only [hf,Nat.add_sub_cancel_left] using hz

end BaseFour
