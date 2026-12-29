module

public import Kondo.RetreatState

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Chrono

open Kondo.Gas

variable {m n r : ℕ} {dt s t q δ g u T b : ℝ} {E : Levels (oneBody (cubeJ m))}
  {V P Q : GridV m n} {R : GridR m n} {W : GridWeight m n}
  {y : Lab (Cube m)}

structure Setup (y : Lab (Cube m)) (E : Levels (oneBody (cubeJ m))) (q δ : ℝ) : Prop where
  modes : Aligned y E
  account : 0 < q
  cost : 0 < δ
  low : δ ≤ 1/2^29
  small : |y.g| * q ≤ δ/2
  tiny : |y.u| ≤ δ/2^102
  room : 16 ≤ q*descend 1

structure Data (y : Lab (Cube m)) (E : Levels (oneBody (cubeJ m))) (q δ : ℝ) (n : ℕ)
    : Prop extends Setup y E q δ where
  detail : Detailed E n (y.dt n) y.T
  even : Even n
  bound : ∃ r, y.ready (16/q) r n
  empty : |y.seed n [] (pf (start E n (y.dt n) y.T))| ≤ 2*y.mass * ratio q 1

def carried (y : Lab (Cube m)) (E : Levels (oneBody (cubeJ m))) (s : ℝ)
    (R : GridR m n) :=
  unfoldWeight (y.seed n) (start E n (y.dt n) y.T) R (stage E n (y.dt n) y.T s) id

def Secure (y : Lab (Cube m)) (E : Levels (oneBody (cubeJ m))) (q s : ℝ)
    (R : GridR m n) :=
  Safe q s (2*y.mass) (terminalPrice s) (carried y E s R)

theorem even_power {n : ℕ} (hn : n % 2 = 0) : (-1:ℝ)^n = 1 :=
  (Nat.even_iff.mpr hn).neg_one_pow

end Chrono

end Reduction

end Kondo
