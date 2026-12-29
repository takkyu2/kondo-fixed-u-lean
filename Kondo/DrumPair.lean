module

public import Kondo.DrumAdjoint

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

open Slab

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u : ℝ} {i j : V} {d t : Bool}
  {k n : ℕ} {F ω : Op V →ₗ[ℝ] ℝ} {x : Gas.Field V} {W U : List (Gas.Field V)}

theorem pair_delta (hr : Rates o A B p) (h : Measured ω o j b) (hb : 0 ≤ b)
    (i : V) (t : Bool) (hk : k ≤ n) :
    |ω (pairAt (A+B) o i t n k * atSite j locZ) -
      ω (pairAt A o i t n k * atSite j locZ)| ≤
        2*(b*512^2*(n*p))*Slab.weight 7 n := by
  change |testing ω j n (Slab.leg (A+B) o i t k) (Slab.leg (A+B) o i t (n-k)) -
    testing ω j n (Slab.leg A o i t k) (Slab.leg A o i t (n-k))| ≤ _
  rw [test_delta]
  refine (abs_add_le _ _).trans ((add_le_add
    (OddCost.pair h hb (leg_odd hr.new i t k) (difference_odd hr i t (n-k)) n)
    (OddCost.pair h hb (difference_odd hr i t k) (leg_odd hr.old i t (n-k)) n)).trans ?_)
  have hp := hr.nn
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Slab.weight_prod (by norm_num : (0:ℝ) ≤ 7) k hk) (by positivity))
  rw [Nat.cast_sub hk]
  ring

end Chrono

end Reduction

end Kondo
