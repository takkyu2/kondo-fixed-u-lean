module

public import Kondo.DrumAct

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

theorem Trial.leg (h : Trial o (1+n) F b) (hb : 0 ≤ b) (ha : Derives o A 7)
    (i : V) (t : Bool) :
    |F (Slab.leg A o i t n)| ≤ b*512*Slab.weight 7 n := by
  rw [Slab.leg,map_smul,smul_eq_mul,abs_mul,← Slab.leg_norm]
  exact (mul_le_mul_of_nonneg_left ((h.nest hb ha).single i t)
    (abs_nonneg (normFactor n))).trans_eq (by ring)

theorem Trial.difference (h : Trial o (1+n) F b) (hb : 0 ≤ b) (hr : Rates o A B p)
    (i : V) (t : Bool) :
    |F (Slab.leg (A+B) o i t n - Slab.leg A o i t n)| ≤ b*512*Slab.weight 7 n*(n*p) := by
  rw [Slab.leg,Slab.leg,← smul_sub,map_smul,smul_eq_mul,abs_mul,← Slab.leg_norm,map_sub]
  exact (mul_le_mul_of_nonneg_left ((hr.diff h hb).single i t)
    (abs_nonneg (normFactor n))).trans_eq (by ring)

theorem weight_pos (n : ℕ) : 0 < Slab.weight 7 n := by
  unfold Slab.weight;positivity

end Chrono

end Reduction

end Kondo
