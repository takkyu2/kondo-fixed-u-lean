module

public import Kondo.DrumPairTest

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

def smallFee (a b p : ℝ) :=
  a*12.1*(b*512^2*p)*(1/(1-a*12.1)^2-1)

theorem measured_tail (ho : Function.Injective o) (hr : Rates o A B p)
    (hc : LocalCost o A 12.1) (ht : LocalCost o (A+B) 12.1)
    (ha : 0 ≤ a) (hl : a*12.1 < 1)
    (h : Measured ω o j b) (hb : 0 ≤ b) (i : V) :
    |ω ((Slab.remainder (A+B) o a i - Slab.remainder A o a i) * atSite j locZ)| ≤
      smallFee a b p := by
  let D := ω.comp (LinearMap.mulRight ℝ (atSite j locZ))
  have hf := ((Slab.remainder_sum ht ho ha hl i).sub
    (Slab.remainder_sum hc ho ha hl i)).map D D.continuous_of_finiteDimensional
  refine Slab.test_series ?_ hf
    (Slab.marked_sum (by positivity) hl (b*512^2*p))
  intro n
  change |ω ((a^(n+2) • Slab.term (A+B) o i (n+2) -
    a^(n+2) • Slab.term A o i (n+2)) * atSite j locZ)| ≤ _
  rw [← smul_sub,smul_mul_assoc,map_smul,smul_eq_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ a^(n+2))]
  have hp := hr.nn
  have hz := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7) (by norm_num : (7:ℝ) ≤ 12.1) (n+2))
    (by positivity : 0 ≤ b*512^2*((↑(n+2:ℕ):ℝ)*p))
  exact (mul_le_mul_of_nonneg_left ((term_delta hr h hb i (n+2)).trans hz)
    (by positivity : 0 ≤ a^(n+2))).trans_eq (by rw [mul_pow];ring)

end Chrono

end Reduction

end Kondo
