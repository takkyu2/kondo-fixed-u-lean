module

public import Kondo.GlowSignal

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

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

variable {V : Type} [Fintype V] {l : Pick V n} (z : Lab V)

variable {g' u' c : ℝ} {x w : Strand V n} {a₀ : Dir}

def Lab.lineSum (r s : Slot V n) :=
  z.dt n * ∑ p, z.entry n p r * z.entry n s p * z.value [(p,2)] []

theorem Lab.leg_signal (r s : Slot V n) (t : Bool) :
    z.signalPair n (true,r,t) (false,s,t) = z.g/4 * sg (axis 2) t * z.lineSum r s := by
  rw [signalPair,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  simp only [Matrix.of_apply,z.kernel_eq,Gas.Field,Gas.Point,Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  have h0 : ∀ p : Slot V n, ∀ w, Gas.kernel (z.entry n) (true,r,t) (true,p,w) = 0 :=
    fun _ _ => rfl
  simp only [h0,zero_mul,sum_const_zero,zero_add]
  simp only [Gas.kernel,pairing,diagonalSpin,ite_true,Bool.false_eq_true,ite_false,
    neg_ite,ite_mul,neg_zero,zero_mul,Finset.sum_ite_eq',mem_univ,z.spin_part_eq,lineSum]
  simp only [Finset.mul_sum,Slot,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Chrono

end Reduction

end Kondo
