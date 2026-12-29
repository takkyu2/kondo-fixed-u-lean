module

public import Kondo.CapeScale

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Readout Kondo.OrderingField

variable {V : Type} [Fintype V] {A : Op V} {ω : Op V →ₗ[ℝ] ℝ} {f w : V → ℝ}
  {x y h a b t r g u T : ℝ} {m : ℕ}

def tilt (t : ℝ) (f : V → ℝ) (i : V) := amplitude (t*f i)/t

omit [Fintype V] in
theorem tilt_bound (ht : 0 < t) (hf : ∀ i, |f i| ≤ 1) (i : V) :
    |tilt t f i| ≤ 1 := by
  rw [tilt,abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]
  refine (amplitude_abs _).trans ?_
  rw [abs_mul,abs_of_pos ht]
  exact mul_le_of_le_one_right ht.le (hf i)

omit [Fintype V] in
theorem single_spin (i : V) (z : Kondo.Config V) :
    spinVal i z = 1/2 ∨ spinVal i z = -(1/2) := by
  unfold spinVal Fold.zval
  cases Fold.spin (z i) <;> norm_num [Fold.num]

theorem factor (ht : 0 < t) (f : V → ℝ) (i : V) :
    diagonal (fun z => Real.exp (t*(f i*spinVal i z))) =
      center (t*f i) • (1 + (t*tilt t f i) • atSite i locZ) := by
  have he : (1:Op V) = diagonal (fun _ => (1:ℝ)) := diagonal_one.symm
  rw [diag_z,he,← diagonal_smul,diagonal_add,← diagonal_smul]
  congr 1
  funext z
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,tilt,mul_div_cancel₀ _ ht.ne',← mul_assoc]
  exact combination _ (single_spin i z)

end Impulse

end Reduction

end Kondo
