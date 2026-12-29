module

public import Kondo.FieldReverse

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

variable {V : Type} [Fintype V]

def reflection (V : Type) [Fintype V] := tensorOp (fun _ : V => reflectSpin)

theorem reflection_square (V : Type) [Fintype V] :
    reflection V * reflection V = 1 := by
  simp only [reflection,tensorOp_mul,spin_square,tensorOp_one]

theorem reflection_site {A B : Atom} (i : V) (h : reflectSpin * A = B * reflectSpin) :
    reflection V * atSite i A = atSite i B * reflection V := by
  rw [reflection,tensor_local,local_tensor,h]

theorem reflection_car (o : V → ℕ) (i : V) (s : Bool) :
    reflection V * c o i s = c o i (!s) * reflection V := by
  have he : jw o i * reflection V = reflection V * jw o i :=
    jw_tensor_even o i _ (fun _ => spin_local)
  rw [c,c,← Matrix.mul_assoc,← he,Matrix.mul_assoc,reflection_site i (spin_car s),
    Matrix.mul_assoc]

theorem reflection_create (o : V → ℕ) (i : V) (s : Bool) :
    reflection V * (c o i s)ᵀ = (c o i (!s))ᵀ * reflection V := by
  simpa only [transpose_mul,reflection,tensorOp_trans,spin_trans,Bool.not_not] using
    congrArg Matrix.transpose (reflection_car o i (!s)).symm

theorem reflection_kinetic (o : V → ℕ) (J : V → V → ℝ) :
    reflection V * kinetic o J = kinetic o J * reflection V := by
  have he (i j : V) (s : Bool) : reflection V * ((c o i s)ᵀ * c o j s) =
      (c o i (!s))ᵀ * c o j (!s) * reflection V := by
    rw [← Matrix.mul_assoc,reflection_create,Matrix.mul_assoc,reflection_car,Matrix.mul_assoc]
  simp only [kinetic,mul_neg,neg_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
    smul_mul_assoc,he]
  simp only [Fintype.sum_bool,Bool.not_true,Bool.not_false,add_comm]

theorem reflection_H (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) :
    reflection V * H o J g u = H o J g u * reflection V := by
  rw [H,mul_add,add_mul,reflection_kinetic,Finset.mul_sum,Finset.sum_mul]
  congr 1
  refine sum_congr rfl (fun i _ => reflection_site i ?_)
  rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    spin_exchange,spin_charge]

theorem reflection_M (η : V → ℝ) :
    reflection V * M η = -M η * reflection V := by
  simp only [M,Finset.mul_sum,neg_mul,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    reflection_site _ spin_z,lift_neg,smul_neg,Finset.sum_neg_distrib]

end Tiling

end Kondo
