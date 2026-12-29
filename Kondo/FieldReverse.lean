module

public import Kondo.TileBulk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

/-- Interchange both spin labels. A doubly occupied orbital picks up
a minus sign from interchanging the two creators. -/
def reflectSpin : Atom :=
  E 0 1 + E 1 0 + E 2 3 + E 3 2 + E 4 5 + E 5 4 - E 6 7 - E 7 6

theorem spin_trans : reflectSpinᵀ = reflectSpin := by
  simp only [reflectSpin,transpose_add,transpose_sub,E_trans]
  abel

set_option maxHeartbeats 700000 in
theorem spin_square : reflectSpin * reflectSpin = 1 := by
  rw [identity8]
  simp +decide [reflectSpin,add_mul,sub_mul,mul_sub,mul_add,E_mul]
  abel

theorem spin_car (s : Bool) : reflectSpin * lower s = lower (!s) * reflectSpin := by
  cases s <;> simp +decide [reflectSpin,lower,mul_add,add_mul,mul_sub,sub_mul,E_mul] <;> abel

theorem spin_charge : reflectSpin * (charge*charge) = charge*charge * reflectSpin := by
  rw [charge_square]
  simp +decide [reflectSpin,mul_add,add_mul,mul_sub,sub_mul,E_mul]
  abel

theorem spin_local : EvenLocal reflectSpin := by
  rw [EvenLocal,parityQ,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    mul_one,one_mul,spin_charge]

theorem spin_exchange : reflectSpin * exchange = exchange * reflectSpin := by
  have hs : reflectSpin * singlet = singlet * reflectSpin := by
    simp +decide [reflectSpin,singlet,
      mul_add,add_mul,mul_sub,sub_mul,E_mul]
    module
  rw [exchange_split,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,
    one_mul,mul_one,spin_charge,hs]

theorem spin_z : reflectSpin * locZ = -locZ * reflectSpin := by
  have he : reflectSpin * raiseS = raiseSᵀ * reflectSpin := by
    simp +decide [reflectSpin,raiseS,mul_add,add_mul,mul_sub,sub_mul,E_mul]
    abel
  have hf : reflectSpin * raiseSᵀ = raiseS * reflectSpin := by
    rw [← Matrix.mul_one (reflectSpin * raiseSᵀ),← spin_square,
      ← Matrix.mul_assoc,Matrix.mul_assoc reflectSpin,← he,
      ← Matrix.mul_assoc reflectSpin,spin_square,one_mul]
  rw [locZ,neg_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,← smul_neg,neg_sub]
  simp only [← Matrix.mul_assoc,he,hf]
  rw [Matrix.mul_assoc raiseSᵀ reflectSpin,Matrix.mul_assoc raiseS reflectSpin,he,hf,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]

end Tiling

end Kondo
