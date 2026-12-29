module

public import Kondo.GaugeActions

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}
open GaugeMap Conduct
variable {R : Matrix (MeshBox m n) (MeshBox m n) ℝ}

def clockSpin (m n : ℕ) := ((clock n).pair (GaugeMap.id (Cube m))).spin

theorem clockSpin_eq (m n : ℕ) : clockSpin m n = along (Cube m) (Mesh.turn n) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [clockSpin,along,Mesh.turn,spin,pair,clock,GaugeMap.id,Matrix.one_apply,ite_and]
  split_ifs <;> rfl

theorem clockSpin_unit (m n : ℕ) : (clockSpin m n)ᵀ * clockSpin m n = 1 := by
  rw [clockSpin_eq,along_trans,along,along,← mul_kronecker_mul,one_mul,turn_left,
    one_kronecker_one]

theorem lap_spin (m n : ℕ) (dt : ℝ) :
    along (Cube m) (lap n dt) =
      (1/dt)^2 • ((1-clockSpin m n) + (1-(clockSpin m n)ᵀ)) := by
  rw [clockSpin_eq,along_trans,lap_form]
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> by_cases k : x = y <;> simp [along,h,k] <;> ring

theorem lap_spin_comm (hc : clockSpin m n * R = R * clockSpin m n) (dt : ℝ) :
    along (Cube m) (lap n dt) * R = R * along (Cube m) (lap n dt) := by
  have hu : (clockSpin m n)ᵀ * R = R * (clockSpin m n)ᵀ := by
    have he := congrArg (fun M => (clockSpin m n)ᵀ * M * (clockSpin m n)ᵀ) hc
    simp only [← mul_assoc,clockSpin_unit,one_mul] at he
    rw [mul_assoc,mul_eq_one_comm.mp (clockSpin_unit m n),mul_one] at he
    exact he.symm
  simp only [lap_spin,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,sub_mul,mul_sub,
    one_mul,mul_one,hc,hu]

end Reduction

end Kondo
