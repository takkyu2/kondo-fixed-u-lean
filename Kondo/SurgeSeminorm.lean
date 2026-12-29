module

public import Kondo.SurgeProfile

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

open Kondo.Flow

def rms (ω : Probe V) (X : Op V) := Real.sqrt (ω (Xᵀ*X))

theorem rms_nn (ω : Probe V) (X : Op V) : 0 ≤ rms ω X := Real.sqrt_nonneg _

theorem rms_sq (hw : State ω) (X : Op V) : rms ω X ^ 2 = ω (Xᵀ*X) :=
  Real.sq_sqrt (hw.2.2 X)

theorem cs (hw : State ω) (X Y : Op V) :
    |ω (Xᵀ*Y)| ≤ rms ω X * rms ω Y := by
  apply le_of_sq_le_sq _ (mul_nonneg (rms_nn _ _) (rms_nn _ _))
  rw [sq_abs,mul_pow,rms_sq hw,rms_sq hw]
  exact hw.cs _ _

theorem pairing (hw : State ω) (X Y : Op V) :
    |ω (X*Y)| ≤ rms ω Xᵀ * rms ω Y := by
  simpa only [transpose_transpose] using cs hw Xᵀ Y

theorem rms_add (hw : State ω) (X Y : Op V) :
    rms ω (X+Y) ≤ rms ω X + rms ω Y := by
  apply le_of_sq_le_sq _ (add_nonneg (rms_nn _ _) (rms_nn _ _))
  rw [add_sq,rms_sq hw,rms_sq hw,rms_sq hw]
  simp only [transpose_add,Matrix.mul_add,Matrix.add_mul,map_add]
  linarith only [(le_abs_self _).trans (cs hw X Y),(le_abs_self _).trans (cs hw Y X)]

theorem rms_cap (hw : State ω) (hx : Cap X a) : rms ω X ≤ a := by
  apply le_of_sq_le_sq _ hx.1
  rw [rms_sq hw]
  exact hx.state hw

theorem rms_mul (hw : State ω) (hx : Cap X a) (Y : Op V) :
    rms ω (X*Y) ≤ a * rms ω Y := by
  apply le_of_sq_le_sq _ (mul_nonneg hx.1 (rms_nn _ _))
  rw [mul_pow,rms_sq hw,rms_sq hw]
  let P := a^2 • (Yᵀ*Y) - (X*Y)ᵀ*(X*Y)
  have ht : Pᵀ = P := by
    unfold P
    simp only [transpose_smul,transpose_mul,transpose_sub,transpose_transpose]
  have hh : 0 ≤ ω P := by
    apply hw.quadratic_lower ht
    intro z
    unfold P
    rw [zero_mul,sub_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul,sub_nonneg,
      ← Cap.gram,← Cap.gram,← mul_pow,← mulVec_mulVec]
    exact pow_le_pow_left₀ (nonneg _) (hx.2 _) _
  unfold P at hh
  rwa [map_sub,map_smul,smul_eq_mul,sub_nonneg] at hh

theorem transport (hw : State ω) (hx : Cap X a) (Y Z : Op V) :
    |ω (Yᵀ * X * Z)| ≤ rms ω Y * (a*rms ω Z) := by
  rw [Matrix.mul_assoc]
  exact (cs hw _ _).trans (mul_le_mul_of_nonneg_left (rms_mul hw hx _) (rms_nn _ _))

theorem sandwich (hw : State ω) (hd : Dᵀ = D) (hx : Cap X a) :
    |ω (D * X * D)| ≤ a * ω (D*D) := by
  have he := transport hw hx D D
  rw [hd,mul_left_comm (rms ω D) a,← sq,rms_sq hw,hd] at he
  exact he

end Surge

end Kondo
