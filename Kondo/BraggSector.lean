module

public import Kondo.BraggCooling
public import Kondo.ThermoGibbs

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bragg

variable {V : Type} [Fintype V] {A : Op V} {η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem supported (hw : Half ω) (X : Op V) (c : Bool) :
    ω (selectQ V c*X*selectQ V c) = ω X := by
  have hs (Y : Op V) : ω (selectQ V c*Y) = ω Y := by
    have he := hw.1.cs (1-selectQ V c) Y
    rw [transpose_sub,transpose_one,select_t,sub_mul,one_mul,sub_mul,one_mul,
      mul_sub,select_sq,mul_one,sub_self,sub_zero,map_sub,map_sub,hw.1.1,
      half_select hw,sub_self,zero_mul] at he
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm he (sq_nonneg _)))).symm
  rw [mul_assoc,hs,← hw.1.2.1,transpose_mul,select_t,hs,hw.1.2.1]

theorem selected_ratio (ha : Aᵀ = A) (X : Op V) (T : ℝ) (c : Bool) :
    gibbs A T false (selectQ V c*X*selectQ V c) / gibbs A T false (selectQ V c) =
      gibbs A T c X := by
  have hn := (Thermo.normal ha T).ne'
  change (_ / partitionQ A T false) / (_ / partitionQ A T false) = _
  rw [div_div_div_cancel_right₀ hn]
  simp only [selectQ,Bool.false_eq_true,↓reduceIte,mul_one,one_mul]
  rfl

theorem selected_limit (ha : Aᵀ = A) (h : FiniteLaw A η) (hw : Ground A ω)
    (X : Op V) (c : Bool) :
    Tendsto (fun t => gibbs A t c X) (𝓝[>] (0:ℝ)) (𝓝 (ω X)) := by
  have hp := half_select hw.1 c
  have he := (cool ha h hw (selectQ V c*X*selectQ V c)).div
    (cool ha h hw (selectQ V c)) (by rw [hp]; norm_num)
  rw [hp,supported hw.1,div_one] at he
  exact he.congr' (Eventually.of_forall (fun t => selected_ratio ha X t c))

end Bragg

end Kondo
