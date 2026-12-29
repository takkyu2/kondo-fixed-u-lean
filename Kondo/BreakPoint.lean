module

public import Kondo.BreakProbe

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

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

variable {ω : Op V →ₗ[ℝ] ℝ}

theorem twist_trace (ω : Op V →ₗ[ℝ] ℝ) (w : V → ℝ) :
    HasDerivAt (fun a => ω (twist w a)) (ω (M w)) 0 :=
  ω.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (twist_derivative w)

theorem read_derivative (hω : State ω) (w : V → ℝ) (i : V) (hz : ω (atSite i locZ) = 0) :
    HasDerivAt (fun a => read ω w a i) (ω (atSite i locZ * M w)) 0 := by
  have hd : HasDerivAt (fun a => ω (atSite i locZ * twist w a)) (ω (atSite i locZ * M w)) 0 :=
    ω.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
      ((twist_derivative w).const_mul (atSite i locZ))
  have he : ω (twist w 0) ≠ 0 := by rw [twist_zero,hω.1];norm_num
  simpa only [read,twist_zero,hω.1,mul_one,hz,zero_mul,sub_zero,one_pow,div_one]
    using! hd.div (twist_trace ω w) he

theorem read_limit (hω : State ω) (w : V → ℝ) (i : V) (hz : ω (atSite i locZ) = 0) :
    Tendsto (fun a => read ω w a i / a) (𝓝[>] 0) (𝓝 (ω (atSite i locZ * M w))) := by
  have he : read ω w 0 i = 0 := by rw [read,twist_zero,mul_one,hz,zero_div]
  simpa only [zero_add,he,sub_zero,smul_eq_mul,div_eq_inv_mul] using!
    (read_derivative hω w i hz).tendsto_slope_zero_right

end Impulse

end Reduction

end Kondo
