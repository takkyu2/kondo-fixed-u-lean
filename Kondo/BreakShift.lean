module

public import Kondo.BreakLimit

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

theorem slices_limit (o : V → ℕ) (J : V → V → ℝ) (w : V → ℝ)
    (g u a : ℝ) (ht : 0 < T) :
    Tendsto (slices o J w g u T a) atTop
      (𝓝 (Tied.scale V u T • (twist w a * heat (H o J g u) T))) := by
  have he : Continuous (fun t => exp ((-t) • kinetic o J) * edge w g u a t) := by
    apply Continuous.mul _ (edge_cont w g u a)
    fun_prop
  have h₀ : Tendsto (fun n : ℕ => rowStep T (n+1)) atTop (𝓝 0) :=
    (step_limit ht).mono_right nhdsWithin_le_nhds |>.comp (tendsto_add_atTop_nat 1)
  have hh := (he.continuousAt.tendsto.comp h₀).mul (unmarked o J w g u T)
  simpa only [Function.comp_def,neg_zero,zero_smul,exp_zero,edge_zero,one_mul,mul_smul_comm,slices]
    using! hh

end Impulse

end Reduction

end Kondo
