module

public import Kondo.LagUnit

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

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y S : Op V} {a b p q r T g u s t dt : ℝ} {j i : V}
  {m n : ℕ} {k : Fin n} (L : Levels A)

variable {E : Levels (oneBody J)} (z : Lab V) {x y : V} {l : Fin n}

def Lab.response (x y i : V) (t : ℝ) :=
  wave z.E z.T x i t * wave z.E z.T y i (1/z.T-t) * z.markedTime i t

theorem Lab.response_cont (x y i : V) : Continuous (z.response x y i) :=
  ((wave_cont z.E z.T x i).mul
    ((wave_cont z.E z.T y i).comp (continuous_const.sub continuous_id'))).mul
    (z.time_cont i)

theorem Lab.form_at (x y i : V) (t : ℝ) :
    z.form x y i (t,0,0) = (-2*z.mass) * z.response x y i t := by
  simp only [form,response,sub_zero,add_zero]
  ring

end Chrono

end Reduction

end Kondo
