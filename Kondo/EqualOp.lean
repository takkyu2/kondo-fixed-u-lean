module

public import Kondo.EqualRead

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

variable {V I : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B S : Op V} {T g u s t a b dt : ℝ} {m n : ℕ} {k : Fin n}
  {U : List (Gas.Field V)} {x y : Gas.Field V} (z : Lab V)

def Lab.electron (U : List (Gas.Field V)) (n : ℕ) :=
  z.value [] (scheduled (tape U n))

theorem Lab.equal_time (he : U.length % 2 = 0) :
    Tendsto (z.electron U) atTop
      (𝓝 (z.mass * gibbs z.core z.T false (letters z.o U * z.S))) := by
  have h₁ := (z.read_limit U).sub (z.estimate_limit U.length)
  have h₂ := (z.read_limit U).add (z.estimate_limit U.length)
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  all_goals
    filter_upwards [eventually_gt_atTop 0,z.mild (show (1:ℝ) ≤ 4 by norm_num),
      eventually_ge_atTop U.length] with n hn hm hr
    have hi := abs_le.mp (z.read_error hn hm hr he)
    simp only [electron]
    linarith only [hi.1,hi.2]

theorem twice_top : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
  apply tendsto_atTop_mono (f := id) (by intro n; change n ≤ _;omega) tendsto_id

end Chrono

end Reduction

end Kondo
