module

public import Kondo.LagSite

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

def flight (T e t : ℝ) := Real.exp (-t*e) * fermi T (-e)

def wave (E : Levels (oneBody J)) (T : ℝ) (x y : V) (t : ℝ) :=
  ∑ k, E.U x k * E.U y k * flight T (E.e k) t

theorem flight_reverse (ht : 0 < T) (e t : ℝ) :
    flight T e (1/T-t) = Real.exp (t*e)*fermi T e := by
  rw [flight,← Mesh.fermi_exp ht e,← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem wave_cont (E : Levels (oneBody J)) (T : ℝ) (x y : V) : Continuous (wave E T x y) := by
  unfold wave flight
  fun_prop

theorem Lab.time_cont (i : V) : Continuous (z.markedTime i) :=
  (gibbs z.core z.T false).continuous_of_finiteDimensional.comp
    ((Slab.motion_cont _ _).mul continuous_const)

theorem Lab.entry_bound (hn : 0 < n) (x y : Slot V n) : |z.entry n x y| ≤ 16 := by
  have he := z.free_cells hn (false,x,true) (true,y,true)
  rw [Matrix.of_apply,z.kernel_eq] at he
  exact he

end Chrono

end Reduction

end Kondo
