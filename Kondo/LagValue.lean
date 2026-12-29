module

public import Kondo.LagProbe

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

def Lab.form (x y i : V) (w : ℝ × ℝ × ℝ) :=
  -(wave z.E z.T x i (w.1 - w.2.1) * wave z.E z.T y i (1/z.T - w.1)) *
    (2*z.mass*z.markedTime i w.1 + w.2.2)

theorem Lab.form_cont (x y i : V) : Continuous (z.form x y i) := by
  have ht := z.time_cont i
  have hx := wave_cont z.E z.T x i
  have hy := wave_cont z.E z.T y i
  unfold Lab.form
  fun_prop

def Lab.shiftMark (i : V) (k : Fin n) :=
  z.value [((k,i),2)] [] - 2*z.mass*z.markedTime i (stampTime (z.dt n) k)

theorem Lab.moved (x y i : V) (hk : 2 ≤ k.val) :
    z.sample x y i n k = z.form x y i (stampTime (z.dt n) k,z.dt n,z.shiftMark i k) := by
  rw [z.sample_at _ _ _ hk,form,shiftMark]
  ring

end Chrono

end Reduction

end Kondo
