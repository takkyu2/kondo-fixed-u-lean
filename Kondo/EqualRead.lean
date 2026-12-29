module

public import Kondo.EqualField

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

def Lab.readout (U : List (Gas.Field V)) (t : ℝ) :=
  z.mass * gibbs z.core z.T false (z.marchWord U t * z.S)

theorem Lab.read_limit (U : List (Gas.Field V)) :
    Tendsto (fun n => z.readout U (z.dt n)) atTop
      (𝓝 (z.mass * gibbs z.core z.T false (letters z.o U * z.S))) := by
  have h := ((gibbs z.core z.T false).continuous_of_finiteDimensional.comp
    ((z.march_cont U).mul (continuous_const (y := z.S)))).tendsto 0
  rw [← z.march_zero]
  exact (h.comp z.limit).const_mul _

theorem Lab.read_error (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (hr : U.length ≤ n) (he : U.length % 2 = 0) :
    |z.value [] (scheduled (tape U n)) - z.readout U (z.dt n)| ≤ z.estimate U.length n := by
  have h := schedule_length hn hr
  have hi := z.insert hn hm (curtain_fits U n)
    (by rw [h];exact (Nat.even_iff.mpr he).neg_one_pow)
    (curtain_empty _) (by simp) (curtain_card n U.length) h.le
  rw [z.tape_eq hr] at hi
  exact hi

end Chrono

end Reduction

end Kondo
