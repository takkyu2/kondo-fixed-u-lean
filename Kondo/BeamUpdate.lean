module

public import Kondo.BeamSlice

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

variable (z : Lab V)

theorem Lab.err_sum (hk : k ∈ s) (l : Pick V n) (q : Fin n → Bool × Bool)
    (p : Fin n → V → ℝ) :
    z.err s l q p = ∑ i, p k i * z.err s l q (Function.update p k (atom i)) := by
  have ha := spread_position (G := z.value l)
    (F := fun j => ray j (q j) (p j))
    (U := fun i j => ray j (q j) (Function.update p k (atom i) j))
    (times_distinct s) ((time_mem s _).mpr hk) (p k)
    (by simp only [Function.update_self,ray_atom]; rfl)
    (by intro i j hj; rw [Function.update_of_ne hj])
  have hb := z.linear_read
    (U := fun i => z.fm s l q (Function.update p k (atom i)))
    (p k) (z.fm_single hk l q p) (fun i _ hj => z.fm_other i hj)
  simp only [err,rays,mul_sub,sum_sub_distrib]
  rw [ha,hb]

end Chrono

end Reduction

end Kondo
