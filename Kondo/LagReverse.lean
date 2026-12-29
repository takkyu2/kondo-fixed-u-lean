module

public import Kondo.LagFront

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

theorem torque_cap {v : ℝ} (hv : |v| ≤ g) (hh : Cap (comm (atSite i locZ) B) (0.001*g)) :
    Cap (comm (atSite i locZ) (H o J v u+B)) (2*g) := by
  rw [comm_addR,torque_site]
  exact (((torque_bound _).scale v).add hh).mono (by linarith only [abs_nonneg v,hv])

theorem z_symmetric (i : V) : (atSite i locZ)ᵀ = atSite i locZ := by
  rw [lift_transpose,z_trans]

structure Slow (z : Lab V) (g : ℝ) : Prop where
  pos : 0 < g
  half : Cap z.S (1/2)
  symmetric : z.Sᵀ = z.S
  speed : ∀ i, Cap (comm (atSite i locZ) z.core) (2*g)

def Lab.markedTime (z : Lab V) (i : V) (t : ℝ) :=
  gibbs z.core z.T false (Slab.motion z.core (atSite i locZ) t * z.S)

def Lab.staticPair (z : Lab V) (i : V) := gibbs z.core z.T false (atSite i locZ * z.S)

end Chrono

end Reduction

end Kondo
