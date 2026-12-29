module

public import Kondo.BeamNodes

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

variable {U : List (Beam V n)} {r : ℕ} (z : Lab V)

abbrev Fog (V : Type) (n : ℕ) := (Bool × Bool) × (Slot V n → ℝ)

def singleTime (x : Fog V n) (k : Fin n) : Beam V n := (k,x.1,fun i => x.2 (k,i))
def veil (x : Fog V n) := ∑ k, enc (singleTime x k)

def rate (x : Fog V n) := ∑ k, volume (singleTime x k)
def fare (x : Fog V n) := ∑ k, rent (singleTime x k)

theorem fare_eq (x : Fog V n) : fare x = tax x.2 := by
  simp [fare,tax,rent,singleTime,Slot,Fintype.sum_prod_type]

theorem rate_nn (x : Fog V n) : 0 ≤ rate x := sum_nonneg fun _ _ => volume_nn _
theorem fare_nn (x : Fog V n) : 0 ≤ fare x := sum_nonneg fun _ _ => rent_nn _

theorem veil_tax (x : Fog V n) : tax (veil x) ≤ fare x := by
  unfold veil tax
  simp only [Finset.sum_apply]
  refine (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun k _ => tax_ray _ _ _

theorem unfold_veil (q : Bool × Bool) (v : Slot V n → ℝ) :
    veil (q,v) = ∑ i, v i • atom (q.1,i,q.2) := by
  simp only [veil,enc,singleTime,ray,whenAt,Slot,Fintype.sum_prod_type]

end Chrono

end Reduction

end Kondo
