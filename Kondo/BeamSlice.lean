module

public import Kondo.BeamLine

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

def rays (s : Finset (Fin n)) (q : Fin n → Bool × Bool) (p : Fin n → V → ℝ) :=
  (times s).map fun k => ray k (q k) (p k)

def Lab.fm (s : Finset (Fin n)) (l : Pick V n) (q : Fin n → Bool × Bool)
    (p : Fin n → V → ℝ) (k : Fin n) :=
  markedRow l k * (if k ∈ s then beamOp z.o (q k) (p k) else 1)

def Lab.err (s : Finset (Fin n)) (l : Pick V n) (q : Fin n → Bool × Bool)
    (p : Fin n → V → ℝ) :=
  spread (z.value l) (rays s q p) - z.read (z.fm s l q p)

theorem Lab.fm_single (hk : k ∈ s) (l : Pick V n) (q : Fin n → Bool × Bool)
    (p : Fin n → V → ℝ) :
    z.fm s l q p k = ∑ i, p k i • z.fm s l q (Function.update p k (atom i)) k := by
  simp only [Lab.fm,ite_eq_left hk,Function.update_self]
  rw [beam_sum,Finset.mul_sum]
  simp only [mul_smul_comm]

theorem Lab.fm_other (i : V) {j : Fin n} (hj : j ≠ k) :
    z.fm s l q (Function.update p k (atom i)) j = z.fm s l q p j := by
  simp [fm,Function.update_of_ne hj]

end Chrono

end Reduction

end Kondo
