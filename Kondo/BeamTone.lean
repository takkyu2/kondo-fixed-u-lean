module

public import Kondo.SpreadScaleLaw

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

def beamOp (o : V → ℕ) (q : Bool × Bool) (v : V → ℝ) :=
  orient q.1 (Kondo.packet o q.2 v)

def ray (k : Fin n) (q : Bool × Bool) (v : V → ℝ) :=
  ∑ i, v i • atom (whenAt k (q.1,i,q.2))

theorem ray_atom (k : Fin n) (q : Bool × Bool) (i : V) :
    ray k q (atom i) = atom (whenAt k (q.1,i,q.2)) := by simp [ray,atom]

theorem beam_atom (o : V → ℕ) (q : Bool × Bool) (i : V) :
    beamOp o q (atom i) = fieldOperator o (some (q.1,i,q.2)) := by
  simp [beamOp,Kondo.packet,atom,fieldOperator]

theorem packet_cap (ho : Function.Injective o) (t : Bool) (v : V → ℝ) :
    Cap (Kondo.packet o t v) (size v) := by
  let A := Kondo.packet o t v
  refine ⟨nonneg _,fun x => ?_⟩
  have hh : size (A *ᵥ x)^2 + size (Aᵀ *ᵥ x)^2 = (size v*size x)^2 := by
    have he : Aᵀ*A + A*Aᵀ = size v^2 • (1:Op V) := packet_gram ho t v
    rw [Cap.gram,Cap.gram,transpose_transpose,← dotProduct_add,← add_mulVec,
      he,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,dot_sq,mul_pow]
  exact le_of_sq_le_sq (by linarith only [hh,sq_nonneg (size (Aᵀ *ᵥ x))])
    (mul_nonneg (nonneg _) (nonneg _))

theorem beam_cap (ho : Function.Injective o) (q : Bool × Bool) (v : V → ℝ) :
    Cap (beamOp o q v) (size v) := by
  unfold beamOp orient
  split
  · exact (packet_cap ho _ _).tr
  exact packet_cap ho _ _

end Chrono

end Reduction

end Kondo
