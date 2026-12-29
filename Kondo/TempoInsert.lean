module

public import Kondo.TempoShift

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

theorem pauli_orthogonal (p : Gas.Tag) : (pauli p)ᵀ * pauli p = 1 := by
  have hx : pxᵀ = px := by simp [px,add_comm]
  have hz : pzᵀ = pz := by simp [pz]
  unfold pauli Gas.bit
  split_ifs <;> simp [hx,hz,px_sq,pz_sq,← mul_assoc]
  rw [Matrix.mul_assoc pz px px,px_sq,mul_one,pz_sq]

theorem particle_cap (b : Mask V n) (x : Slot V n) : Cap (particle Prod.snd b x) 1 := by
  unfold particle
  split
  · exact Gaps.cap_identity
  refine ⟨zero_le_one,fun v => le_of_sq_le_sq ?_ (by rw [one_mul];exact nonneg _)⟩
  rw [Cap.gram,lift_transpose,← lift_mul,pauli_orthogonal,lift_one,one_mulVec,dot_sq,one_mul]

theorem spool_cap (b : Mask V n) (M : Set (Fin n)) (k : Fin n) : Cap (spool M b k) 1 := by
  unfold spool
  generalize passSites V M k = Z
  induction Z with
  | nil => exact Gaps.cap_identity
  | cons x Z ih =>
    rw [backwards_cons]
    exact (ih.mul (particle_cap _ _)).mono (by norm_num)

theorem marked_cap (l : Pick V n) (k : Fin n) : Cap (markedRow l k) 1 := spool_cap _ _ _
theorem marked_spin (l : Pick V n) (k : Fin n) : Only (markedRow l k) := spool_spin _ _ _

end Chrono

end Reduction

end Kondo
