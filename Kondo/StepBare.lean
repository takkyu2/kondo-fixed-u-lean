module

public import Kondo.StepTrace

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

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

variable (z : Lab V)

def Lab.play (l : Pick V n) (R : Script V n) (k : Fin n) :=
  markedRow l k * fieldOperator z.o (R k)

theorem Lab.play_cap (l : Pick V n) (R : Script V n) (k : Fin n) :
    Cap (z.play l R k) 1 := by
  simpa only [mul_one] using! (marked_cap l k).mul (field_cost z.order (R k))

theorem Lab.play_skip (hr : Fits R M) (hl : Masked l M) (hk : k ∉ M) : z.play l R k = 1 := by
  rw [play,marked_skip hl hk,hr _ hk,one_mul]
  rfl

def Lab.pretend (M : Set (Fin n)) (l : Pick V n) (R : Script V n) (k : Fin n) :=
  (if k ∈ M then z.emptyStep (z.dt n) else z.fullStep (z.dt n)) * z.play l R k

theorem Lab.pretend_eq (hr : Fits R M) (hl : Masked l M) :
    z.forced M l R = backwards (z.pretend M l R) (List.finRange n) := by
  unfold forced force runTime
  apply congrArg (fun D => backwards D (List.finRange n))
  funext k
  by_cases hk : k ∈ M
  · simp only [pretend,play,ite_eq_left hk,slice,flatPiece,withMarks,emptyStep,
      dt,free,mul_one,mul_assoc]
  simp only [pretend,ite_eq_right hk,z.play_skip hr hl hk,slice,flatPiece,withMarks,
    marked_skip hl hk,hr _ hk,fieldOperator,mul_one,fullStep,emptyStep,dt,free,mul_assoc]

end Chrono

end Reduction

end Kondo
