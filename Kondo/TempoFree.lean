module

public import Kondo.TempoSpin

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

def fieldOperator (o : V → ℕ) : Option (Gas.Field V) → Op V
  | none => 1
  | some e => orient e.1 (c o e.2.1 e.2.2)

def flatPiece (V : Type) [Fintype V] (M : Set (Fin n)) (g u dt : ℝ) (k : Fin n) :=
  if k ∈ M then 1 else Tied.piece (0 : V → ℝ) g u 0 dt

def slice (o : V → ℕ) (M : Set (Fin n)) (D : Fin n → Op V) (R : Script V n)
    (g u dt : ℝ) (k : Fin n) :=
  D k * fieldOperator o (R k) * flatPiece V M g u dt k

theorem action_bulk (o : V → ℕ) (J : V → V → ℝ) (M : Set (Fin n)) (g u dt : ℝ)
    (ho : Function.Injective o) (k : Fin n) :
    backwards (action o J Prod.snd (clock dt) dt g u) ((passSites V M k).map bulk) =
      Slab.motion (kinetic o J) (flatPiece V M g u dt k) ((k.val:ℝ)*dt) := by
  rw [passSites,flatPiece]
  split
  · simp [backwards,motion_one]
  rw [bandSites,backwards_map,backwards_map,Tied.piece,← backwards_motion]
  apply congrArg (fun D => backwards D (siteList V))
  funext i
  have h := Tied.row_motion o J Prod.snd (clock dt) 0 g u 0 dt (k,i) ho
  rw [show fieldAmp (Prod.snd : Slot V n → V) 0 0 dt = 0 by funext x; simp [fieldAmp]] at h
  exact h

theorem action_frame (ho : Function.Injective o) (J : V → V → ℝ) (M : Set (Fin n))
    (hd : Only (D k)) (R : Script V n) (g u dt : ℝ) :
    backwards (action o J Prod.snd (clock dt) dt g u) (frame M D R k) =
      Slab.motion (kinetic o J) (slice o M D R g u dt k) ((k.val:ℝ)*dt) := by
  rw [frame,backwards_append,action_bulk o J M _ _ _ ho,backwards_append,backwards_cons,
    slice,Growth.motion_mul,Growth.motion_mul,hd.static]
  cases R k <;> simp [backwards,action,fieldOperator,motion_one]
  rfl

end Chrono

end Reduction

end Kondo
