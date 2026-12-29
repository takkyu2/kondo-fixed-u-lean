module

public import Kondo.TempoSlots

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

abbrev Mask (V : Type) (n : ℕ) := Gas.Config (Slot V n) Mark

def spool (M : Set (Fin n)) (b : Mask V n) (k : Fin n) :=
  backwards (particle Prod.snd b) (passSites V M k)

def watch (ω : Op V →ₗ[ℝ] ℝ) (M : Set (Fin n)) (D : Fin n → Op V) (S : Op V) :
    Obs (Slot V n) := fun b =>
  ω (backwards (fun k => D k * spool M b k) (List.finRange n) * S)

theorem update_frame (M : Set (Fin n)) (D : Fin n → Op V) (R : Script V n) (k : Fin n)
    (b : Mask V n) :
    backwards (update Prod.snd b) (frame M D R k) = D k * spool M b k := by
  rw [frame,backwards_append,backwards_map,backwards_append,backwards_map,backwards_cons]
  cases R k <;> simp [spool,backwards,update]

theorem observe_movie (M : Set (Fin n)) (D : Fin n → Op V) (R : Script V n)
    (ω : Op V →ₗ[ℝ] ℝ) (S : Op V) :
    observe ω Prod.snd (movie M D R) S = watch ω M D S := by
  funext b
  rw [movie,observe,backwards_flat,watch]
  simp only [update_frame]

theorem Only.static (hs : Only S) (o : V → ℕ) (J : V → V → ℝ) (t : ℝ) :
    Slab.motion (kinetic o J) S t = S := by
  have h := (hs.slide _ (neutral_kinetic o J)).symm
  have he := motion_one (kinetic o J) t
  rw [Slab.motion,mul_one] at he
  rw [Slab.motion,((h.smul_left t).exp_left).eq,mul_assoc,he,mul_one]

end Chrono

end Reduction

end Kondo
