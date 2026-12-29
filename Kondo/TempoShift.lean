module

public import Kondo.TempoPacket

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

theorem shift_watch (h : Masked l M) (hn : (l.map Prod.fst).Nodup)
    (hb : restricts (stream V M) b) (D : Fin n → Op V) (S : Op V) :
    attach l (watch ω ∅ D S) b =
      watch ω M (fun k => D k * markedRow l k) S b := by
  have he : ∀ x ∈ l.map Prod.fst, b x = none := by
    exact fun x hx => hb _ (by simp [stream_filter,h x hx])
  rw [imposed hn he,watch,watch]
  simp only [spool_split h hb,mul_assoc]

theorem watch_expand (h : Masked l M) (hn : (l.map Prod.fst).Nodup)
    (C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ) (D : Fin n → Op V)
    (ω : Op V →ₗ[ℝ] ℝ) (S : Op V) :
    expand id (stream V M) dt g u 0 C (attach l (watch ω ∅ D S)) =
      expand id (stream V M) dt g u 0 C (watch ω M (fun k => D k * markedRow l k) S) := by
  simp only [expand,LinearMap.comp_apply,
    Data.agree _ _ (fun b hb => shift_watch (ω:=ω) h hn hb D S)]

theorem particle_spin (b : Mask V n) (x : Slot V n) : Only (particle Prod.snd b x) := by
  unfold particle
  split
  · exact Only.one
  exact Only.basis _ _

theorem spool_spin (b : Mask V n) (M : Set (Fin n)) (k : Fin n) : Only (spool M b k) := by
  unfold spool
  generalize passSites V M k = Z
  induction Z with
  | nil => exact Only.one
  | cons x Z ih => rw [backwards_cons]; exact ih.mul (particle_spin _ _)

end Chrono

end Reduction

end Kondo
