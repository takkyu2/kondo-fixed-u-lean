module

public import Kondo.TempoInsert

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

/-- The harmless contact shift is subtracted in the spin-only part of each row. -/
def offset (B : Op V) (u : ℝ) := B + ((Fintype.card V:ℝ) * (u/4)) • (1:Op V)
def kick (B : Op V) (u dt : ℝ) := 1 - dt • offset B u

theorem kick_only (h : Only B) (u dt : ℝ) : Only (kick B u dt) :=
  Only.one.sub ((h.add (Only.one.scale _)).scale _)

def test (o : V → ℕ) (J : V → V → ℝ) (B S : Op V) (T u : ℝ) (n : ℕ) :=
  watch (gibbs (kinetic o J) T false) (∅ : Set (Fin n))
    (fun _ => kick B u (rowStep T n)) S

def withMarks (B : Op V) (l : Pick V n) (u dt : ℝ) (k : Fin n) :=
  kick B u dt * markedRow l k

def force (o : V → ℕ) (J : V → V → ℝ) (B : Op V) (M : Set (Fin n))
    (l : Pick V n) (R : Script V n) (T g u : ℝ) :=
  runTime (kinetic o J) (rowStep T n)
    (slice o M (withMarks B l u (rowStep T n)) R g u (rowStep T n))

theorem forced_grid (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J)) (hb : Only B) (hs : Only S)
    (hr : Fits R M) (he : (-1:ℝ)^(scheduled R).length = 1)
    (hl : Masked l M) (hd : (l.map Prod.fst).Nodup) (g u : ℝ) :
    expand id (stream V M) (rowStep T n) g u 0 (markedCov (onGrid E T n) (ticks _ n))
      (attach l (test o J B S T u n)) (scheduled R) =
      trace (force o J B M l R T g u * S) / trace (heat (kinetic o J) T) := by
  have hz : (stream V M).Nodup := by rw [stream_filter]; exact (tick_surface _ _).1.filter _
  rw [test,watch_expand hl hd,restore_cov _ _ _ _ _ (tick_surface _ _) hz (scheduled_unique R)]
  exact movie_read ho hj ht hn E
    (fun k => (kick_only hb _ _).mul (marked_spin l k)) hs hr he _ _

end Chrono

end Reduction

end Kondo
