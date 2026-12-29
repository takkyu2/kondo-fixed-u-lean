module

public import Kondo.OmitSpin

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

theorem pay_test (o : V → ℕ) (B : Op V) (u : ℝ) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (hs : Cap S 1) :
    Paid (reserve B T u) (test o J B S T u n) := by
  intro b
  have hd := step_pos ht hn
  have hh := back_const (Z := List.finRange n)
    (D := fun k => kick B u (rowStep T n) * spool ∅ b k)
    (fun k _ => (kick_cap B u hd.le).mul (spool_cap b ∅ k))
  rw [mul_one,List.length_finRange,← Real.exp_nat_mul,← mul_assoc,step_exact T hn] at hh
  have ha := hh.mul hs
  rw [mul_one] at ha
  exact ha.mean (FilterSpin.grand_state (kinetic_trans o J hj) ht)

end Chrono

end Reduction

end Kondo
