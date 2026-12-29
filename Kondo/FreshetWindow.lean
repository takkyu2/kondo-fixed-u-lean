module

public import Kondo.FreshetTail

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

open MeasureTheory

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {E : Levels (oneBody J)} {x y i j : V}
  {a b c s t g u v T d : ℝ} {p f h : ℝ → ℝ} {U W Z Y : V → ℝ → ℝ}
  {z : Lab V}


variable {e r q : ℝ} {F G : ℝ → ℝ → ℝ}

variable {σ : ℝ → ℝ} {S : V → ℝ}

theorem InverseRow.frozen_large (h : InverseRow E) (ht : 0 < T) (hl : T ≤ 1/2^180)
    (hs : ∀ i, |S i| ≤ 1) (x : V) (hb : mid T ≤ b) :
    |paired E x S T - frozen E x S b| ≤ 1/2^77 := by
  have h1 := h.frozen_mid ht hl hs x
  have h2 := h.frozen_tail ht hb hs x
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (by linarith only [hl]))

theorem paired_back (ht : 0 < T) (E : Levels (oneBody J)) (x : V) :
    packet E x (fun e => flight T (-e)) = back (1/T) (wave E T x) := by
  ext i t
  simp only [packet,back,wave,flight_turn ht]

end Chrono

end Reduction

end Kondo
