module

public import Kondo.FreshetDrop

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

theorem InverseRow.frozen_mid (h : InverseRow E) (ht : 0 < T) (hl : T ≤ 1/2^180)
    (hs : ∀ i, |S i| ≤ 1) (x : V) :
    |paired E x S T - frozen E x S (mid T)| ≤ 1/2^78 := by
  have h1 := h.folded ht hl hs x (σ := fun e => e) (fun _ => rfl)
    (packet_cont E x (F := fun e => flight T (-e)) (fun _ => flight_cont _ _))
    (h.thermal ht x (σ := fun e => -e) neg_sq)
  have h2 := h.folded ht hl hs x (σ := fun e => -e) neg_sq
    (packet_cont E x occupied_cont) (h.occupied_zero (mid T) x (σ := fun e => e) (fun _ => rfl))
  rw [folded_swap,folded_swap (W := packet E x occupied)] at h2
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  norm_num

end Chrono

end Reduction

end Kondo
