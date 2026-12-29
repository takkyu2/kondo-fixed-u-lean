module

public import Kondo.FreshetSmall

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

theorem packet_missing (E : Levels (oneBody J)) (x : V) (σ : ℝ → ℝ) (T : ℝ) :
    (fun i t => packet E x (fun e => flight T (σ e)) i t -
      packet E x (fun e => occupied (σ e)) i t) =
      packet E x (fun e => Chrono.missing T (σ e)) := by
  ext i t
  simp only [packet,missing,mul_sub,sum_sub_distrib]

theorem InverseRow.folded (h : InverseRow E) (ht : 0 < T) (hl : T ≤ 1/2^180)
    (hs : ∀ i, |S i| ≤ 1) (x : V) (he : ∀ e, σ e ^ 2 = e ^ 2)
    (hw : ∀ i, Continuous (W i)) (hp : power (mid T) (fun _ => 1) W ≤ 1) :
    |Chrono.folded (mid T) S (packet E x (fun e => flight T (σ e))) W -
     Chrono.folded (mid T) S (packet E x (fun e => occupied (σ e))) W| ≤ 1/2^79 := by
  rw [folded_sub _ _ (packet_cont E x (F := fun e => flight T (σ e)) (fun _ => flight_cont _ _))
    (packet_cont E x (F := fun e => occupied (σ e)) (fun _ => occupied_cont _)) hw,packet_missing]
  refine (folded_young (mid_pos ht).le (by positivity : (0:ℝ) < 2^80)
    hs (packet_cont E x (F := fun e => Chrono.missing T (σ e)) (fun _ => missing_cont _ _)) hw).trans ?_
  linarith only [h.missing ht x he,hp,hl]

end Chrono

end Reduction

end Kondo
