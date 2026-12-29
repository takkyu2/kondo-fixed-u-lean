module

public import Kondo.FreshetCut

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

def frozen (E : Levels (oneBody J)) (x : V) (S : V → ℝ) (b : ℝ) :=
  folded b S (packet E x occupied) (packet E x (fun e => occupied (-e)))

def paired (E : Levels (oneBody J)) (x : V) (S : V → ℝ) (T : ℝ) :=
  folded (mid T) S (packet E x (flight T)) (packet E x (fun e => flight T (-e)))

theorem InverseRow.frozen_tail (h : InverseRow E) (ht : 0 < T) (hb : mid T ≤ b)
    (hs : ∀ i, |S i| ≤ 1) (x : V) :
    |frozen E x S b - frozen E x S (mid T)| ≤ 4*T := by
  have hh := (mid_pos ht).le.trans hb
  refine (folded_tail ht hb hs (packet_cont E x occupied_cont)
    (packet_cont E x (F := fun e => occupied (-e)) (fun _ => occupied_cont _))).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (h.occupied_one hh x (σ := fun e => e) (fun _ => rfl))
    (h.occupied_one hh x (σ := fun e => -e) (fun e => neg_sq e))) ht.le).trans_eq ?_
  ring

end Chrono

end Reduction

end Kondo
