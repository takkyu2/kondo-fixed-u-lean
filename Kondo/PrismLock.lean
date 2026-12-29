module

public import Kondo.PrismCost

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

open Kondo.Gas

variable {I : Type} [Fintype I] {A B C D F G R U P H : Matrix I I ℝ}
  {i j : I} {s t u g q δ T dt a b p r : ℝ} {m n : ℕ}

variable {E : Levels (oneBody (cubeJ m))} {W : GridV m n} {L : GridR m n}
  {y : Lab (Cube m)}

theorem Data.five_steps (h : Data y E q δ n) :
    ∃ W L, March (n:=n) E (y.dt n) y.T q δ y.g y.u level₁ W L := by
  rw [← level₁_rank]
  obtain ⟨_,_,h1⟩ := march_first h.detail h.account h.cost h.low h.small h.tiny
  obtain ⟨_,_,h2⟩ := h1.down h.detail
  obtain ⟨_,_,h3⟩ := h2.down h.detail
  obtain ⟨_,_,h4⟩ := h3.down h.detail
  exact h4.down h.detail

theorem passage (z : Detailed E n dt T) (p : March E dt T q δ g u s W L)
    {A : Film m n} (hf : Focus (start E n dt T) L (stage E n dt T s) (conduit A) s) :
    Pass dt s (Matrix.of (start E n dt T)) (Matrix.of L * conduit A) :=
  (gate_march z p).pass (packet_flip _ _) (packet_flip _ _) hf z.step
    (square_sub z hf.small hf.unit)

end Chrono

end Reduction

end Kondo
