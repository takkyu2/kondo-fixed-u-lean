module

public import Kondo.EstuaryWeight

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

open DOS
variable {η : V → ℝ}

theorem InverseRow.cut (h : InverseRow E) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (x : V) (hS : ∀ i, |S i| ≤ 1) (hd : 0 < d) :
    |staticSum E x S - leading J η S d x| ≤ 2*d :=
  cutoff_error hd (h.raw hj hp x hS hd) (h.raw hj hp x hS (by positivity))
    (raw_leading hj hp x S hd)

theorem Slow.cut (h : Slow z g) (he : InverseRow z.E) (hp : bipartite z.J η)
    (hl : z.T ≤ 1/2^180) (x : V) :
    |z.induced x x - 2*leading z.J η z.staticPair (g/20) x| ≤ 9*g + 1/2^76 := by
  have h₁ := abs_le.mp (h.replace (he.expense z.temp) x x)
  have h₂ := abs_le.mp (h.static_sum he hl x)
  have h₃ := abs_le.mp (he.cut z.hop hp x (fun i => (h.static_bound i).trans (by norm_num))
    (show 0 < g/20 from div_pos h.pos (by norm_num)))
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h.pos]

end Chrono

end Reduction

end Kondo
