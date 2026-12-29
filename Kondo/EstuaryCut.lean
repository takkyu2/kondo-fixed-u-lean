module

public import Kondo.EstuaryLead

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

theorem Lab.point (z : Lab V) (h : Slow z g) (he : InverseRow z.E) (hp : bipartite z.J η)
    (hc : ∀ᶠ n in atTop, Clear z g (2*n)) (hv : |z.g| ≤ g)
    (hg : g ≤ 1/2^90) (hl : z.T ≤ 1/2^180) (j : V) (hs : z.S = atSite j locZ) (x : V) :
    let ω := gibbs z.core z.T false
    |crossed ω x j + z.g*leading z.J η (fun y => zz ω y j) (g/20) x| ≤ g/2^76 := by
  have hm := h.pos
  have h₁ := z.longitudinal hc j hs x
  have h₂ := h.cut he hp hl x
  have h₃ := mul_le_mul (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 2))
    h₂ (abs_nonneg _) (by positivity)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_div,← abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₃
  unfold Lab.staticPair at h₃
  simp only [hs] at h₃
  dsimp only [zz]
  rw [abs_le] at h₁ h₃ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₃.1,h₃.2,mul_le_mul_of_nonneg_left hg hm.le,hm]

end Chrono

end Reduction

end Kondo
