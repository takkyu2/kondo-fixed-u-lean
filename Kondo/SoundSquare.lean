module

public import Kondo.SoundEdge

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace SectorField

open Tiling OrderingField

variable {m : ℕ} {g u T h s : ℝ} {c : Bool}

set_option exponentiation.threshold 650

variable {o : Cube m → ℕ} {f : Cube m → ℝ}

theorem Large.enough (d : Large m g) (hg : 0 < g) :
    let N := (Fintype.card (Cube m):ℝ)
    1+Real.log (N+1) ≤ (2^22*g)^2*2.502*N := by
  let L := ((4*m+6:ℕ):ℝ)
  have hl : 10^6 ≤ L := d.length
  have hp : 0 < L := by unfold L; positivity
  have hx : 100 ≤ L*g := d.coupling hg
  have hy : (100:ℝ)^2 ≤ (L*g)^2 := by gcongr
  have he := log_price m
  dsimp only
  rw [Cubic.volume_eq] at he ⊢
  linarith only [he,hl,mul_le_mul_of_nonneg_right hy hp.le,hp]

theorem Large.zero_field (d : Large m g) (hg : 0 < g) (hl : g ≤ 1/2^128)
    (hu : 0 ≤ u) (hu' : u ≤ 1/2^131) (hc : 2^59*g^2 ≤ T)
    (ho : Function.Injective o) (c : Bool) (hf : ∀ i, |f i| ≤ 1) :
    let n := (Fintype.card (Cube m):ℝ)
    gibbs (H o (cubeJ m) g u) T c (M f*M f) ≤ 15.012*n*(1+Real.log (n+1)) := by
  exact (hot_variance ⟨hg,hl.trans (by norm_num),hu,hu'⟩ hl hc ho c hf le_rfl
    (d.enough hg)).trans_eq (by norm_num)

end SectorField

end Reduction

end Kondo
