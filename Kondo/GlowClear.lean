module

public import Kondo.GlowLab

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

variable {m n r : ℕ} {dt s t q δ g u T b : ℝ} {E : Levels (oneBody (cubeJ m))}
  {U : List (Gas.Field (Cube m))} {y : Lab (Cube m)}

variable {o : Cube m → ℕ} {B : Op (Cube m)} {v : ℝ} {j i : Cube m}

theorem Setup.clear (h : Setup y E (pin g) δ)
    (hg : 0 < g) (hl : g ≤ 1/2^250) (hv : |y.g| ≤ g) (hu : |y.u| ≤ 1/2^253)
    (hm : gibbs y.core y.T false y.S = 0) :
    ∀ᶠ n in atTop, Clear y g (2*n) := by
  filter_upwards [h.tokens hm,twice_top.eventually y.quiet_late,
    twice_top.eventually (y.tiny_late hg hm)] with n hd hz ht
  exact ⟨hg,hl,hv,hu,hd.detail.npos,hd.even,hd.initial,hd.shade hz,hd.middle hg hl,
    hd.retained hg hl,ht⟩

theorem Cold.clear (h : Cold o B g v u T) (E : Levels (oneBody (cubeJ m))) (j : Cube m) :
    ∀ᶠ n in atTop, Clear (h.run E j) g (2*n) :=
  (h.setup E j).clear h.pos h.weak h.v_le h.u_le (h.centered E j)

end Chrono

end Reduction

end Kondo
