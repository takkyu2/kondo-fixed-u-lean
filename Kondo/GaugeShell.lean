module

public import Kondo.GaugeBox
public import Kondo.GaugePass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t q δ l u g : ℝ}
  {E : Levels (oneBody (cubeJ m))}
  {C U : Place m n → Place m n → ℝ}
  {V P Q : Place m n → Poly (Place m n) (Marked m n)}
  {D : Cube m → Cube m → ℝ}
variable {p : GaugeMap (Fin n)} {b : GaugeMap (Cube m)}
  {e : GaugeMap (MeshBox m n)} {r : Bool}

namespace GaugeMap

theorem Proper.soft (h : e.Proper r E dt T) (hs : 0 < s) :
    e.Matches (softBand (omega m n dt) (centered E n dt T) s)
      (signBit r • softBand (omega m n dt) (centered E n dt T) s) := by
  have hh := h.energy.screen (om_peak _ _ _) hs
  simpa only [softBand,mul_smul_comm] using hh.mul (hh.mul h.free)

theorem Proper.high (h : e.Proper r E dt T) (ht : 0 < t) :
    e.Matches (centered E n dt T - softBand (omega m n dt) (centered E n dt T) t)
      (signBit r • (centered E n dt T - softBand (omega m n dt) (centered E n dt T) t)) := by
  rw [smul_sub]
  exact h.free.sub (h.soft ht)

theorem Proper.grid (h : e.Proper r E dt T) (hs : 0 < s) (ht : 0 < t) :
    e.Matches (highShell (omega m n dt) (centered E n dt T) s t)
      (signBit r • highShell (omega m n dt) (centered E n dt T) s t) := by
  have hh := h.energy.screen (om_peak _ _ _) hs
  simpa only [highShell,mul_smul_comm,smul_mul_assoc] using hh.mul ((h.high ht).mul hh)

theorem Proper.price (h : e.Proper r E dt T) (s : ℝ) (i j : Place m n) :
    travelPrice dt s ((e.lift r).fields i) ((e.lift r).fields j) = travelPrice dt s i j :=
  congrArg (tariff s * ·) (h.distance _ _)

end GaugeMap

end Reduction

end Kondo
