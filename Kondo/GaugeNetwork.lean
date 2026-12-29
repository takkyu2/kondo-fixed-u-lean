module

public import Kondo.GaugeShell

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
variable {f : Warp (Place m n) (Marked m n)}

/-- Symmetry of the microscopic vertices and every Gaussian decomposition. -/
structure Microscopic (E : Levels (oneBody (cubeJ m))) (dt T : ℝ)
    (f : Warp (Place m n) (Marked m n)) : Prop where
  entry : ∀ g u, f.Fits (hard E n dt T (descend 1)) (identityRow _)
    (travelPrice dt 1) (interaction g u)
  grid : ∀ s, 0 < s → f.Fits (band E n dt T s (descend s)) (shutter m n dt s)
    (travelPrice dt s) 0

def SymmetricFlow (E : Levels (oneBody (cubeJ m))) (dt T : ℝ)
    (V : Place m n → Poly (Place m n) (Marked m n)) :=
  ∀ f, Microscopic E dt T f → f.act V = V

theorem Microscopic.fits (h : Microscopic E dt T f) (hv : SymmetricFlow E dt T V)
    (hs : 0 < s) : f.Fits (band E n dt T s (descend s)) (shutter m n dt s)
      (travelPrice dt s) V :=
  ⟨(h.grid _ hs).cov,(h.grid _ hs).pass,(h.grid _ hs).isom,hv f h⟩

theorem GaugeMap.Proper.microscopic (h : e.Proper r E dt T) :
    Microscopic E dt T (e.lift r) := by
  constructor
  · intro g u
    exact ⟨(h.high (descend_pos zero_lt_one)).packet dt,e.identity_pass r,h.price 1,
      e.interaction_fixed r g u⟩
  intro s hs
  refine ⟨(h.grid hs (descend_pos hs)).packet dt,
    (h.energy.screen (om_peak m n dt) hs).pass r,h.price s,?_⟩
  apply Warp.fixed_of
  intro i l
  simp [evalF]

theorem SymmetricFlow.lift (h : SymmetricFlow E dt T V) (he : e.Proper r E dt T) :
    (e.lift r).act V = V := h _ he.microscopic

theorem SymmetricFlow.bare (h : SymmetricFlow E dt T V) (he : e.Proper r E dt T)
    (o v a b : Bool) (x y : MeshBox m n) :
    unmarked (cables V) (o,e.perm x,a) (v,e.perm y,b) =
      signBit r * e.sign x * e.sign y * unmarked (cables V) (o,x,a) (v,y,b) := by
  simpa only [GaugeMap.lift_fields,GaugeMap.lift_field,GaugeMap.lift_parity] using
    Warp.bare_at (h.lift he) (o,x,a) (v,y,b)

end Reduction

end Kondo
