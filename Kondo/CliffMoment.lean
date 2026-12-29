module

public import Kondo.CliffSlice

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

variable {V : Type} [Fintype V] {n : ℕ} {z : Lab V} {g : ℝ}
  {l : Pick V n} {W : List (Strand V n)}

set_option exponentiation.threshold 2048

theorem Clear.marked_four (h : Clear z g n) (d : Token (Slot V n))
    (i j k l : Strand V n) : |z.value [d] [i,j,k,l]| ≤ 125*z.mass := by
  obtain ⟨P,hp⟩ := h.one
  have hm := z.mass_pos
  exact ((h.charge_high d hp).complete (z.alternating [d]) (by positivity) hp.high.mask
    (hp.four d) i j k l).trans_eq (by ring)

theorem Clear.marked_three (h : Clear z g n) (d : Token (Slot V n)) (hw : W.length = 3)
    (i : Strand V n) : |z.value [d] (i::W)| ≤ 125*z.mass := by
  obtain ⟨a,b,c,e,hv⟩ := four_shape (W:=i::W) (by simp [hw])
  rw [hv]
  exact h.marked_four d _ _ _ _

end Chrono

end Reduction

end Kondo
