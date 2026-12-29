module

public import Kondo.BeamRecords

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

open Kondo.Gas Kondo.Gas.Hub

variable {V : Type} [Fintype V] {o : V → ℕ} {n : ℕ} {k : Fin n}
  {l : Pick V n} {M : Set (Fin n)} {s : Finset (Fin n)} {L : List (Fin n)}
  {p w : Fin n → V → ℝ} {q : Fin n → Bool × Bool} {v : V → ℝ} {a b : ℝ}

variable {U : List (Beam V n)} {r : ℕ} (z : Lab V)

theorem Lab.list_sharp [Nonempty V] (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (hen : Even n) (he : (-1:ℝ)^U.length = 1)
    (hu : (U.map Prod.fst).Nodup) (hd : (l.map Prod.fst).Nodup)
    (hr : U.length + l.length ≤ r) :
    |spread (z.value l) (U.map enc)| ≤
      z.mass * (U.map volume).prod + z.estimate r n * (U.map rent).prod := by
  obtain ⟨q,p,hp⟩ := choose_beam hu
  have hc := beam_card hu
  have hh := z.sharp (s := instruments U) hn hm hen (by rw [hc,he]) hd
    (r := r) (by rw [hc];exact hr) q p
  rw [beam_prod hu hp size,beam_prod hu hp tax] at hh
  rw [Noise.abs_perm (enc_perm hu hp) (spread_skew (z.alternating l))]
  exact hh

theorem volume_nn (i : Beam V n) : 0 ≤ volume i := nonneg _
theorem rent_nn (i : Beam V n) : 0 ≤ rent i := tax_nn _

theorem volume_le (i : Beam V n) : volume i ≤ rent i := by
  apply le_of_sq_le_sq _ (rent_nn i)
  rw [volume,size_sq,rent,tax]
  simpa only [sq_abs] using
    sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun j => |i.2.2 j|) (fun _ _ => abs_nonneg _)

end Chrono

end Reduction

end Kondo
