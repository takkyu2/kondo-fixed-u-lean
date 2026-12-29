module

public import Kondo.BeamFactor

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

variable (z : Lab V)

theorem Lab.fm_bound (s : Finset (Fin n)) (l : Pick V n)
    (q : Fin n → Bool × Bool) (p : Fin n → V → ℝ) (k : Fin n) :
    Cap (z.fm s l q p k) (if k ∈ s then size (p k) else 1) := by
  have hh : Cap (if k ∈ s then beamOp z.o (q k) (p k) else 1)
      (if k ∈ s then size (p k) else 1) := by
    split
    · exact beam_cap z.order _ _
    exact Gaps.cap_identity
  simpa only [one_mul] using! (marked_cap l k).mul hh

theorem Lab.sharp [Nonempty V] (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (hen : Even n) (he : (-1:ℝ)^s.card = 1) (hd : (l.map Prod.fst).Nodup)
    {r : ℕ} (hr : s.card + l.length ≤ r) (q : Fin n → Bool × Bool)
    (p : Fin n → V → ℝ) :
    |spread (z.value l) (rays s q p)| ≤
      z.mass * ∏ k ∈ s, size (p k) + z.estimate r n * ∏ k ∈ s, tax (p k) := by
  have hh := z.read_bound hn hen (z.fm_bound s l q p)
  rw [← prod_filter,show univ.filter (· ∈ s) = s by ext; simp] at hh
  have hx := z.stream_error hn hm he hd hr q p
  rw [err] at hx
  linarith only [hh,(abs_sub_abs_le_abs_sub _ _).trans hx]

end Chrono

end Reduction

end Kondo
