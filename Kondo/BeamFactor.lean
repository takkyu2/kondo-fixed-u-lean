module

public import Kondo.BeamMulti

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

theorem Lab.atomic [Nonempty V] (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (he : (-1:ℝ)^s.card = 1) (hd : (l.map Prod.fst).Nodup)
    {r : ℕ} (hr : s.card + l.length ≤ r) (q : Fin n → Bool × Bool)
    (hp : ∀ k ∈ s, ∃ i, p k = atom i) :
    |z.err s l q p| ≤ z.estimate r n := by
  obtain ⟨i,hi⟩ := resolve hp
  have hw : (scheduled (chart s q i)).length = s.card := by
    rw [chart_notes,List.length_map,times_len]
  have hb := z.approx hn hm (chart_fits s l q i) (by rw [hw,he])
    (chart_masked s l) hd ((cover_card s l).trans hr) (by omega)
  rw [err,rays_atoms hi,spread_atoms,z.fm_atoms hi]
  exact hb

theorem Lab.stream_error [Nonempty V] (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (he : (-1:ℝ)^s.card = 1) (hd : (l.map Prod.fst).Nodup)
    {r : ℕ} (hr : s.card + l.length ≤ r) (q : Fin n → Bool × Bool)
    (p : Fin n → V → ℝ) :
    |z.err s l q p| ≤ z.estimate r n * ∏ k ∈ s, tax (p k) :=
  bill_sum (Subset.refl s) (fun _ hk => z.err_sum hk l q)
    (fun _ hp => z.atomic hn hm he hd hr q hp) (by intro k hk h; contradiction)

end Chrono

end Reduction

end Kondo
