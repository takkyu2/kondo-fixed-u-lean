module

public import Kondo.StepNear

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

open Kondo.Gas Kondo.Gas.Hub Kondo.Reduction.Tied Event

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B S Y : Op V} {T g u dt : ℝ} {n : ℕ} {k : Fin n}
  {R : Fin n → Option (Gas.Field V)} {D : Fin n → Op V} {M : Set (Fin n)}
  {E : Levels (oneBody J)} {L : List (Fin n)} {b : Gas.Config (Slot V n) Mark}

variable {l : Pick V n} {ω : Op V →ₗ[ℝ] ℝ}

variable {a p d : ℝ} {C : Gas.Field (Slot V n) → Gas.Field (Slot V n) → ℝ}
  {W : List (Gas.Field (Slot V n))} {f : Obs (Slot V n)}

variable (z : Lab V)

def Lab.estimate (r n : ℕ) := z.debit * 4^r * r * z.dt n + z.rebate r n

theorem Lab.estimate_limit (r : ℕ) : Tendsto (z.estimate r) atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero] using!
    (z.limit.const_mul (z.debit * 4^r * r)).add (z.rebate_limit r)

theorem Lab.estimate_nn (hn : 0 < n) (r : ℕ) : 0 ≤ z.estimate r n := by
  have ha := z.debit_nn
  have hb := z.global_nn hn r
  have hc := z.pos hn
  have hd := z.Z₀_pos
  unfold estimate rebate
  positivity

theorem Lab.approx (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (hr : Fits R M) (he : (-1:ℝ)^(scheduled R).length = 1)
    (hl : Masked l M) (hd : (l.map Prod.fst).Nodup)
    {r : ℕ} (ha : M.toFinset.card ≤ r) (hb : (scheduled R).length ≤ r) :
    |z.value l (scheduled R) - trace (z.correct l R * z.S) / z.Z₀| ≤ z.estimate r n := by
  refine (abs_sub_le _ _ _).trans (add_le_add
    ((z.omit hn hm hr he hl hd).trans ?_) (z.trace_near hn hr hl ha))
  have ht := z.debit_nn
  have hp := z.pos hn
  gcongr
  norm_num

end Chrono

end Reduction

end Kondo
