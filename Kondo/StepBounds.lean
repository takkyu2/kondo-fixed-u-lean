module

public import Kondo.StepWeighted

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

theorem Lab.pointwise (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4) (hen : Even n)
    (hr : Fits R M) (he : (-1:ℝ)^(scheduled R).length = 1)
    (hl : Masked l M) {r : ℕ} (ha : M.toFinset.card ≤ r) (hb : (scheduled R).length ≤ r) :
    |z.value l (scheduled R)| ≤ z.mass + z.estimate r n := by
  by_cases hd : (l.map Prod.fst).Nodup
  · have hx := z.read_bound hn hen (z.play_cap l R)
    simp only [prod_const_one,mul_one] at hx
    have hy := z.approx hn hm hr he hl hd ha hb
    change |z.value l (scheduled R) - z.read (z.play l R)| ≤ _ at hy
    linarith only [hx,(abs_sub_abs_le_abs_sub _ _).trans hy]
  rw [z.vanish hd,abs_zero]
  exact add_nonneg z.mass_pos.le (z.estimate_nn hn r)

theorem Lab.insert (hn : 0 < n) (hm : MildRow (z.dt n) z.g z.u 4)
    (hr : Fits R M) (he : (-1:ℝ)^(scheduled R).length = 1)
    (hl : Masked l M) (hd : (l.map Prod.fst).Nodup)
    {r : ℕ} (ha : M.toFinset.card ≤ r) (hb : (scheduled R).length ≤ r) :
    |z.value l (scheduled R) - z.mass * gibbs z.core z.T false (backwards (fun i =>
      Slab.motion z.core (z.play l R i) ((i.val:ℝ)*z.dt n)) (List.finRange n) * z.S)| ≤
        z.estimate r n := by
  rw [← z.read_eq hn]
  exact z.approx hn hm hr he hl hd ha hb

end Chrono

end Reduction

end Kondo
