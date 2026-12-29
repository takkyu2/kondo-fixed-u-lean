module

public import Kondo.TieGrid

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

open Kondo.Gas Kondo.Gas.Hub

namespace Tied

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}
variable {η : V → ℝ} {g u h dt : ℝ} {n : ℕ} {E : Levels (oneBody J)}
  {L : Slot V n → Slot V n → ℝ}

def value (E : Levels (oneBody J)) (η : V → ℝ) (g u T h : ℝ) (n : ℕ) (U : V → Mono) :=
  records Prod.snd (ticks _ n) (rowStep T n) g u (fieldAmp Prod.snd η h (rowStep T n))
    (onGrid E T n) U []

theorem value_ne (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J))
    (ha : trace (sliceOp o J η g u T h n) ≠ 0) :
    value E η g u T h n (emptyPacket _) ≠ 0 := by
  rw [value,records_grid ho hj ht hn,packet_empty,mul_one]
  exact div_ne_zero ha (Thermo.positive (kinetic_trans o J hj) T).ne'

theorem value_mean (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hn : 0 < n) (E : Levels (oneBody J)) (η : V → ℝ) (g u h : ℝ)
    (U : V → Mono) :
    value E η g u T h n U / value E η g u T h n (emptyPacket _) =
      approxMean o J η g u T h (Gas.packet U) n := by
  rw [value,value,records_grid ho hj ht hn,records_grid ho hj ht hn,packet_empty,mul_one,
    approxMean,div_div_div_cancel_right₀ (Thermo.positive (kinetic_trans o J hj) T).ne']

theorem eventual_value (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (ho : Function.Injective o)
    (ht : 0 < T) (E : Levels (oneBody J)) (η : V → ℝ) (g u h : ℝ) :
    ∀ᶠ n in atTop, value E η g u T h n (emptyPacket _) ≠ 0 := by
  filter_upwards [eventually_gt_atTop 0,
    (part_limit o J η g u T h).eventually_ne (heat_pos o hj η g u T h).ne'] with n hn ha
  exact value_ne ho hj ht hn E ha

end Tied

end Reduction

end Kondo
