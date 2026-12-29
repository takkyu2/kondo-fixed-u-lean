module

public import Kondo.TieEstimate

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

def Susceptible (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u T h : ℝ) :=
  ∀ i, ∀ᶠ n in atTop, |approxMean o J η g u T h (Gas.packet (probe i)) n -
    approxMean o J η g u T 0 (Gas.packet (probe i)) n| ≤ 4*h/g^3

theorem local_response (hj : ∀ i j, J i j = J j i) (hs : Susceptible o J η g u T h) (i : V) :
    |gibbs (H o J g u - h • M η) T false (atSite i locZ) -
      gibbs (H o J g u - (0:ℝ) • M η) T false (atSite i locZ)| ≤ 2*h/g^3 := by
  have hl := ((mean_limit o hj η g u T h (Gas.packet (probe i))).sub
    (mean_limit o hj η g u T 0 (Gas.packet (probe i)))).abs
  have he := le_of_tendsto hl (hs i)
  rw [probe_packet,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  rw [show 4*h/g^3 = 2*(2*h/g^3) by ring] at he
  exact le_of_mul_le_mul_left he (by norm_num)

theorem total_response (hj : ∀ i j, J i j = J j i) (hs : Susceptible o J η g u T h)
    (hη : ∀ i, |η i| ≤ 1) :
    gibbs (H o J g u - h • M η) T false (M η) -
      gibbs (H o J g u - (0:ℝ) • M η) T false (M η) ≤
      (Fintype.card V:ℝ) * (2*h/g^3) := by
  let ω := fun s : ℝ => gibbs (H o J g u - s • M η) T false
  change ω h (M η) - ω 0 (M η) ≤ _
  rw [M,map_sum,map_sum,← sum_sub_distrib]
  refine (sum_le_sum (g := fun _ => 2*h/g^3) fun i _ => ?_).trans_eq (by simp)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hη i)).trans (local_response hj hs i)

end Tied

end Reduction

end Kondo
