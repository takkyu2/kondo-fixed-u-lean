module

public import Kondo.BreakBand

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

namespace Impulse

open Kondo.Gas Kondo.DOS

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ} {w : V → ℝ} {g u h a dt : ℝ}
  {m n : ℕ} {E : Levels (oneBody J)}

variable {ω : Op V →ₗ[ℝ] ℝ}

def read (ω : Op V →ₗ[ℝ] ℝ) (w : V → ℝ) (a : ℝ) (i : V) :=
  ω (atSite i locZ * twist w a) / ω (twist w a)

def reading (E : Levels (oneBody J)) (w : V → ℝ) (g u T a : ℝ) (n : ℕ) (i : V) :=
  val E w g u T a n (Gas.probe i) / val E w g u T a n (emptyPacket _) / 2

theorem reading_limit (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (ht : 0 < T)
    (E : Levels (oneBody J)) (hw : gibbs (H o J g u) T false (twist w a) ≠ 0) (i : V) :
    Tendsto (fun n => reading E w g u T a n i) atTop
      (𝓝 (read (gibbs (H o J g u) T false) w a i)) := by
  have hm := (mass_pos o hj g u T).ne'
  have hh := ((value_limit ho hj ht E w g u a (Gas.probe i)).div
    (denominator ho hj ht E w g u a) (mul_ne_zero hm hw)).div_const 2
  rw [mul_div_mul_left _ _ hm,probe_packet,smul_mul_assoc,map_smul,smul_eq_mul,
    mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  exact hh

theorem twist_zero (w : V → ℝ) : twist w 0 = 1 := by simp [twist,backwards]

theorem zero (o : V → ℕ) (J : V → V → ℝ) (g u T : ℝ) (i : V) :
    gibbs (H o J g u) T false (atSite i locZ) = 0 := by
  have hi := thermal_rotation o J g u T false
  have he := hi (atSite i raiseSᵀ)
  rw [total_local,z_plus,lift_smul,map_smul,smul_eq_mul] at he
  linarith only [he]

theorem read_zero (o : V → ℕ) (J : V → V → ℝ) (g u T : ℝ) (w : V → ℝ) (i : V) :
    read (gibbs (H o J g u) T false) w 0 i = 0 := by
  rw [read,twist_zero,mul_one,zero,zero_div]

end Impulse

end Reduction

end Kondo
