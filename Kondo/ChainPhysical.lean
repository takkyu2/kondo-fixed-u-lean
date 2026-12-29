module

public import Kondo.ChainGate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick

open Kondo.Mesh

open Kondo.DOS

variable {m n : ℕ} {dt T s t r p q e a u g : ℝ} {E : Levels (oneBody (cubeJ m))}

def travelPrice (dt s : ℝ) : Place m n → Place m n → ℝ := ranges dt (tariff s)

theorem travel_shrink (hs : 0 < s) (ht : 0 < dt) (i j : Place m n) :
    travelPrice dt (descend s) i j ≤ travelPrice dt s i j := by
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (descend_pos hs).le (descend_le hs) 2) (by norm_num))
      (meshDist_pos ht _ _)

theorem gate_first (z : Detailed E n dt T) :
    Gate dt (hard E n dt T (descend 1)) (identityRow _) (travelPrice dt 1) 1 := by
  have ht := descend_pos zero_lt_one
  have hl := descend_le zero_lt_one
  have ha : 0 ≤ tariff 1 := by norm_num [tariff]
  have hd := ranges_travel (m:=m) (n:=n) z.step ha
  refine ⟨zero_lt_one,le_rfl,hd,by simpa [amp] using uv_minor z ht hl,packet_flip _ _,
    fun i j => by simp [identityRow,eq_comm],?_,?_⟩
  · intro i
    norm_num [identityRow,travelPrice,ite_mul,apply_ite abs,hd.diag]
  obtain ⟨hc,hm⟩ := z.moment ht hl
  intro i
  have h := packet_rows z.step (mesh_travel z.step) ha hc hm i
  exact h.trans (by norm_num [descend,tariff])

theorem gate_grid (z : Detailed E n dt T) (hs : 0 < s) (hl : s ≤ 1) :
    Gate dt (band E n dt T s (descend s)) (shutter m n dt s) (travelPrice dt s) s := by
  have ht := descend_pos hs
  have hu := descend_le hs
  have ha : 0 ≤ tariff s := by unfold tariff; positivity
  obtain ⟨he,hb,hd⟩ := z.slice hs
  refine ⟨hs,hl,ranges_travel z.step ha,z.gaussian hs hl ht hu,packet_flip _ _,
    fun i j => congrArg (fun A : Matrix (Place m n) (Place m n) ℝ => A i j)
      (conduit_sym he),?_,?_⟩
  · intro i
    refine (conduit_rows (mesh_travel z.step) ha hb hd i).trans ?_
    rw [show tariff s * (912/s) = 912*s/2^46 by unfold tariff;field_simp]
    linarith only [hl]
  obtain ⟨hc,hm⟩ := z.interval hs hl ht hu
  intro i
  exact (packet_rows z.step (mesh_travel z.step) ha hc hm i).trans (shell_rate hs)

end Reduction

end Kondo
