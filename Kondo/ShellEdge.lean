module

public import Kondo.ShellPointwise
public import Kondo.ShellDistance
public import Kondo.MeshPhysical

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Kondo.DOS

variable {m n : ℕ} {dt T s t r e a x : ℝ} {E : Levels (oneBody (cubeJ m))}

abbrev MeshBox (m n : ℕ) := Fin n × Cube m

theorem lip_hop (hd : 0 < dt) (x : MeshBox m n) :
    schur (comm (diagonal (meshDist dt x)) (hop m n)) ≤ 6 := by
  have hh := (across_schur (Fin n) (spatial m)).trans (spatial_schur m)
  refine (deriv_edge _ 1 zero_lt_one ?_).trans ?_
  · rintro ⟨i,y⟩ ⟨j,z⟩ hn
    have hij : i=j := by
      by_contra h
      simp [hop,across,h] at hn
    subst j
    have he : cubeJ m y z ≠ 0 := by simpa [hop,across,spatial,oneBody] using hn
    refine (meshDist_lip hd _ _ _).trans ?_
    simpa [meshDist,cycleDist,arc_diag] using edge_lip _ _ he
  rw [one_mul]
  exact hh

theorem lip_turn (hd : 0 < dt) (x : MeshBox m n) :
    schur (comm (diagonal (meshDist dt x)) (along (Cube m) (turn n))) ≤ dt := by
  refine (deriv_edge _ dt hd ?_).trans ?_
  · rintro ⟨i,y⟩ ⟨j,z⟩ hn
    have he : y=z := by
      by_contra h
      simp [along,h] at hn
    subst z
    have ht : finRotate n i = j := by
      by_contra h
      apply hn
      rw [along,kronecker_apply,turn,of_apply,ite_eq_right h,zero_mul]
    subst j
    refine (meshDist_lip hd _ _ _).trans ?_
    simp only [meshDist,cycleDist,cubeDist,lapDist,arc_diag,Nat.cast_zero,sum_const_zero,
      add_zero]
    exact mul_le_of_le_one_right hd.le (by exact_mod_cast arc_turn i)
  exact mul_le_of_le_one_right hd.le ((along_schur _ _).trans (turn_schur _))

theorem lip_clock (hd : 0 < dt) (x : MeshBox m n) :
    schur (comm (diagonal (meshDist dt x)) (clockD m n dt)) ≤ 1 := by
  have he : clockD m n dt = (1/dt) • (along (Cube m) (turn n)-1) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp only [clockD,deltaT,along,kronecker_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.sub_apply,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> first | tauto | ring
  have hh : ∀ Z A : Matrix (MeshBox m n) (MeshBox m n) ℝ, comm Z (A-1) = comm Z A := by
    intro Z A
    rw [comm,comm,mul_sub,sub_mul,one_mul,mul_one];abel
  rw [he,deriv_scale,hh,schur_scale,abs_of_pos (by positivity : 0 < 1/dt)]
  exact (mul_le_mul_of_nonneg_left (lip_turn hd x) (by positivity)).trans_eq (by field_simp)

theorem physical_local (hd : 0 < dt) (x : MeshBox m n) :
    Local (omega m n dt) (clockD m n dt) (hop m n) (diagonal (meshDist dt x)) dt
      ((n:ℝ)*dt) where
  toFrame := physical m hd rfl
  symm := om_sym _ _ _
  normal := by
    rw [clockD,along_trans,along,along,← mul_kronecker_mul,← mul_kronecker_mul,delta_normal]
  fixed := by rw [hop,across_trans,spatial_sym]
  time hs := (om_peak _ _ _).comm hs (om_time_comm _ _ _)
  zz := diagonal_transpose _
  lipD := lip_clock hd x
  lipH := lip_hop hd x

end Mesh

end Kondo
