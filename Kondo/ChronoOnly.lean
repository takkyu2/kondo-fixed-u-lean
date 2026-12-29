module

public import Kondo.ChronoSpan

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

open Kondo.Gas

variable {V X : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {A B D S Y : Op V} {T g u dt : ℝ} {η : V → ℝ}
  {π : X → V} {τ : X → ℝ} {F : X → X → ℝ} {i : X}
  {W U : List (Gas.Field X)} {Z : List X} {f : Obs X}

theorem Only.loc (i : V) : Only (atSite i locZ) := by
  have h := Only.basis i (some 2)
  rw [spinTag,switch_z,lift_smul] at h
  simpa [smul_smul] using h.scale (1/2)

theorem Only.raise_both (i : V) : Only (atSite i raiseS) ∧ Only (atSite i raiseSᵀ) := by
  have h := Only.basis i (some 0)
  have k := Only.basis i (some 1)
  rw [spinTag,switch_x,lift_add] at h
  rw [spinTag,switch_j,lift_sub] at k
  constructor
  · convert (h.sub k).scale (1/2) using 1; module
  convert (h.add k).scale (1/2) using 1; module

theorem Only.pair (i j : V) : Only (spinPair i j) :=
  ((Only.loc i).mul (Only.loc j)).add ((((Only.raise_both i).1.mul
    (Only.raise_both j).2).add ((Only.raise_both i).2.mul (Only.raise_both j).1)).scale _)

theorem Only.energy (K : V → V → ℝ) (η : V → ℝ) : Only (rkky K η) :=
  Only.sum _ fun i _ => Only.sum _ fun j _ => (Only.pair i j).scale _

theorem Only.separate (hs : Only S) (o : V → ℕ) (hj : ∀ i j, J i j = J j i)
    (ht : 0 < T) (hy : neutral Y) :
    gibbs (kinetic o J) T false (Y*S) =
      gibbs (kinetic o J) T false S * gibbs (kinetic o J) T false Y := by
  let ω := gibbs (kinetic o J) T false
  have hw : Kondo.State ω := FilterSpin.grand_state (kinetic_trans _ _ hj) ht
  apply hs.span (fun B => ω (Y*B) = ω B * ω Y)
  · intro b
    have hz := Gas.separate (o:=o) hj ht b (B:=1) (fun _ _ => Commute.one_right _)
    rw [one_mul,hw.1,mul_one] at hz
    rw [show ω (Gas.packet b) = _ from hz]
    exact Gas.separate hj ht b hy
  · intro X Z hx hz; rw [mul_add,map_add,map_add,hx,hz,add_mul]
  intro a X hx; rw [mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hx,mul_assoc]

end Chrono

end Reduction

end Kondo
