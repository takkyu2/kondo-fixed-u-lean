module

public import Kondo.SurgeWeights
public import Kondo.BraggHigh

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Surge

open Lieb Pinch

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B X Y P D R : Op V} {g u T a b d t p q : ℝ} {ω : Probe V}

open Kondo.Cubic

theorem on_sector (f : Motion J) (o : V → ℕ) (c : Bool) :
    f.act o (selectQ V c) = selectQ V c := by
  let D := diagonal (diagonalSign o (o ∘ f.site) f.sign)
  change relabel f.site (D*selectQ V c*D) = _
  have hd : D*D = 1 := diagonalSign_id o (o ∘ f.site) f.sq
  have hh : Commute D (selectQ V c) := Measurement.diagonal_comm c _
  rw [hh.eq,Matrix.mul_assoc,hd,mul_one]
  cases c
  · simp [selectQ]
  ext x y
  obtain ⟨x,rfl⟩ := (move f.site).surjective x
  obtain ⟨y,rfl⟩ := (move f.site).surjective y
  have he : net (move f.site x) = net x := by
    rw [net,← Equiv.sum_comp f.site]
    simp only [move_at,net]
  rw [relabel_at]
  simp [selectQ,chargeZero,Matrix.diagonal_apply,he]

theorem on_pair (ho : Function.Injective o) (f : Motion J) (g u T : ℝ) (c : Bool) (i j : V) :
    let ω := gibbs (H o J g u) T c
    zz ω (f.site i) (f.site j) = zz ω i j := by
  have hx : f.act o (heat (H o J g u) T) = heat (H o J g u) T := by
    rw [heat,f.on_exp,map_smul,f.on_H ho]
  have h := Bragg.act_trace f o (heat (H o J g u) T *
    (selectQ V c * (atSite i locZ * atSite j locZ) * selectQ V c))
  simp only [map_mul,hx,f.on_site ho _ z_even,on_sector] at h
  simp only [zz,gibbs,LinearMap.coe_mk,AddHom.coe_mk,h]

def bulk (m : ℕ) (g u T : ℝ) (c : Bool) := gibbs (H (ordering _) (cubeJ m) g u) T c

theorem translated (m : ℕ) (g u T : ℝ) (c : Bool) (x i j : Cube m) :
    zz (bulk m g u T c) (i+x) (j+x) = zz (bulk m g u T c) i j := by
  let f := cubeMotion (-x) false (Equiv.refl _)
  have he (k : Cube m) : f.site k = k+x := by
    change k- -x=k+x
    rw [sub_neg_eq_add]
  rw [← he,← he]
  exact on_pair (ordering_injective _) f g u T c i j

theorem same_row (m : ℕ) (g u T : ℝ) (c : Bool) (j k : Cube m) :
    ∑ i, |zz (bulk m g u T c) j i| = ∑ i, |zz (bulk m g u T c) k i| := by
  let x := k-j
  have he : k = j+x := by unfold x; abel
  conv_rhs =>
    rw [he,← Equiv.sum_comp (Equiv.addRight x) (fun i => |zz (bulk m g u T c) (j+x) i|)]
  simp only [Equiv.coe_addRight,translated]

end Surge

end Kondo
