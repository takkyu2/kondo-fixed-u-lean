module

public import Kondo.SpreadTest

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

variable {I J L : Type} [Fintype I] {G H : List I → ℝ} {C : I → I → ℝ}
  {W U : List (I → ℝ)} {x y : I → ℝ} {a b : ℝ} {R : J → I → ℝ} {M : List J}

omit [Fintype I] in
theorem mix_no_noise (G : List I → ℝ) (a : I → ℝ) (W : List I) :
    Noise.mix id a 0 W G = (W.map a).prod * G W := by
  induction W generalizing G with
  | nil => simp
  | cons i W ih =>
    rw [Noise.mix_cons,Noise.no_cut _ (fun _ _ => rfl),add_zero,ih,
      List.map_cons,List.prod_cons,mul_assoc]; rfl

omit [Fintype I] in
theorem pf_scaling {D : I → I → ℝ} {q : I → ℝ} (hc : ∀ i j, C j i = -C i j)
    (hq : ∀ i, 0 ≤ q i) (he : ∀ i j, q i * q j * C i j = D i j) (W : List I) :
    pf D W = (W.map q).prod * pf C W := by
  have h := pf_noise id q 0 hc hq W
  have hh : Noise.path id q 0 C 0 = D := by
    funext i j
    simp [Noise.path,he]
  rw [hh,mix_no_noise] at h
  exact h.symm

end Chrono

end Reduction

end Kondo
