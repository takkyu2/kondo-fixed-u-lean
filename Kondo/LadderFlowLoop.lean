module

public import Kondo.LadderFlowCascade

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reduction

open Kondo.Flow

open Kondo.Wick Kondo.Mesh

variable {I M : Type} [Fintype I] [Fintype M]
  {ψ : M → M → ℝ} {q δ s : ℝ} {F : ℝ → Matrix I I ℝ}
  {H J : Matrix I I ℝ} {W Z R : I → Wire I M}

theorem Cascade.incoming (k : Cascade F W R Z H J ψ q δ s) :
    Mass (onLeft J W) (priceAt ψ q (descend s)) (9/8*δ*descend s) := by
  have p := k.prior
  have ht := p.scale
  have hd := p.pos
  have hl := descend_pos ht
  have hv := p.price.fee p.account hl
  have hx := (p.discount hl (descend_le ht)).left_one hv (by positivity) k.kernel
  rw [← tagged_left] at hx
  exact (Mass.split (a:=δ/2^20*s) hv (price_nil _ _ _) (by rw [unmarked_left]; exact k.direct_left)
    hx).le (le_of_eq (by unfold descend; ring))

theorem loop_size (hd : 0 < δ) (hδ : δ ≤ 1/2^29) (hs : 0 < s) (hu : s ≤ 1) :
    2^26/s * (4*δ*descend s) * (9/8*δ*descend s) +
      2^12*δ*s*descend s/s*((5/4)*δ*s) ≤ δ*descend s/32 := by
  have hx := mul_pos hd (descend_pos hs)
  have hh := (mul_le_of_le_one_right hd.le hu).trans hδ
  rw [show 2^26/s * (4*δ*descend s) * (9/8*δ*descend s) =
      4608*δ*(δ*descend s) by unfold descend;field_simp;ring,
    show 2^12*δ*s*descend s/s*((5/4)*δ*s) = 5120*(δ*s)*(δ*descend s) by field_simp;ring]
  linarith only [hx,mul_le_mul_of_nonneg_right hδ hx.le,mul_le_mul_of_nonneg_right hh hx.le]

theorem Cascade.feedback (k : Cascade F W R Z H J ψ q δ s) :
    Mass (onLeft J (joinedWire W H Z)) (priceAt ψ q (descend s)) (δ*descend s/32) := by
  have p := k.prior
  have ht := p.scale
  have hd := p.pos
  have hl := descend_pos ht
  have hr := p.feed.left_one (fun _ => by have := p.account; unfold ticket; positivity)
    (by positivity) k.kernel
  rw [joinedWire_left]
  exact (Mass.product p.price p.account hl (descend_le ht) k.incoming k.raw
    (by positivity) hr k.high (k.collision _ hl le_rfl) (by positivity)).le
    (loop_size hd k.small ht k.unit)

end Reduction

end Kondo
