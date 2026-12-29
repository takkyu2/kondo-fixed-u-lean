module

public import Kondo.LadderFlowLoop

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

omit [Fintype I] [Fintype M] in
theorem tagged_plus (W Z : I → Wire I M) : taggedW (W+Z) = taggedW W + taggedW Z := by
  funext i
  ext k
  simp only [taggedW,restrict_at,Pi.add_apply,Finsupp.add_apply]
  split <;> simp

omit [Fintype I] [Fintype M] in
theorem tagged_restrict (W : I → Wire I M) (e : List M → Prop) :
    taggedW (restrictW e W) = restrictW e (taggedW W) := by
  funext i
  ext k
  simp only [taggedW,restrict_at]
  split_ifs <;> rfl

theorem Cascade.next_tag (k : Cascade F W R Z H J ψ q δ s) :
    Mass (taggedW (onLeft J Z)) (priceAt ψ q (descend s)) (17/16*δ*descend s) := by
  have p := k.prior
  have ht := p.scale
  have hd := p.pos
  have hl := descend_pos ht
  have hv := p.price.fee p.account hl
  have he := k.entry.tag_price p.price p.account hl (descend_le ht)
  have he' : Mass (taggedW (both J W)) (priceAt ψ q (descend s)) (δ*descend s) :=
    he.le (le_of_eq (by field_simp))
  have hr := k.remainder.left_one hv (by positivity) k.kernel
  have hq := k.feedback.restrict hv (· ≠ [])
  rw [k.recur,restrict_left,left_plus,left_plus,tagged_restrict,tagged_plus,tagged_plus,
    tagged_left J R]
  apply Mass.restrict hv
  have hu : Real.sqrt (Real.sqrt s) ≤ 1 := by simpa using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt k.unit)
  exact ((hr.add hv he').add hv hq).le
    (by linarith only [mul_pos hd hl,mul_le_mul_of_nonneg_left hu (mul_pos hd hl).le])

end Reduction

end Kondo
